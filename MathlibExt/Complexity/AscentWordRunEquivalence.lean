/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- Conditional mass of a comparison word given the first ordered observation. -/
def ascentSuffix {n : ℕ} (p : Fin n → ℝ) : List Bool → Fin n → ℝ
  | [], _ => 1
  | b :: w, i => ∑ j,if decide (i<j)=b then p j*ascentSuffix p w j else 0

/-- Mass of a word of adjacent comparisons for independent observations of law `p`. -/
def ascentWordMass {n : ℕ} (p : Fin n → ℝ) (w : List Bool) : ℝ := ∑ i,p i*ascentSuffix p w i

private theorem ascentSplit {n : ℕ} (p : Fin n → ℝ) (pre post : List Bool) (i : Fin n) :
    ascentSuffix p (pre++false::post) i+ascentSuffix p (pre++true::post) i=
      ascentSuffix p pre i*ascentWordMass p post := by
  induction pre generalizing i with
  | nil =>
    simp only [List.nil_append,ascentSuffix,one_mul,ascentWordMass,←sum_add_distrib]
    apply sum_congr rfl; intro j _; cases decide (i<j) <;> simp
  | cons b pre ih =>
    simp only [List.cons_append,ascentSuffix,←sum_add_distrib,sum_mul]
    apply sum_congr rfl; intro j _; split_ifs <;> first | simp | rw [←mul_add,ih,mul_assoc]

private theorem ascentLong {n : ℕ} (p : Fin n → ℝ) (k : ℕ) (i : Fin n) (h : n ≤ i.val + k) :
    ascentSuffix p (List.replicate k true) i=0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [List.replicate_succ,ascentSuffix]; apply sum_eq_zero; intro j _
    by_cases lt : i<j
    · have lt' : i.val < j.val := lt; simp [lt,ih j (by omega)]
    · simp [lt]

/-- **Strict runs determine the entire binary comparison history of an iid ordered source.**
Each neighboring pair emits true for a strict increase and false otherwise, including a tie.
Compare iid sources on two finite ordered alphabets, possibly of different sizes. Their
probabilities for every finite binary word coincide if and only if they agree on the
all-true words with fewer comparisons than the larger alphabet size. No particular
ordering of the atom weights and no no-ties assumption is required.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The
observational equivalence of ordered iid alphabets from binary comparison histories is proved
here. -/
theorem ascent_word_run_equivalence {n m : ℕ} (p : Fin n → ℝ) (q : Fin m → ℝ) :
    (∀ w,ascentWordMass p w=ascentWordMass q w) ↔ ∀ k<max n m,
      ascentWordMass p (List.replicate k true)=ascentWordMass q (List.replicate k true) := by
  refine ⟨fun h k _ => h _,fun data => ?_⟩
  have long {d : ℕ} (v : Fin d → ℝ) k (hk : d≤k) : ascentWordMass v (List.replicate k true)=0 := by
    dsimp only [ascentWordMass]; apply sum_eq_zero; intro i _
    rw [ascentLong v k i (by omega),mul_zero]
  have runs k :
      ascentWordMass p (List.replicate k true)=ascentWordMass q (List.replicate k true) := by
    by_cases h : k<max n m; · exact data _ h
    rw [long p _ (by omega),long q _ (by omega)]
  have split {d : ℕ} (v : Fin d → ℝ) a b :
      ascentWordMass v (a++false::b)=
        ascentWordMass v a*ascentWordMass v b-ascentWordMass v (a++true::b) := by
    apply eq_sub_iff_add_eq.mpr; dsimp only [ascentWordMass] at *
    rw [←sum_add_distrib,sum_mul]; apply sum_congr rfl; intro i _
    rw [←mul_add,ascentSplit,mul_assoc]; rfl
  have eq (w : List Bool) : ∀ k,ascentWordMass p (List.replicate k true++w)=
      ascentWordMass q (List.replicate k true++w) := by
    induction w with
    | nil => simpa only [List.append_nil] using runs
    | cons b w ih =>
      intro k; have nxt := ih (k+1); rw [List.replicate_succ',List.append_assoc] at nxt
      cases b
      · rw [split,split,runs,show ascentWordMass p w=ascentWordMass q w by simpa using ih 0]
        exact congrArg (fun x : ℝ => _-x) nxt
      · exact nxt
  exact fun w => by simpa using eq w 0

end MathlibExt.Probability
