/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.OSSS
public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace StatMech.OSSS.DecisionTree

open Finset
open scoped BigOperators

open BooleanCube

private abbrev Trace (n : ℕ) := List (Fin n × Bool) × Bool
private def prepend {n} (i : Fin n) (v : Bool) (p : Trace n) : Trace n := ((i,v)::p.1,p.2)
private def paths {n} : StatMech.OSSS.DecisionTree (Fin n) → Finset (Trace n)
  | .leaf b => {([],b)}
  | .node i t f => (paths t).image (prepend i true) ∪ (paths f).image (prepend i false)
private def follows {n} (x : BoolCube n) (p : Trace n) : Prop := ∀ l ∈ p.1, x l.1 = l.2
private def walk {n} : StatMech.OSSS.DecisionTree (Fin n) → BoolCube n → Trace n
  | .leaf b, _ => ([],b)
  | .node i t f, x => if x i then prepend i true (walk t x) else prepend i false (walk f x)
private lemma facts {n} (T : StatMech.OSSS.DecisionTree (Fin n)) (x : BoolCube n) :
    walk T x ∈ paths T ∧ follows x (walk T x) ∧ (walk T x).2 = T.eval x ∧
      ∀ p ∈ paths T, follows x p → p = walk T x := by
  have cons (i v p) : follows x (prepend i v p) ↔ x i = v ∧ follows x p := by
    simp [follows,prepend]
  induction T with
  | leaf b => simp [paths,walk,eval,follows]
  | node i t f ht hf =>
    have unique (p) (hp : p ∈ paths (.node i t f)) (h : follows x p) :
        p = walk (.node i t f) x := by
      rcases mem_union.mp hp with hl|hr
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp hl; obtain ⟨e,sat⟩ := (cons ..).mp h
        simp [walk,e,ht.2.2.2 _ hq sat]
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp hr; obtain ⟨e,sat⟩ := (cons ..).mp h
        simp [walk,e,hf.2.2.2 _ hq sat]
    cases e : x i
    · exact ⟨by simpa [walk,e,paths] using Or.inr (mem_image_of_mem (prepend i false) hf.1),
        by simpa [walk,e,cons] using hf.2.1,by simpa [walk,e,eval,prepend] using hf.2.2.1,unique⟩
    · exact ⟨by simpa [walk,e,paths] using Or.inl (mem_image_of_mem (prepend i true) ht.1),
        by simpa [walk,e,cons] using ht.2.1,by simpa [walk,e,eval,prepend] using ht.2.2.1,unique⟩

private def vars {n} (p : Trace n) := p.1.toFinset.image Prod.fst
private lemma agree {n} {x y : BoolCube n} (p : Trace n) (h : follows x p)
    (a : ∀ i ∈ vars p, y i = x i) : follows y p := fun _l hl =>
  (a _ (mem_image_of_mem _ (List.mem_toFinset.mpr hl))).trans (h _ hl)

private lemma termMass {n : ℕ} (J : Finset (Fin n)) (b : BoolCube n) :
    (𝔼 x : BoolCube n, if ∀ i ∈ J, x i = b i then (1 : ℝ) else 0) = 1 / 2 ^ J.card := by
  classical
  let box := Fintype.piFinset (fun i => if i ∈ J then {b i} else univ)
  have eq : (univ.filter fun x : BoolCube n => ∀ i ∈ J, x i = b i) = box := by
    ext x; simp only [mem_filter, mem_univ, true_and, box, Fintype.mem_piFinset]
    constructor <;> intro h i
    · by_cases hi : i ∈ J <;> simp_all
    · intro hi; simpa [hi] using h i
  have count : box.card = 2 ^ (n - J.card) := by
    rw [Fintype.card_piFinset]
    simp_rw [apply_ite card, card_singleton, card_univ, Fintype.card_bool]
    simp [prod_ite, filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ J)]
  rw [expect_eq_sum_div_two_pow, sum_boole, eq, count]
  push_cast
  have hn : n - J.card + J.card = n := Nat.sub_add_cancel (by simpa using J.card_le_univ)
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [← pow_add, hn, one_mul]



private lemma count_le {n : ℕ} (T : StatMech.OSSS.DecisionTree (Fin n)) :
    (paths T).card ≤ T.rec (motive := fun _ => ℕ) (fun _ => 1) (fun _ _ _ l r => l+r) := by
  induction T with
  | leaf b => simp [paths]
  | node i t f ht hf => exact (card_union_le ..).trans (Nat.add_le_add
      ((card_image_le).trans ht) ((card_image_le).trans hf))

/-- **Leaf count controls the Fourier tail of a decision tree.** For a Boolean decision tree
with $s$ leaves, the squared Fourier coefficients of its sign output at degrees above $d$ sum
to at most $s/2^{d+1}$. In particular their sum is at most $\varepsilon$ for an integer cutoff
$d$ with $2^{d+1}\ge s/\varepsilon$ and $\varepsilon>0$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §3.2, Proposition 3.17, p. 74; §3.6, Exercise 3.22, p. 87.
The power-of-two bound states the cutoff without logarithmic rounding. The proof
also permits a coordinate to occur repeatedly on a path. -/
theorem decision_tree_spectral_tail {n : ℕ} (T : StatMech.OSSS.DecisionTree (Fin n)) (d : ℕ) :
    let s : ℕ := T.rec (motive := fun _ => ℕ) (fun _ => 1) (fun _ _ _ l r => l+r)
    (∑ S : Finset (Fin n) with d < S.card, boolFourierCoeff n (fun x => cubeVal (T.eval x)) S ^ 2) ≤
      (Nat.cast s : ℝ) / (2 : ℝ)^(d+1) := by
  classical
  intro s
  let P := paths T
  let F (x : BoolCube n) := cubeVal (T.eval x)
  let term (p : Trace n) (x : BoolCube n) :=
    if (vars p).card ≤ d ∧ follows x p then cubeVal p.2 else 0
  let g (x : BoolCube n) := ∑ p ∈ P, term p x
  let loss (p : Trace n) (x : BoolCube n) : ℝ := if d < (vars p).card ∧ follows x p then 1 else 0
  have values (x) : g x = term (walk T x) x := by
    obtain ⟨hm,_,_,un⟩ := facts T x
    apply sum_eq_single _ _ (fun h => (h hm).elim); intro p hp ne
    simp [term,show ¬ follows x p from fun a => ne (un _ hp a)]
  have point (x) : (F x - g x)^2 ≤ ∑ p ∈ P, loss p x := by
    obtain ⟨hm,hs,out,_⟩ := facts T x
    have le := single_le_sum (s := P) (f := fun p => loss p x)
      (fun p _ => by dsimp [loss]; split <;> norm_num) hm
    refine le.trans' ?_; rw [values]; by_cases small : (vars (walk T x)).card ≤ d <;>
      cases h : T.eval x <;> simp [term,loss,hs,out,small,F,h,not_lt_of_ge,lt_of_not_ge]
  have cost p : (𝔼 x, loss p x) ≤ 1/(2 : ℝ)^(d+1) := by
    by_cases large : d < (vars p).card
    · by_cases reach : ∃ x, follows x p
      · obtain ⟨y,hy⟩ := reach
        have eq (x) : follows x p ↔ ∀ i ∈ vars p, x i = y i := by
          refine ⟨fun sat i hi => ?_,agree p hy⟩
          obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
          exact (sat _ (List.mem_toFinset.mp hl)).trans (hy _ (List.mem_toFinset.mp hl)).symm
        simp only [loss,large,true_and,eq,termMass]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) large)
      · push Not at reach; simp [loss,reach]
    · simp [loss,large]
  have deg (S : Finset (Fin n)) (hS : d < S.card) : boolFourierCoeff n g S = 0 := by
    rw [boolFourierCoeff_eq_expect]; simp only [g,sum_mul,expect_sum_comm]; apply sum_eq_zero
    intro p _; rw [← boolFourierCoeff_eq_expect]
    by_cases small : (vars p).card ≤ d
    · have miss : ¬S ⊆ vars p := fun h => (card_le_card h).not_gt (lt_of_le_of_lt small hS)
      obtain ⟨i,hi,unused⟩ := not_subset.mp miss
      have ign (x) : follows (flipCoord x i) p ↔ follows x p := by
        have same (j) (hj : j ∈ vars p) :=
          flipCoord_apply_of_ne x (show j ≠ i from fun e => unused (e ▸ hj))
        exact ⟨fun h => agree p h fun j hj => (same j hj).symm,fun h => agree p h same⟩
      have eq : (fun x => term p (flipCoord x i)) = term p := funext fun x => by simp [term,ign]
      have h := boolFourierCoeff_comp_flipCoord (term p) i S; rw [eq] at h; simp [hi] at h; linarith
    · simp [term,small]
  have num : P.card ≤ s := count_le T
  calc _ = ∑ S : Finset (Fin n) with d < S.card, boolFourierCoeff n (fun x => F x-g x) S ^ 2 := by
         refine sum_congr rfl fun S hs => ?_
         rw [boolFourierCoeff_sub,deg S (mem_filter.mp hs).2,sub_zero]
       _ ≤ ∑ S, boolFourierCoeff n (fun x => F x-g x) S ^ 2 :=
         sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
       _ = 𝔼 x, (F x - g x)^2 := (expect_sq_eq_sum_boolFourierCoeff_sq _).symm
       _ ≤ 𝔼 x, ∑ p ∈ P, loss p x := expect_le_expect fun x _ => point x
       _ = _ := expect_sum_comm ..
       _ ≤ ∑ _p ∈ P, 1/(2 : ℝ)^(d+1) := sum_le_sum fun p _ => cost p
       _ ≤ _ := by
         simp only [sum_const,nsmul_eq_mul,div_eq_mul_inv,one_mul]
         exact mul_le_mul_of_nonneg_right (by exact_mod_cast num) (by positivity)

end StatMech.OSSS.DecisionTree
