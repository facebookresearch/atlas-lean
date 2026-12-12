/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.Certificate
public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Ring

@[expose] public section

namespace StatMech.OSSS.DecisionTree

open Finset
open scoped BigOperators

open BooleanCube

private def toggle {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :=
  if i ∈ S then S.erase i else insert i S

private lemma flip_twice {n} (i : Fin n) (S : Finset (Fin n)) : toggle i (toggle i S) = S := by
  by_cases h : i ∈ S <;> simp [toggle,h]

private lemma step {n} (i : Fin n) (S : Finset (Fin n)) (x : BoolCube n) :
    cubeVal (x i) * cubeChi n S x = cubeChi n (toggle i S) x := by
  by_cases h : i ∈ S
  · simp only [toggle,h,ite_true,cubeChi]; rw [← mul_prod_erase S (fun j => cubeVal (x j)) h,
      ← mul_assoc,cubeVal_mul_self,one_mul]
  · simp [toggle,h,cubeChi]

private lemma node_coeff {n} (i : Fin n) (f g : BoolCube n → ℝ) (S : Finset (Fin n)) :
    2 * boolFourierCoeff n (fun x => if x i then f x else g x) S =
      boolFourierCoeff n f S + boolFourierCoeff n g S +
        (boolFourierCoeff n f (toggle i S) - boolFourierCoeff n g (toggle i S)) := by
  simp only [boolFourierCoeff_eq_expect,mul_expect, ← expect_sub_distrib, ← expect_add_distrib]
  apply expect_congr rfl; intro x _; rw [← step]; cases h : x i <;> simp [cubeVal] <;> ring

private noncomputable abbrev leaves {E : Type*} (T : StatMech.OSSS.DecisionTree E) : ℕ :=
  T.rec (motive := fun _ => ℕ) (fun _ => 1) (fun _ _ _ u v => u+v)

/-- **Spectral limits of a decision tree.** A binary decision tree on $n$ bits has depth $k$
(the maximum number of queries on a path) and $s$ leaves. Give its two output symbols any
integer values. In the expansion of the resulting real function in parity characters, at
most $s2^k$ coefficients are nonzero, and every coefficient multiplied by $2^k$ is integral.
A parity character multiplies the input signs at the positions of its index. Repeated queries
are allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §3.2, Proposition 3.16, p. 74, for decision trees as in Definition 3.13,
p. 73, which never query a coordinate twice on a path. There the sparsity clause is stated for
real-valued and the granularity clause for integer-valued functions; the extension to trees with
repeated queries is proved here. -/
theorem decision_tree_spectral_granularity {n : ℕ} (T : StatMech.OSSS.DecisionTree (Fin n))
    (b : Bool → ℤ) :
    let s : ℕ := T.rec (motive := fun _ => ℕ) (fun _ => 1) (fun _ _ _ u v => u+v)
    let a := boolFourierCoeff n (fun x => (b (T.eval x) : ℝ))
    (univ.filter (fun S => a S ≠ 0)).card ≤ s * 2^T.depth ∧
      ∀ S, ∃ z : ℤ, (2:ℝ)^T.depth * a S = z := by
  classical
  change (univ.filter (fun S => boolFourierCoeff n (fun x => (b (T.eval x):ℝ)) S ≠ 0)).card ≤
    leaves T * 2^T.depth ∧ ∀ S, ∃ z : ℤ, (2:ℝ)^T.depth *
      boolFourierCoeff n (fun x => (b (T.eval x):ℝ)) S = z
  induction T with
  | leaf t =>
    simp only [eval,depth,leaves,pow_zero,mul_one,one_mul,boolFourierCoeff_const]
    constructor
    · have small :
          (univ.filter (fun S : Finset (Fin n) => (if S = ∅ then (b t : ℝ) else 0) ≠ 0)) ⊆ {∅} := by
        intro S hs; by_contra ne; exact (mem_filter.mp hs).2 (ite_eq_right (by simpa using ne))
      simpa using card_le_card small
    · intro S; by_cases e : S = ∅
      · exact ⟨b t,by simp [e]⟩
      · exact ⟨0,by simp [e]⟩
  | node i L R il ir =>
    let k := max L.depth R.depth
    let A := boolFourierCoeff n (fun x => (b (L.eval x) : ℝ))
    let B := boolFourierCoeff n (fun x => (b (R.eval x) : ℝ))
    let C := boolFourierCoeff n (fun x => (b ((node i L R).eval x) : ℝ))
    have key S : 2*C S = A S + B S + (A (toggle i S) - B (toggle i S)) := by
      simpa only [C,A,B,eval,apply_ite] using node_coeff i (fun x => (b (L.eval x) : ℝ))
        (fun x => (b (R.eval x) : ℝ)) S
    let U := (univ.filter (fun S => A S ≠ 0)) ∪ (univ.filter (fun S => B S ≠ 0))
    have bound : U.card ≤ leaves L*2^k + leaves R*2^k := by
      apply (card_union_le ..).trans; apply Nat.add_le_add
      · exact il.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (le_max_left ..)))
      · exact ir.1.trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (le_max_right ..)))
    have dep : (node i L R).depth = k+1 := Nat.add_comm ..
    constructor
    · have sub : univ.filter (fun S => C S ≠ 0) ⊆ U ∪ U.image (toggle i) := by
        intro S h; by_contra no; have outside := not_or.mp (fun e => no (mem_union.mpr e))
        have two : toggle i S ∉ U := fun ht => outside.2 (mem_image.mpr ⟨_,ht,flip_twice ..⟩)
        have zero U' (hU : U' ∉ U) : A U' = 0 ∧ B U' = 0 := by simpa [U] using hU
        have q := key S
        rw [(zero _ outside.1).1,(zero _ outside.1).2,(zero _ two).1,(zero _ two).2] at q
        exact (mem_filter.mp h).2 (by linarith)
      calc _ ≤ _ := card_le_card sub
           _ ≤ U.card + U.card := (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
           _ ≤ _ := by rw [dep]; change _ ≤ (leaves L + leaves R)*2^(k+1)
                       rw [pow_succ, ← Nat.mul_assoc, Nat.add_mul]; omega
    · have lift {a : ℝ} {d : ℕ} (le : d ≤ k) (z : ∃ t : ℤ, (2:ℝ)^d*a = t) :
          ∃ t : ℤ, (2:ℝ)^k*a = t := by
        obtain ⟨t,eq⟩ := z; refine ⟨(2:ℤ)^(k-d)*t,?_⟩
        conv_lhs => rw [← Nat.sub_add_cancel le,pow_add,mul_assoc,eq]
        push_cast; rfl
      intro S; obtain ⟨u,hu⟩ := lift (le_max_left ..) (il.2 S)
      obtain ⟨v,hv⟩ := lift (le_max_right ..) (ir.2 S)
      obtain ⟨u',hu'⟩ := lift (le_max_left ..) (il.2 (toggle i S))
      obtain ⟨v',hv'⟩ := lift (le_max_right ..) (ir.2 (toggle i S))
      refine ⟨u+v+(u'-v'),?_⟩; rw [dep]; change (2:ℝ)^(k+1)*C S = _
      push_cast; rw [pow_succ,mul_assoc,key,mul_add,mul_add,mul_sub]; exact_mod_cast congrArg₂
        (· + ·) (congrArg₂ (· + ·) hu hv) (congrArg₂ (· - ·) hu' hv')

end StatMech.OSSS.DecisionTree
