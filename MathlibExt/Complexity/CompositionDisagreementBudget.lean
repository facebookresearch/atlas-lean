/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Finset

/-- **The disagreement bound for composed labels is sharp for arbitrary finite couplings.**
Under any finite joint law for two Boolean feature vectors, the probability their output
labels differ is at most the sum of their coordinate mismatch probabilities. Equality holds
precisely when every positive-mass sample with a mismatch has exactly one and has different
outputs. Any prescribed list of nonnegative mismatch probabilities summing to at most one
is attainable with equality under a suitable joint law and Boolean output rule.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.44, p. 64, which asks for a sum bound on the noise
sensitivity of a Boolean composition on the uniform cube. The extension to any finite
nonnegative joint masses, equality criterion and sharp construction for disjoint prescribed
error masses of total at most one are proved here; the construction is not claimed for a fixed
cube noise law. -/
theorem composition_disagreement_budget {I Ω : Type*} [Fintype I] [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z) (X Y : Ω → I → Bool) (g : (I → Bool) → Bool) :
    let D := fun z => (univ : Finset I).filter fun i => X z i ≠ Y z i
    let p := fun i => ∑ z, if X z i ≠ Y z i then w z else 0
    let q := ∑ z, if g (X z) ≠ g (Y z) then w z else 0
    q ≤ ∑ i, p i ∧ (q = ∑ i, p i ↔ ∀ z, 0 < w z → (D z).Nonempty →
      (D z).card = 1 ∧ g (X z) ≠ g (Y z)) ∧
      ∀ ε : I → ℝ, (∀ i, 0 ≤ ε i) → (∑ i, ε i) ≤ 1 →
        ∃ (v : Option I → ℝ) (L R : Option I → I → Bool) (h : (I → Bool) → Bool),
          (∀ z, 0 ≤ v z) ∧ (∑ z, v z) = 1 ∧
          (∀ i, (∑ z, if L z i ≠ R z i then v z else 0) = ε i) ∧
          (∑ z, if h (L z) ≠ h (R z) then v z else 0) = ∑ i, ε i := by
  classical
  intro D p q
  let out z : ℕ := if g (X z) ≠ g (Y z) then 1 else 0
  have non z : (D z).Nonempty ↔ X z ≠ Y z := by simp [D,Finset.Nonempty,Function.ne_iff]
  have le z : out z ≤ (D z).card := by
    dsimp [out]; split_ifs with diff
    · exact Nat.zero_le _
    · exact ((non z).mpr (fun h => diff (congrArg g h))).card_pos
  have budget : (∑ i, p i) = ∑ z, w z * (D z).card := by
    dsimp only [p]; rw [sum_comm]; apply sum_congr rfl; intro z _
    simp [D,sum_ite, mul_comm, nsmul_eq_mul]
  have total : q = ∑ z, w z * (out z : ℝ) := by
    dsimp only [q,out]; apply sum_congr rfl; intro z _; split_ifs <;> simp
  let d z := w z * (((D z).card : ℝ) - out z)
  have nn z : 0 ≤ d z := mul_nonneg (hw z) (sub_nonneg.mpr (by exact_mod_cast le z))
  have gap : (∑ i, p i) - q = ∑ z, d z := by rw [budget,total,← sum_sub_distrib]; simp [d,mul_sub]
  refine ⟨sub_nonneg.mp (gap ▸ sum_nonneg fun z _ => nn z), ?_, ?_⟩
  · rw [eq_comm,← sub_eq_zero,gap,sum_eq_zero_iff_of_nonneg fun z _ => nn z]; constructor
    · intro all z pos nz
      have h := sub_eq_zero.mp ((mul_eq_zero.mp (all z (mem_univ _))).resolve_left pos.ne')
      have eq : (D z).card = out z := by exact_mod_cast h
      dsimp [out] at eq; split_ifs at eq with diff
      · exact (nz.card_pos.ne' eq).elim
      · exact ⟨eq,diff⟩
    · intro all z _; rcases (hw z).eq_or_lt with zero|pos
      · simp [d,← zero]
      · by_cases nz : (D z).Nonempty
        · obtain ⟨one,diff⟩ := all z pos nz; simp [d,one,out,diff]
        · have eq : X z = Y z := not_ne_iff.mp (fun h => nz ((non z).mpr h))
          simp [d,D,eq,out]
  · intro ε hε cap
    let v : Option I → ℝ := Option.elim' (1-∑ i, ε i) ε
    let R := fun (z : Option I) i => decide (z = some i)
    let h := fun u : I → Bool => decide (∃ i, u i = true)
    refine ⟨v, fun _ _ => false, R, h, ?_, ?_, ?_, ?_⟩
    · rintro (_|i); exacts [sub_nonneg.mpr cap,hε i]
    · rw [Fintype.sum_option]; dsimp [v]; ring
    · intro i; rw [Fintype.sum_option]; simp [R,v]
    · rw [Fintype.sum_option]; simp [h,R,v]

end MathlibExt.Probability
