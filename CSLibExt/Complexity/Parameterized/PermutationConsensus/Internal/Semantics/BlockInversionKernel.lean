/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestBlockRelative
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-! # The inversion matrix of a word and the cut permutation

A word `g` is a permutation of `Fin n`; its letter at position `r` is `g r`. The inversion matrix
`inversionMatrix g` over `ZMod 2` has entry `1` exactly at pairs of letters that are in the
opposite relative order in `g` and in the identity word. The cut permutation `cutPerm g`
(`referenceCycle⁻¹ * successor g` on `Fin (n + 1)`) is the permutation whose cycle count gives
Christie's block-interchange distance to the identity word. A non-constant function on the cuts
invariant under `cutPerm g` produces a nonzero vector in the kernel of the inversion matrix.
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm
open scoped Matrix

variable {n : ℕ}

/-- The inversion matrix of the word `g` over `ZMod 2`. -/
def inversionMatrix (g : Perm (Fin n)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => if (i < j ↔ g⁻¹ i < g⁻¹ j) then 0 else 1

/-- The permutation of the cuts `0, …, n` that sends each cut to the cut before the successor
of the letter after it. -/
def cutPerm (g : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  (referenceCycle n)⁻¹ * successor g

/-- The cut before the letter at position `r`, and the last cut for `r = n`. -/
def endLetter (g : Perm (Fin n)) (r : ℕ) : Fin (n + 1) :=
  if h : r < n then (g ⟨r, h⟩).castSucc else Fin.last n

lemma rot_castSucc (j : Fin n) : referenceCycle n j.castSucc = j.succ := by
  apply Fin.ext
  have h : j.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
  simp [referenceCycle]

lemma rot_symm_succ (j : Fin n) : (referenceCycle n)⁻¹ j.succ = j.castSucc := by
  rw [Perm.inv_def, Equiv.symm_apply_eq]
  exact (rot_castSucc j).symm

lemma successor_apply (g : Perm (Fin n)) (x : Fin (n + 1)) :
    successor g x = anchored g (referenceCycle n ((anchored g).symm x)) := by
  simp [successor]

lemma anchored_symm_zero (g : Perm (Fin n)) : (anchored g).symm 0 = 0 := by
  rw [Equiv.symm_apply_eq]
  exact (anchored_zero g).symm

lemma cutPerm_zero (g : Perm (Fin n)) : cutPerm g 0 = endLetter g 0 := by
  cases n with
  | zero =>
    apply Fin.ext
    have h1 := (cutPerm g 0).isLt
    have h2 := (endLetter g 0).isLt
    omega
  | succ k =>
    have h0 : referenceCycle (k + 1) (0 : Fin (k + 2)) = (0 : Fin (k + 1)).succ := by
      apply Fin.ext
      simp [referenceCycle]
    rw [cutPerm, Perm.mul_apply, successor_apply, anchored_symm_zero, h0, anchored_succ,
      rot_symm_succ, endLetter]
    simp only [Nat.succ_pos k, ↓reduceDIte]
    rfl

lemma cutPerm_succ (g : Perm (Fin n)) (s : Fin n) :
    cutPerm g (g s).succ = endLetter g (s.val + 1) := by
  have hx : (g s).succ = anchored g s.succ := (anchored_succ g s).symm
  rw [cutPerm, Perm.mul_apply, hx, successor_apply, Equiv.symm_apply_apply]
  by_cases h : s.val + 1 < n
  · have hr : referenceCycle n s.succ = (⟨s.val + 1, h⟩ : Fin n).succ := by
      apply Fin.ext
      have hne : s.succ ≠ Fin.last n := by
        intro e
        have := congrArg Fin.val e
        simp at this
        omega
      change (finRotate (n + 1) s.succ : ℕ) = _
      rw [coe_finRotate_of_ne_last hne]
      simp
    rw [hr, anchored_succ, rot_symm_succ, endLetter]
    simp only [h, ↓reduceDIte]
  · have hs : s.succ = Fin.last n := by
      apply Fin.ext
      simp
      omega
    rw [hs, referenceCycle, finRotate_last, anchored_zero, endLetter]
    simp only [h, ↓reduceDIte]
    rw [Perm.inv_def, Equiv.symm_apply_eq]
    exact finRotate_last.symm

/-- The candidate kernel vector built from a function `y` on the cuts. -/
def kernelVec (y : Fin (n + 1) → ZMod 2) : Fin n → ZMod 2 :=
  fun ℓ => y ℓ.succ + y ℓ.castSucc

private lemma zmod_two_two : (2 : ZMod 2) = 0 := by decide

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  linear_combination a * zmod_two_two

/-- Prefix sums of `kernelVec y` over the letters below `k` telescope. -/
lemma sum_lt_kernelVec (y : Fin (n + 1) → ZMod 2) :
    ∀ k (hk : k ≤ n), (∑ j : Fin n, if j.val < k then kernelVec y j else 0) =
      y ⟨k, Nat.lt_succ_of_le hk⟩ + y 0 := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
    exact (zmod_two_add_self _).symm
  | succ k ih =>
    intro hk
    have hk' : k < n := hk
    have hsplit : ∀ j : Fin n, (if j.val < k + 1 then kernelVec y j else 0) =
        (if j.val < k then kernelVec y j else 0) + (if j = ⟨k, hk'⟩ then kernelVec y j else 0) := by
      intro j
      by_cases h1 : j.val < k
      · have : j ≠ ⟨k, hk'⟩ := fun e => by simp [e] at h1
        simp [h1, this, show j.val < k + 1 from by omega]
      · by_cases h2 : j = ⟨k, hk'⟩
        · subst h2; simp
        · have : ¬ j.val < k + 1 := by
            intro h3
            apply h2
            apply Fin.ext
            simp only
            omega
          simp [h1, h2, this]
    rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib, ih (Nat.le_of_lt hk'),
      Finset.sum_ite_eq' Finset.univ (⟨k, hk'⟩ : Fin n) (fun j => kernelVec y j)]
    simp only [Finset.mem_univ, ↓reduceIte, kernelVec]
    have e1 : (⟨k, hk'⟩ : Fin n).succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
    have e2 : (⟨k, hk'⟩ : Fin n).castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk')⟩ := rfl
    rw [e1, e2]
    linear_combination (y ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk')⟩) * zmod_two_two


lemma sum_lt_succ {α : Type*} [AddCommMonoid α] (h : Fin n → α) (k : ℕ) (hk : k < n) :
    (∑ j : Fin n, if j.val < k + 1 then h j else 0) =
      (∑ j : Fin n, if j.val < k then h j else 0) + h ⟨k, hk⟩ := by
  have hsplit : ∀ j : Fin n, (if j.val < k + 1 then h j else 0) =
      (if j.val < k then h j else 0) + (if j = ⟨k, hk⟩ then h j else 0) := by
    intro j
    by_cases h1 : j.val < k
    · have : j ≠ ⟨k, hk⟩ := fun e => by simp [e] at h1
      simp [h1, this, show j.val < k + 1 from by omega]
    · by_cases h2 : j = ⟨k, hk⟩
      · subst h2; simp
      · have : ¬ j.val < k + 1 := by
          intro h3
          apply h2
          apply Fin.ext
          simp only
          omega
        simp [h1, h2, this]
  rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ (⟨k, hk⟩ : Fin n) (fun j => h j)]
  simp

/-- Prefix sums of `kernelVec y` along the word `g` telescope when `y` is `cutPerm g`-invariant. -/
lemma sum_pos_lt_kernelVec (g : Perm (Fin n)) (y : Fin (n + 1) → ZMod 2)
    (hy : ∀ z, y (cutPerm g z) = y z) :
    ∀ r, r ≤ n → (∑ s : Fin n, if s.val < r then kernelVec y (g s) else 0) =
      y (endLetter g 0) + y (endLetter g r) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
    exact (zmod_two_add_self _).symm
  | succ r ih =>
    intro hr
    have hr' : r < n := hr
    rw [sum_lt_succ (fun s => kernelVec y (g s)) r hr', ih (Nat.le_of_lt hr')]
    have h1 : y (g ⟨r, hr'⟩).succ = y (endLetter g (r + 1)) := by
      rw [← hy, cutPerm_succ]
    have h2 : y (g ⟨r, hr'⟩).castSucc = y (endLetter g r) := by
      simp only [endLetter, hr', ↓reduceDIte]
    simp only [kernelVec]
    rw [h1, h2]
    linear_combination (y (endLetter g r)) * zmod_two_two

lemma inversionMatrix_apply_eq (g : Perm (Fin n)) (i j : Fin n) :
    inversionMatrix g i j =
      (if j < i then 1 else 0) + (if g⁻¹ j < g⁻¹ i then 1 else 0) := by
  have hne : i.val = j.val ↔ (g⁻¹ i).val = (g⁻¹ j).val := by
    rw [Fin.val_inj, Fin.val_inj]
    exact ⟨fun e => by rw [e], fun e => g⁻¹.injective e⟩
  simp only [inversionMatrix, Matrix.of_apply, Fin.lt_def]
  split_ifs <;> first | decide | (exfalso; omega)

/-- A function on the cuts that is invariant under `cutPerm g` gives a vector in the kernel of the
inversion matrix. -/
theorem inversionMatrix_mulVec_kernelVec (g : Perm (Fin n)) (y : Fin (n + 1) → ZMod 2)
    (hy : ∀ z, y (cutPerm g z) = y z) : inversionMatrix g *ᵥ kernelVec y = 0 := by
  ext i
  have hP : (∑ j : Fin n, if j < i then kernelVec y j else 0) =
      y i.castSucc + y 0 := by
    have := sum_lt_kernelVec y i.val (Nat.le_of_lt i.isLt)
    exact this
  have hQ : (∑ j : Fin n, if g⁻¹ j < g⁻¹ i then kernelVec y j else 0) =
      y (endLetter g 0) + y i.castSucc := by
    have h1 := sum_pos_lt_kernelVec g y hy (g⁻¹ i).val (Nat.le_of_lt (g⁻¹ i).isLt)
    have h2 : endLetter g (g⁻¹ i).val = i.castSucc := by
      simp [endLetter]
    rw [h2] at h1
    rw [← h1, ← Equiv.sum_comp g]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [Perm.inv_def, Equiv.symm_apply_apply]
    rfl
  have hz : y (endLetter g 0) = y 0 := by rw [← cutPerm_zero, hy]
  simp only [Matrix.mulVec, dotProduct, inversionMatrix_apply_eq, add_mul, Finset.sum_add_distrib,
    Pi.zero_apply]
  have e1 : ∀ (c : Prop) [Decidable c] (a : ZMod 2), (if c then (1 : ZMod 2) else 0) * a =
      if c then a else 0 := by
    intro c _ a; by_cases hc : c <;> simp [hc]
  simp only [e1, hP, hQ, hz]
  linear_combination (y i.castSucc + y 0) * zmod_two_two

lemma kernelVec_ne_zero (y : Fin (n + 1) → ZMod 2) (h : ∃ a b, y a ≠ y b) :
    kernelVec y ≠ 0 := by
  intro h0
  obtain ⟨a, b, hab⟩ := h
  have key : ∀ k (hk : k ≤ n), y ⟨k, Nat.lt_succ_of_le hk⟩ = y 0 := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have hk' : k < n := hk
      have h1 := congrFun h0 ⟨k, hk'⟩
      simp only [kernelVec, Pi.zero_apply] at h1
      have h2 := ih (Nat.le_of_lt hk')
      have hs : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide
      have h3 := hs _ _ h1
      exact h3.trans h2
  apply hab
  have ha := key a.val (Nat.le_of_lt_succ a.isLt)
  have hb := key b.val (Nat.le_of_lt_succ b.isLt)
  simp only [Fin.eta] at ha hb
  exact ha.trans hb.symm

/-- If the inversion matrix is invertible, every point of the cuts lies in the cycle of `0`
under `cutPerm`. -/
theorem sameCycle_zero_of_isUnit_det (g : Perm (Fin n))
    (h : IsUnit (Matrix.det (inversionMatrix g))) (z : Fin (n + 1)) :
    (cutPerm g).SameCycle 0 z := by
  by_contra hz
  have hz' : ¬ (cutPerm g).SameCycle z 0 := fun e => hz e.symm
  classical
  let y : Fin (n + 1) → ZMod 2 := fun a => if (cutPerm g).SameCycle z a then 1 else 0
  have hy : ∀ a, y (cutPerm g a) = y a := by
    intro a
    simp only [y, Equiv.Perm.sameCycle_apply_right]
  have hne : ∃ a b, y a ≠ y b := by
    refine ⟨z, 0, ?_⟩
    simp [y, hz', Equiv.Perm.SameCycle.refl]
  have hker := inversionMatrix_mulVec_kernelVec g y hy
  have hdet : Matrix.det (inversionMatrix g) ≠ 0 := by
    intro h0
    rw [h0] at h
    exact not_isUnit_zero h
  exact kernelVec_ne_zero y hne (Matrix.eq_zero_of_mulVec_eq_zero hdet hker)

end Cslib.Complexity.PermutationConsensus.ClosestSearch
