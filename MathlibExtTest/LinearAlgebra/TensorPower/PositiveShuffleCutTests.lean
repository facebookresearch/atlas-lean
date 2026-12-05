/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorPower.ShuffleCuts
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Positive signed shuffles and degree-two cut values over the integers

For V = Fin 3 → ℤ, the (1,2) signed shuffle of the three coordinate basis vectors
is the ordered word 012 minus 102 plus 120. The last term uses the inverse of the
shuffle permutation; the direct-permutation word 201 has a different coordinate.

The full degree-two cut sum on 01 is 3 • 01 - 10. This retains both unit cuts,
the proper (1,1) cut, the actual tensor-degree casts, and the negative transposition.
-/

noncomputable section

open AlgebraicTopology.EilenbergZilber
open scoped TensorProduct BigOperators

namespace PositiveShuffleCutTests

local instance : DecidableEq (Shuffle 1 2) := fun s t =>
  decidable_of_iff (s.perm = t.perm) ⟨Shuffle.ext, fun h => h ▸ rfl⟩

local instance : DecidableEq (Shuffle 1 1) := fun s t =>
  decidable_of_iff (s.perm = t.perm) ⟨Shuffle.ext, fun h => h ▸ rfl⟩

private abbrev V := Fin 3 → ℤ
private def e (i : Fin 3) : V := fun j => if j = i then 1 else 0
private def word012 : Fin 3 → V := ![e 0, e 1, e 2]
private def word102 : Fin 3 → V := ![e 1, e 0, e 2]
private def word120 : Fin 3 → V := ![e 1, e 2, e 0]
private def word201 : Fin 3 → V := ![e 2, e 0, e 1]
private def word01 : Fin 2 → V := ![e 0, e 1]
private def word10 : Fin 2 → V := ![e 1, e 0]
private def left12 : Fin 1 → V := fun _ => e 0
private def right12 : Fin 2 → V := ![e 1, e 2]
private def left11 : Fin 1 → V := fun _ => e 0
private def right11 : Fin 1 → V := fun _ => e 1
private def swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def cycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
private def swap2 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private lemma shuffle12_of_right (σ : Equiv.Perm (Fin 3)) (hr : σ 1 < σ 2) :
    IsShuffle (p := 1) (q := 2) σ := by
  constructor
  · intro i j hij
    fin_cases i
    fin_cases j
    exact False.elim ((by decide : ¬ ((0 : Fin 1) < 0)) hij)
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim ((by decide : ¬ ((0 : Fin 2) < 0)) hij)
    · exact hr
    · exact False.elim ((by decide : ¬ ((1 : Fin 2) < 0)) hij)
    · exact False.elim ((by decide : ¬ ((1 : Fin 2) < 1)) hij)

private def sh0 : Shuffle 1 2 := ⟨1, shuffle12_of_right 1 (by decide)⟩
private def sh1 : Shuffle 1 2 := ⟨swap01, shuffle12_of_right swap01 (by decide)⟩
private def sh2 : Shuffle 1 2 := ⟨cycle, shuffle12_of_right cycle (by decide)⟩

private lemma perm12_cases (σ : Equiv.Perm (Fin 3)) (hr : σ 1 < σ 2) :
    σ = 1 ∨ σ = swap01 ∨ σ = cycle := by
  have h01 : σ 0 ≠ σ 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (σ.injective h)
  have h02 : σ 0 ≠ σ 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (σ.injective h)
  have h01v : (σ 0).val ≠ (σ 1).val := fun h => h01 (Fin.ext h)
  have h02v : (σ 0).val ≠ (σ 2).val := fun h => h02 (Fin.ext h)
  have h1b := (σ 1).isLt
  have h2b := (σ 2).isLt
  have hrv : (σ 1).val < (σ 2).val := hr
  generalize h0 : σ (0 : Fin 3) = a at h01v h02v
  fin_cases a
  · change (0 : ℕ) ≠ (σ 1).val at h01v
    change (0 : ℕ) ≠ (σ 2).val at h02v
    have h1 : σ 1 = (1 : Fin 3) := Fin.ext (by omega)
    have h2 : σ 2 = (2 : Fin 3) := Fin.ext (by omega)
    left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · change (1 : ℕ) ≠ (σ 1).val at h01v
    change (1 : ℕ) ≠ (σ 2).val at h02v
    have h1 : σ 1 = (0 : Fin 3) := Fin.ext (by omega)
    have h2 : σ 2 = (2 : Fin 3) := Fin.ext (by omega)
    right
    left
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa [swap01, Equiv.swap_apply_def] using h0
    · simpa [swap01, Equiv.swap_apply_def] using h1
    · simpa [swap01, Equiv.swap_apply_def] using h2
  · change (2 : ℕ) ≠ (σ 1).val at h01v
    change (2 : ℕ) ≠ (σ 2).val at h02v
    have h1 : σ 1 = (0 : Fin 3) := Fin.ext (by omega)
    have h2 : σ 2 = (1 : Fin 3) := Fin.ext (by omega)
    right
    right
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa [cycle, Equiv.swap_apply_def] using h0
    · simpa [cycle, Equiv.swap_apply_def] using h1
    · simpa [cycle, Equiv.swap_apply_def] using h2

private lemma shuffle12_cases (s : Shuffle 1 2) : s = sh0 ∨ s = sh1 ∨ s = sh2 := by
  have hr := s.isShuffle.2 (show (0 : Fin 2) < 1 from by decide)
  change s.perm 1 < s.perm 2 at hr
  rcases perm12_cases s.perm hr with h | h | h
  · exact Or.inl (Shuffle.ext h)
  · exact Or.inr (Or.inl (Shuffle.ext h))
  · exact Or.inr (Or.inr (Shuffle.ext h))

private lemma univ12 : (Finset.univ : Finset (Shuffle 1 2)) = {sh0, sh1, sh2} := by
  classical
  ext s
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact shuffle12_cases s

private lemma sh0_ne_sh1 : sh0 ≠ sh1 := by
  intro h
  have hp := congrArg (fun s : Shuffle 1 2 => s.perm 0) h
  exact (by decide : (0 : Fin 3) ≠ 1) hp

private lemma sh0_ne_sh2 : sh0 ≠ sh2 := by
  intro h
  have hp := congrArg (fun s : Shuffle 1 2 => s.perm 0) h
  exact (by decide : (0 : Fin 3) ≠ 2) hp

private lemma sh1_ne_sh2 : sh1 ≠ sh2 := by
  intro h
  have hp := congrArg (fun s : Shuffle 1 2 => s.perm 0) h
  exact (by decide : (1 : Fin 3) ≠ 2) hp

private lemma sign0 : shuffleSignZ sh0 = 1 := by
  simp [shuffleSignZ, shuffleSign, sh0]

private lemma sign1 : shuffleSignZ sh1 = -1 := by
  change (Equiv.Perm.sign swap01 : ℤ) = -1
  rw [swap01, Equiv.Perm.sign_swap (by decide)]
  rfl

private lemma sign2 : shuffleSignZ sh2 = 1 := by
  change (Equiv.Perm.sign cycle : ℤ) = 1
  rw [cycle, map_mul, Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)]
  rfl

private lemma inverse0 :
    (fun i => Fin.append left12 right12 (sh0.perm.symm i)) = word012 := by
  funext i
  fin_cases i <;> rfl

private lemma inverse1 :
    (fun i => Fin.append left12 right12 (sh1.perm.symm i)) = word102 := by
  funext i
  fin_cases i <;> rfl

private lemma inverse2 :
    (fun i => Fin.append left12 right12 (sh2.perm.symm i)) = word120 := by
  funext i
  fin_cases i <;> rfl

private lemma direct2 :
    (fun i => Fin.append left12 right12 (sh2.perm i)) = word201 := by
  funext i
  fin_cases i <;> rfl

private lemma signed12 :
    TensorPower.signedShuffleProduct (k := ℤ) (V := V) 1 2
      (PiTensorProduct.tprod ℤ left12 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ right12) =
    PiTensorProduct.tprod ℤ word012 - PiTensorProduct.tprod ℤ word102 +
      PiTensorProduct.tprod ℤ word120 := by
  classical
  rw [TensorPower.signedShuffleProduct_tprod, univ12,
    Finset.sum_insert (by simp [sh0_ne_sh1, sh0_ne_sh2]),
    Finset.sum_insert (by simp [sh1_ne_sh2]), Finset.sum_singleton]
  rw [sign0, sign1, sign2, inverse0, inverse1, inverse2]
  simp only [one_smul, neg_one_smul, sub_eq_add_neg, add_assoc]

private lemma shuffle11_any (σ : Equiv.Perm (Fin 2)) : IsShuffle (p := 1) (q := 1) σ := by
  constructor <;> intro i j hij <;> fin_cases i <;> fin_cases j <;> simp at hij

private def t0 : Shuffle 1 1 := ⟨1, shuffle11_any 1⟩
private def t1 : Shuffle 1 1 := ⟨swap2, shuffle11_any swap2⟩

private lemma perm2_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = swap2 := by
  generalize h : Equiv.Perm.decomposeFin σ = p
  obtain ⟨i, e⟩ := p
  have hσ : σ = Equiv.swap (0 : Fin 2) i := by
    calc
      σ = Equiv.Perm.decomposeFin.symm (i, e) := by
        rw [← h]
        exact (Equiv.Perm.decomposeFin.symm_apply_apply σ).symm
      _ = Equiv.swap (0 : Fin 2) i := by
        have he : e = (1 : Equiv.Perm (Fin 1)) := Subsingleton.elim _ _
        rw [he, Equiv.Perm.decomposeFin_symm_of_one]
  fin_cases i
  · left
    apply Equiv.ext
    intro j
    simpa using congrArg (fun e : Equiv.Perm (Fin 2) => e j) hσ
  · right
    exact hσ

private lemma univ11 : (Finset.univ : Finset (Shuffle 1 1)) = {t0, t1} := by
  classical
  ext s
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases perm2_cases s.perm with h | h
  · exact Or.inl (Shuffle.ext h)
  · exact Or.inr (Shuffle.ext h)

private lemma t0_ne_t1 : t0 ≠ t1 := by
  intro h
  have hp := congrArg (fun s : Shuffle 1 1 => s.perm 0) h
  exact (by decide : (0 : Fin 2) ≠ 1) hp

private lemma sign_t0 : shuffleSignZ t0 = 1 := by simp [shuffleSignZ, shuffleSign, t0]

private lemma sign_t1 : shuffleSignZ t1 = -1 := by
  change (Equiv.Perm.sign swap2 : ℤ) = -1
  rw [swap2, Equiv.Perm.sign_swap (by decide)]
  rfl

private lemma append11 : Fin.append left11 right11 = word01 := by
  funext i
  fin_cases i <;> rfl

private lemma swapped11 :
    (fun i => Fin.append left11 right11 (t1.perm.symm i)) = word10 := by
  funext i
  fin_cases i <;> rfl

private lemma signed11 :
    TensorPower.signedShuffleProduct (k := ℤ) (V := V) 1 1
      (PiTensorProduct.tprod ℤ left11 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ right11) =
      PiTensorProduct.tprod ℤ word01 - PiTensorProduct.tprod ℤ word10 := by
  classical
  rw [TensorPower.signedShuffleProduct_tprod, univ11,
    Finset.sum_insert (by simp [t0_ne_t1]), Finset.sum_singleton]
  change shuffleSignZ t0 • PiTensorProduct.tprod ℤ (Fin.append left11 right11) +
    shuffleSignZ t1 • PiTensorProduct.tprod ℤ
      (fun i => Fin.append left11 right11 (t1.perm.symm i)) = _
  rw [sign_t0, sign_t1, swapped11, append11]
  simp only [one_smul, neg_one_smul, sub_eq_add_neg]

private def proper11 : TensorPower.ProperShuffleDegreeCut 2 :=
  ⟨⟨(1, 1), rfl⟩, by decide⟩

private lemma proper2_eq (z : TensorPower.ProperShuffleDegreeCut 2) : z = proper11 := by
  apply Subtype.ext
  apply Subtype.ext
  change (z.val.val : ℕ × ℕ) = (1, 1)
  apply Prod.ext <;> have hsum := z.val.property <;> have hpos := z.property <;> omega

private lemma proper_value :
    TensorPower.properShuffleConvolutionTwo (k := ℤ) (V := V) 2
      (PiTensorProduct.tprod ℤ word01) =
      PiTensorProduct.tprod ℤ word01 - PiTensorProduct.tprod ℤ word10 := by
  classical
  unfold TensorPower.properShuffleConvolutionTwo
  rw [Finset.sum_eq_single proper11]
  · have hcast : TensorPower.cast ℤ V (rfl : (1 + 1 : ℕ) = 2) =
        LinearEquiv.refl ℤ (TensorPower ℤ 2 V) :=
      TensorPower.cast_refl ℤ V (rfl : (2 : ℕ) = 2)
    have hcut := congrArg
      (fun f : TensorPower ℤ 2 V →ₗ[ℤ] TensorPower ℤ 2 V => f (PiTensorProduct.tprod ℤ word01))
      (TensorPower.shuffleCutEnd_eq_cast (k := ℤ) (V := V) proper11.val)
    have hconj := congrArg
      (fun e : TensorPower ℤ 2 V ≃ₗ[ℤ] TensorPower ℤ 2 V =>
        e (TensorPower.signedShuffleEnd (k := ℤ) (V := V) 1 1
          (e.symm (PiTensorProduct.tprod ℤ word01)))) hcast
    have hp := signed11
    change TensorPower.signedShuffleEnd (k := ℤ) (V := V) 1 1
      (TensorPower.mulEquiv (R := ℤ) (M := V) (n := 1) (m := 1)
        (PiTensorProduct.tprod ℤ left11 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ right11)) = _ at hp
    have hm : TensorPower.mulEquiv (R := ℤ) (M := V) (n := 1) (m := 1)
        (PiTensorProduct.tprod ℤ left11 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ right11) =
        PiTensorProduct.tprod ℤ word01 :=
      (TensorPower.tprod_mul_tprod ℤ left11 right11).trans
        (congrArg (PiTensorProduct.tprod ℤ) append11)
    have hw := (congrArg (TensorPower.signedShuffleEnd (k := ℤ) (V := V) 1 1) hm).symm.trans hp
    exact hcut.trans (hconj.trans hw)
  · intro z hz hne
    exact False.elim (hne (proper2_eq z))
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

private lemma convolution2 :
    TensorPower.shuffleConvolutionTwo (k := ℤ) (V := V) 2
      (PiTensorProduct.tprod ℤ word01) =
      (3 : ℤ) • PiTensorProduct.tprod ℤ word01 - PiTensorProduct.tprod ℤ word10 := by
  rw [TensorPower.shuffleConvolutionTwo_eq_two_add_proper 2 (by decide)]
  change (2 : ℤ) • PiTensorProduct.tprod ℤ word01 +
    TensorPower.properShuffleConvolutionTwo (k := ℤ) (V := V) 2
      (PiTensorProduct.tprod ℤ word01) = _
  rw [proper_value, sub_eq_add_neg, ← add_assoc]
  have hthree : (2 : ℤ) • PiTensorProduct.tprod ℤ word01 +
      PiTensorProduct.tprod ℤ word01 = (3 : ℤ) • PiTensorProduct.tprod ℤ word01 := by
    have hsum : ((2 : ℤ) + 1) • PiTensorProduct.tprod ℤ word01 =
        (3 : ℤ) • PiTensorProduct.tprod ℤ word01 :=
      congrArg (fun r : ℤ => r • PiTensorProduct.tprod ℤ word01)
        (by decide : (2 : ℤ) + 1 = 3)
    exact (congrArg (fun y : TensorPower ℤ 2 V =>
      (2 : ℤ) • PiTensorProduct.tprod ℤ word01 + y)
        (one_smul ℤ (PiTensorProduct.tprod ℤ word01)).symm).trans
      ((add_smul (2 : ℤ) 1 (PiTensorProduct.tprod ℤ word01)).symm.trans hsum)
  rw [hthree, sub_eq_add_neg]

private def read120 : TensorPower ℤ 3 V →ₗ[ℤ] ℤ :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℤ (Fin 3) ℤ).compLinearMap
      (fun i => LinearMap.proj ((![1, 2, 0] : Fin 3 → Fin 3) i)))

private def read01 : TensorPower ℤ 2 V →ₗ[ℤ] ℤ :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ).compLinearMap
      (fun i => LinearMap.proj ((![0, 1] : Fin 2 → Fin 3) i)))

private def read10 : TensorPower ℤ 2 V →ₗ[ℤ] ℤ :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ).compLinearMap
      (fun i => LinearMap.proj ((![1, 0] : Fin 2 → Fin 3) i)))

example :
    TensorPower.signedShuffleProduct (k := ℤ) (V := V) 1 2
      (PiTensorProduct.tprod ℤ left12 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ right12) =
    PiTensorProduct.tprod ℤ word012 - PiTensorProduct.tprod ℤ word102 +
      PiTensorProduct.tprod ℤ word120 := signed12

example :
    read120 (PiTensorProduct.tprod ℤ
      (fun i => Fin.append left12 right12 (sh2.perm.symm i))) = 1 ∧
    read120 (PiTensorProduct.tprod ℤ
      (fun i => Fin.append left12 right12 (sh2.perm i))) = 0 := by
  rw [inverse2, direct2]
  norm_num [read120, word120, word201, e, Fin.prod_univ_three]

example :
    read120 (TensorPower.signedShuffleProduct (k := ℤ) (V := V) 1 2
      (PiTensorProduct.tprod ℤ left12 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ right12)) = 1 := by
  rw [signed12, map_add, map_sub]
  norm_num [read120, word012, word102, word120, e, Fin.prod_univ_three]

example :
    TensorPower.shuffleConvolutionTwo (k := ℤ) (V := V) 2
      (PiTensorProduct.tprod ℤ word01) =
      (3 : ℤ) • PiTensorProduct.tprod ℤ word01 - PiTensorProduct.tprod ℤ word10 :=
  convolution2

example :
    read01 (TensorPower.shuffleConvolutionTwo (k := ℤ) (V := V) 2
      (PiTensorProduct.tprod ℤ word01)) = 3 ∧
    read10 (TensorPower.shuffleConvolutionTwo (k := ℤ) (V := V) 2
      (PiTensorProduct.tprod ℤ word01)) = -1 := by
  rw [convolution2, map_sub, map_sub, map_smul, map_smul]
  norm_num [read01, read10, word01, word10, e, Fin.prod_univ_two]

end PositiveShuffleCutTests
