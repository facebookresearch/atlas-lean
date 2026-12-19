/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.FrobeniusSchurSquareAverage
import MathlibExt.RepresentationTheory.CharacterInnerProduct
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Character-square averages and a nonsymmetric trace test -/

open LinearMap Matrix

namespace Representation

-- Folding all square terms is important even for the trivial representation.
example (G : Type*) [Group G] [Fintype G] :
    (trivial ℂ G ℂ).frobeniusSchurIndicator = 1 := by
  have h (g : G) : (trivial ℂ G ℂ).character (g ^ 2) = 1 := by
    change LinearMap.trace ℂ ℂ (LinearMap.id : ℂ →ₗ[ℂ] ℂ) = 1
    rw [LinearMap.trace_id]
    simp
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he := (trivial ℂ G ℂ).frobeniusSchurIndicator_eq_average_squares
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hc]
    at he
  exact_mod_cast he

private abbrev C₄ := rootsOfUnity 4 ℂ
private noncomputable local instance : Fintype C₄ := Fintype.ofFinite C₄

private noncomputable def fourthRootCharacter : Representation ℂ C₄ ℂ where
  toFun z := LinearMap.mul ℂ ℂ (z.val : ℂ)
  map_one' := LinearMap.ext fun x => one_mul x
  map_mul' z w := LinearMap.ext fun x => mul_assoc (z.val : ℂ) (w.val : ℂ) x

private local instance : IsIrreducible fourthRootCharacter :=
  CharacterTheory.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)

private theorem scalar_trace (g : C₄) : fourthRootCharacter.character g = g.val := by
  have h : fourthRootCharacter g = (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (g.val : ℂ) := by
    exact LinearMap.ext fun x => mul_comm (g.val : ℂ) x
  rw [Representation.character, h, LinearMap.trace_smulRight]
  rfl

-- Multiplying every argument by i negates its square, so the non-real scalar character has
-- square-average zero. An ordinary average or a norm square is not used in the calculation.
example : fourthRootCharacter.frobeniusSchurIndicator = 0 := by
  have hI : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_two Complex.I, Complex.I_mul_I]
    norm_num
  let i : C₄ := rootsOfUnity.mkOfPowEq Complex.I hI
  have hval : (i.val : ℂ) = Complex.I := rfl
  let F (g : C₄) : ℂ := fourthRootCharacter.character (g ^ 2)
  have hneg (g : C₄) : F (i * g) = -F g := by
    simp only [F, scalar_trace, mul_pow, Subgroup.coe_pow, Subgroup.coe_mul,
      Units.val_mul, Units.val_pow_eq_pow_val, hval, pow_two Complex.I, Complex.I_mul_I,
      neg_one_mul]
  have hsum : (∑ g, F g) = 0 := by
    have h := Equiv.sum_comp (Equiv.mulLeft i) F
    change (∑ g, F (i * g)) = ∑ g, F g at h
    simp only [hneg, Finset.sum_neg_distrib] at h
    linear_combination (-(1 / 2 : ℂ)) * h
  have he := fourthRootCharacter.frobeniusSchurIndicator_eq_average_squares
  change (fourthRootCharacter.frobeniusSchurIndicator : ℂ) = _ * ∑ g, F g at he
  rw [hsum, mul_zero] at he
  exact_mod_cast he

private noncomputable def signCharacter : Representation ℂ C₄ ℂ :=
  fourthRootCharacter.comp (powMonoidHom 2)

private local instance : IsIrreducible signCharacter :=
  CharacterTheory.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)

private theorem sign_trace (g : C₄) : signCharacter.character g = (g.val : ℂ) ^ 2 := by
  change fourthRootCharacter.character (g ^ 2) = _
  rw [scalar_trace, Subgroup.coe_pow, Units.val_pow_eq_pow_val]

-- The sign character pulled back to C₄ has ordinary mean zero but square mean one.
-- This distinguishes the actual group formula from averaging χ(g) instead of χ(g²).
example : (Fintype.card C₄ : ℂ)⁻¹ * (∑ g : C₄, signCharacter.character g) = 0 ∧
    (Fintype.card C₄ : ℂ)⁻¹ * (∑ g : C₄, signCharacter.character (g ^ 2)) = 1 ∧
    signCharacter.frobeniusSchurIndicator = 1 := by
  have hI : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_two Complex.I, Complex.I_mul_I]
    norm_num
  let i : C₄ := rootsOfUnity.mkOfPowEq Complex.I hI
  have hval : (i.val : ℂ) = Complex.I := rfl
  have hneg (g : C₄) : signCharacter.character (i * g) = -signCharacter.character g := by
    simp only [sign_trace, Subgroup.coe_mul, Units.val_mul, mul_pow, hval,
      pow_two Complex.I, Complex.I_mul_I, neg_one_mul]
  have hordinary : (∑ g : C₄, signCharacter.character g) = 0 := by
    have h := Equiv.sum_comp (Equiv.mulLeft i) signCharacter.character
    change (∑ g, signCharacter.character (i * g)) = ∑ g, signCharacter.character g at h
    simp only [hneg, Finset.sum_neg_distrib] at h
    linear_combination (-(1 / 2 : ℂ)) * h
  have hsquare (g : C₄) : signCharacter.character (g ^ 2) = 1 := by
    rw [sign_trace, Subgroup.coe_pow, Units.val_pow_eq_pow_val, ← pow_mul]
    exact (mem_rootsOfUnity' 4 g.val).mp g.property
  have hc : (Fintype.card C₄ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hm : (Fintype.card C₄ : ℂ)⁻¹ * (∑ g : C₄, signCharacter.character (g ^ 2)) = 1 := by
    simp only [hsquare, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hc]
  have he := signCharacter.frobeniusSchurIndicator_eq_average_squares.trans hm
  exact ⟨by rw [hordinary, mul_zero], hm, by exact_mod_cast he⟩

private abbrev Plane := Fin 2 → ℂ

private noncomputable def A : Plane →ₗ[ℂ] Plane :=
  Matrix.toLin' (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℂ)

private noncomputable def flippedPullback :
    LinearMap.BilinForm ℂ Plane →ₗ[ℂ] LinearMap.BilinForm ℂ Plane where
  toFun B := B.flip.comp A A
  map_add' B C := by ext x y; rfl
  map_smul' c B := by ext x y; rfl

-- For this nonsymmetric matrix, tr(A²) = 29, not tr(A)² = 25.
example : LinearMap.trace ℂ (LinearMap.BilinForm ℂ Plane) flippedPullback = 29 := by
  rw [trace_flip_bilin_eq_trace_sq A flippedPullback (fun _ _ _ => rfl), A,
    Module.End.mul_eq_comp, ← Matrix.toLin'_mul]
  change LinearMap.trace ℂ Plane (Matrix.toLin (Pi.basisFun ℂ _) (Pi.basisFun ℂ _) _) = _
  rw [Matrix.trace_toLin_eq, Matrix.trace_fin_two]
  norm_num [Matrix.mul_apply, Fin.sum_univ_two]

end Representation
