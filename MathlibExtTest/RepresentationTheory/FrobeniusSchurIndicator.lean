/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import MathlibExt.RepresentationTheory.CharacterInnerProduct
import MathlibExt.RepresentationTheory.FrobeniusSchurIndicator

/-! # Tests for the Frobenius–Schur indicator -/

namespace Representation

section Characterizations

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [IsIrreducible ρ]

example : ρ.frobeniusSchurIndicator = 0 ↔ ¬ Nonempty (Equiv ρ ρ.dual) := by
  simpa only [IsComplexType] using frobeniusSchurIndicator_eq_zero_iff ρ

example : ρ.frobeniusSchurIndicator = 1 ↔
    ∃ e : Equiv ρ ρ.dual, ∀ x y : V, e x y = e y x := by
  simpa only [IsRealType] using frobeniusSchurIndicator_eq_one_iff ρ

example : ρ.frobeniusSchurIndicator = -1 ↔
    ∃ e : Equiv ρ ρ.dual, ∀ x y : V, e x y = -(e y x) := by
  simpa only [IsQuaternionicType] using frobeniusSchurIndicator_eq_neg_one_iff ρ

end Characterizations

private def multiplicationForm : LinearMap.BilinForm ℂ ℂ := (LinearMap.mul ℂ ℂ).flip

-- Multiplication on `ℂ` is a symmetric invariant pairing; evaluation at `1`
-- identifies its adjoint with an isomorphism onto the dual.
private theorem trivial_isRealType (G : Type*) [Group G] : (trivial ℂ G ℂ).IsRealType := by
  let ρ := trivial ℂ G ℂ
  have hi : IsIntertwiningMap ρ ρ.dual multiplicationForm :=
    (ρ.isIntertwiningMap_dual_iff_invariant multiplicationForm).mpr fun g x y => by
      simp only [ρ, trivial_apply]
  let f := multiplicationForm.intertwiningMap_of_isIntertwiningMap ρ ρ.dual hi.isIntertwining
  have hf (z w : ℂ) : f z w = w * z := by
    simpa only [f, LinearMap.toIntertwiningMap] using
      (show multiplicationForm z w = w * z from rfl)
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      simpa only [hf, one_mul] using congrArg (fun l : Module.Dual ℂ ℂ => l 1) hxy
    · intro l
      refine ⟨l 1, LinearMap.ext fun w => ?_⟩
      rw [hf]
      calc
        w * l 1 = w • l 1 := rfl
        _ = l (w • (1 : ℂ)) := (map_smul l w 1).symm
        _ = l w := by simp [smul_eq_mul]
  refine ⟨f.ofBijective hbij, fun x y => ?_⟩
  simpa only [IntertwiningMap.coe_ofBijective, hf] using mul_comm y x

example (G : Type*) [Group G] :
    (trivial ℂ G ℂ).frobeniusSchurIndicator = 1 :=
  (frobeniusSchurIndicator_eq_one_iff _).mpr (trivial_isRealType G)

example (G : Type*) [Group G] :
    (trivial ℂ G ℂ).frobeniusSchurIndicator ≠ -1 := by
  rw [(frobeniusSchurIndicator_eq_one_iff _).mpr (trivial_isRealType G)]
  decide

section ComplexType

private noncomputable def imaginaryUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

private noncomputable def scalarCharacter :
    Representation ℂ (Subgroup.zpowers imaginaryUnit) ℂ where
  toFun g := LinearMap.mul ℂ ℂ (g.1 : ℂ)
  map_one' := by
    apply LinearMap.ext
    intro z
    change 1 * z = z
    exact one_mul z
  map_mul' g h := by
    apply LinearMap.ext
    intro z
    change ((g.1 : ℂ) * (h.1 : ℂ)) * z = (g.1 : ℂ) * ((h.1 : ℂ) * z)
    exact mul_assoc _ _ _

private theorem scalarCharacter_isComplexType : scalarCharacter.IsComplexType := by
  rintro ⟨e⟩
  let B : LinearMap.BilinForm ℂ ℂ := e.toIntertwiningMap.toLinearMap
  have hinv := (scalarCharacter.isIntertwiningMap_dual_iff_invariant B).mp ⟨e.isIntertwining⟩
  let g : Subgroup.zpowers imaginaryUnit := ⟨imaginaryUnit, Subgroup.mem_zpowers _⟩
  have hact : scalarCharacter g 1 = Complex.I := by
    change Complex.I * 1 = Complex.I
    exact mul_one _
  have h := hinv g 1 1
  rw [hact] at h
  have hmul (x y : ℂ) : B x y = (x * y) * B 1 1 := by
    have hx : B x = x • B 1 := by
      simpa only [smul_eq_mul, mul_one] using B.map_smul x (1 : ℂ)
    have hy : B 1 y = y • B 1 1 := by
      simpa only [smul_eq_mul, mul_one] using (B 1).map_smul y (1 : ℂ)
    rw [hx, LinearMap.smul_apply, hy, smul_eq_mul, smul_eq_mul, mul_assoc]
  have hneg : -(B 1 1) = B 1 1 := by
    simpa only [hmul Complex.I Complex.I, Complex.I_mul_I, neg_one_mul] using h
  have hz : B 1 1 = 0 := by
    have htwo : (2 : ℂ) * B 1 1 = 0 := by
      rw [two_mul]
      exact (congrArg (fun z => z + B 1 1) hneg.symm).trans (neg_add_cancel _)
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
  have hzero : e 1 = e 0 := by
    apply LinearMap.ext
    intro y
    change B 1 y = B 0 y
    simp only [hmul 1 y, hz, mul_zero, map_zero, LinearMap.zero_apply]
  exact one_ne_zero (e.toLinearEquiv.injective hzero)

local instance : IsIrreducible scalarCharacter :=
  CharacterTheory.isIrreducible_of_finrank_eq_one scalarCharacter (Module.finrank_self ℂ)

example : scalarCharacter.frobeniusSchurIndicator = 0 :=
  (frobeniusSchurIndicator_eq_zero_iff _).mpr scalarCharacter_isComplexType

end ComplexType

section QuaternionicType

open Matrix

private abbrev Plane := Fin 2 → ℂ
private abbrev SL₂ := Matrix.SpecialLinearGroup (Fin 2) ℂ
private def standard : Representation ℂ SL₂ Plane := ofDistribMulAction ℂ SL₂ Plane

private theorem standard_apply (g : SL₂) (x : Plane) (i : Fin 2) :
    standard g x i = g.1 i 0 * x 0 + g.1 i 1 * x 1 := by
  change (g.1 *ᵥ x) i = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem exists_standard_apply (x : Plane) (hx : x ≠ 0) :
    ∃ g : SL₂, standard g (![1, 0] : Plane) = x := by
  have hc : IsCoprime (x 0) (x 1) := by
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := by
        intro h1
        apply hx
        funext i
        fin_cases i <;> assumption
      exact ⟨0, (x 1)⁻¹, by simp [h1]⟩
    · exact ⟨(x 0)⁻¹, 0, by simp [h0]⟩
  obtain ⟨g, h0, h1⟩ := hc.exists_SL2_col 0
  refine ⟨g, ?_⟩
  funext i
  fin_cases i <;> simp [standard_apply, h0, h1]

private theorem standard_isIrreducible : IsIrreducible standard := by
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro hh
    have h : (⊥ : Submodule ℂ Plane) = ⊤ := congrArg Subrepresentation.toSubmodule hh
    exact bot_ne_top h
  · intro W
    by_cases hW : W = ⊥
    · exact Or.inl hW
    right
    apply le_antisymm le_top
    have h : W.toSubmodule ≠ ⊥ := by
      intro eq
      exact hW (Subrepresentation.toSubmodule_injective eq)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨g, hg⟩ := exists_standard_apply x hx0
    have he : (![1, 0] : Plane) ∈ W := by
      have hw := W.apply_mem_toSubmodule g⁻¹ hx
      rw [← hg, standard.inv_self_apply] at hw
      exact hw
    intro y _
    by_cases hy : y = 0
    · exact hy ▸ W.toSubmodule.zero_mem
    obtain ⟨t, ht⟩ := exists_standard_apply y hy
    exact ht ▸ W.apply_mem_toSubmodule t he

private def alternatingForm : LinearMap.BilinForm ℂ Plane :=
  LinearMap.mk₂ ℂ (fun x y => x 0 * y 1 - x 1 * y 0)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)

private theorem alternatingForm_apply (x y : Plane) :
    alternatingForm x y = x 0 * y 1 - x 1 * y 0 := rfl

private theorem alternatingForm_invariant (g : SL₂) (x y : Plane) :
    alternatingForm (standard g x) (standard g y) = alternatingForm x y := by
  have hg : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 :=
    (Matrix.det_fin_two g.1).symm.trans g.2
  simp only [alternatingForm_apply, standard_apply]
  calc
    _ = (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) * (x 0 * y 1 - x 1 * y 0) := by ring
    _ = _ := by rw [hg, one_mul]

private theorem alternatingForm_nondegenerate : alternatingForm.Nondegenerate := by
  constructor
  · intro x hx
    have h0 : x 0 = 0 := by simpa [alternatingForm_apply] using hx (![0, 1] : Plane)
    have h1 : x 1 = 0 := by simpa [alternatingForm_apply] using hx (![1, 0] : Plane)
    funext i
    fin_cases i <;> assumption
  · intro y hy
    change ∀ x, alternatingForm x y = 0 at hy
    have h0 : y 0 = 0 := by simpa [alternatingForm_apply] using hy (![0, 1] : Plane)
    have h1 : y 1 = 0 := by simpa [alternatingForm_apply] using hy (![1, 0] : Plane)
    funext i
    fin_cases i <;> assumption

private theorem standard_isQuaternionicType : standard.IsQuaternionicType := by
  have hi := (standard.isIntertwiningMap_dual_iff_invariant alternatingForm).mpr
    alternatingForm_invariant
  let f := alternatingForm.intertwiningMap_of_isIntertwiningMap standard standard.dual
    hi.isIntertwining
  have hbij : Function.Bijective f :=
    (alternatingForm.toDual alternatingForm_nondegenerate).bijective
  refine ⟨f.ofBijective hbij, fun x y => ?_⟩
  change alternatingForm x y = -(alternatingForm y x)
  simp only [alternatingForm_apply]
  ring

attribute [local instance] standard_isIrreducible

example : standard.frobeniusSchurIndicator = -1 :=
  (frobeniusSchurIndicator_eq_neg_one_iff _).mpr standard_isQuaternionicType

end QuaternionicType

end Representation
