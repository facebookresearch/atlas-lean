/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RamificationInertia.UnramifiedMonogenicDerivative
import MathlibExt.RingTheory.Discriminant.IntegralClosure
import MathlibExt.RingTheory.LocalRing.Etale
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Integral

/-!
# Composita of finite unramified extensions

Let `A` be a complete discrete valuation ring with fraction field `K` and `Ω / K` a field
extension in which the integral closure `𝒪_E` of `A` in every finite intermediate field `E` is a
discrete valuation ring and a finite `A`-module. If `E₁` and `E₂` are finite unramified relative to
`A` (`IntermediateField.IsFiniteUnramified`), then so is their compositum `E₁ ⊔ E₂`
(`IntermediateField.IsFiniteUnramified.sup`).

By `IntermediateField.IsFiniteUnramified.exists_adjoin_eq_top_isUnit_aeval_derivative`,
`𝒪_{E₂} = A[β]` with `g'(β)` a unit of `𝒪_{E₂}`, for `g` the minimal polynomial of `β` over `A`;
so `E₂ = K(β)` and `E₁ ⊔ E₂ = E₁(β)`. Over the integrally closed domain `𝒪_{E₁}`, the element `β`
is a root of `g` with `g'(β)⁻¹` integral, so
`IsIntegrallyClosed.integralClosure_eq_adjoin_of_aeval_derivative` makes the integral closure of
`𝒪_{E₁}` in `E₁(β)` equal to `𝒪_{E₁}[β]`, which is formally unramified over `𝒪_{E₁}`
(`Algebra.FormallyUnramified.of_isUnit_aeval_derivative_of_adjoin_eq_top`), hence over `A`
(Mathlib's `Algebra.FormallyUnramified.comp`). It maps onto the integral closure of `A` in
`E₁ ⊔ E₂` (`Algebra.FormallyUnramified.of_surjective`).

## Main results

* `IntermediateField.IsFiniteUnramified.sup`.

## References

* J. S. Milne, *Algebraic Number Theory* (v3.08): proof of Proposition 7.50, p. 128
  ("Then `K' · K''` is an unramified extension of `K`"), footnote 10, p. 127; Remark 2.33(b),
  p. 36.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.3.2,
  p. 24.
-/

@[expose] public section

open IsLocalRing Polynomial IntermediateField

namespace IntermediateField

/-- Let `R` be an integrally closed domain with fraction field `F`, an algebra over `A` that is
integral and formally unramified, and let `L / F` be finite. If `β : L` integral over `A`
generates `L` over `F` and is a root of `g : A[X]` with `g'(β) ≠ 0` and `g'(β)⁻¹` integral over
`A`, then the integral closure of `A` in `L` is formally unramified over `A`. -/
private theorem formallyUnramified_integralClosure_of_adjoin {A R F L : Type*} [CommRing A]
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra F L] [Algebra R L] [IsScalarTower R F L] [FiniteDimensional F L]
    [Algebra A R] [Algebra A L] [IsScalarTower A R L] [Algebra.IsIntegral A R]
    [Algebra.FormallyUnramified A R] {β : L} {g : A[X]} (hβ : IsIntegral A β)
    (hgen : IntermediateField.adjoin F {β} = ⊤) (hg : aeval β g = 0)
    (hg0 : aeval β (derivative g) ≠ 0) (hginv : IsIntegral A (aeval β (derivative g))⁻¹) :
    Algebra.FormallyUnramified A (integralClosure A L) := by
  set P := g.map (algebraMap A R)
  have hPβ : aeval β P = 0 := by rw [aeval_map_algebraMap, hg]
  have hP'β : aeval β (derivative P) = aeval β (derivative g) := by
    rw [derivative_map, aeval_map_algebraMap]
  have hβR : IsIntegral R β := hβ.tower_top
  have hinvR : IsIntegral R (aeval β (derivative P))⁻¹ := hP'β ▸ hginv.tower_top
  have hP0 : aeval β (derivative P) ≠ 0 := hP'β ▸ hg0
  -- The integral closure `S` of `R` in `L` is `R[β]`, formally unramified over `R`.
  have hcl := IsIntegrallyClosed.integralClosure_eq_adjoin_of_aeval_derivative hβR hgen hPβ hP0
    hinvR
  set S := integralClosure R L
  let x : S := ⟨β, hβR⟩
  have hcoe (p : R[X]) : ((aeval x p : S) : L) = aeval β p := (aeval_algHom_apply S.val x p).symm
  have hadj : Algebra.adjoin R {x} = ⊤ := by
    apply Subalgebra.map_injective (f := S.val) Subtype.val_injective
    rw [AlgHom.map_adjoin, Set.image_singleton, Algebra.map_top, Subalgebra.range_val]
    exact hcl.symm
  have hx0 : aeval x P = 0 := Subtype.ext (by rw [hcoe, hPβ]; rfl)
  have hu : IsUnit (aeval x (derivative P)) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinvR⟩, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, hcoe]
    exact mul_inv_cancel₀ hP0
  have : Algebra.FormallyUnramified R S :=
    Algebra.FormallyUnramified.of_isUnit_aeval_derivative_of_adjoin_eq_top x P hx0 hu hadj
  have : Algebra.FormallyUnramified A S := Algebra.FormallyUnramified.comp A R S
  -- `S` maps onto the integral closure of `A` in `L`.
  refine Algebra.FormallyUnramified.of_surjective
    ((S.val.restrictScalars A).codRestrict (integralClosure A L) fun y => ?_) ?_
  · exact isIntegral_trans (R := A) (y : L) y.2
  · intro y
    exact ⟨⟨y, y.2.tower_top⟩, rfl⟩

variable {A K Ω : Type*} [CommRing A] [Field K] [Field Ω] [Algebra A K] [Algebra K Ω]
  [Algebra A Ω] [IsScalarTower A K Ω]

omit [IsScalarTower A K Ω] in
private theorem coe_algebraMap_base [IsScalarTower A K Ω] (E : IntermediateField K Ω) (a : A) :
    ((algebraMap A E a : E) : Ω) = algebraMap A Ω a := by
  rw [IsScalarTower.algebraMap_apply A K E, IsScalarTower.algebraMap_apply A K Ω]
  rfl

/-- **Composita of finite unramified extensions.** Let `A` be a discrete valuation ring, complete
with respect to its maximal ideal, with fraction field `K`, and `Ω / K` a field extension such that
for every finite intermediate field `E` the integral closure of `A` in `E` is a discrete valuation
ring and a finite `A`-module. If `E₁` and `E₂` are finite unramified relative to `A`, then so is
`E₁ ⊔ E₂`. -/
theorem IsFiniteUnramified.sup [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [IsFractionRing A K]
    (hD : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      IsDiscreteValuationRing (integralClosure A E))
    (hF : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      Module.Finite A (integralClosure A E))
    {E₁ E₂ : IntermediateField K Ω} (h₁ : IsFiniteUnramified A E₁)
    (h₂ : IsFiniteUnramified A E₂) : IsFiniteUnramified A (E₁ ⊔ E₂) := by
  classical
  have : FiniteDimensional K E₁ := h₁.1
  have : FiniteDimensional K E₂ := h₂.1
  have := hD E₂
  have := hF E₂
  -- `𝒪_{E₂} = A[β]` with `g'(β)` a unit; write `b` for `β` in `Ω`.
  obtain ⟨β, hβ, hu⟩ := h₂.exists_adjoin_eq_top_isUnit_aeval_derivative
  set g := minpoly A β
  set b : Ω := ((β : E₂) : Ω) with hb
  let ι₂ : integralClosure A E₂ →ₐ[A] Ω :=
    (E₂.val.restrictScalars A).comp (integralClosure A E₂).val
  have hι₂ (p : A[X]) : aeval b p = ι₂ (aeval β p) := aeval_algHom_apply ι₂ β p
  have hbint : IsIntegral A b := β.2.map (E₂.val.restrictScalars A)
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hbw : aeval b (derivative g) * ι₂ w = 1 := by rw [hι₂, ← map_mul, hw, map_one]
  have hb0 : aeval b (derivative g) ≠ 0 := left_ne_zero_of_mul_eq_one hbw
  have hbinv : IsIntegral A (aeval b (derivative g))⁻¹ := by
    rw [← eq_inv_of_mul_eq_one_right hbw]
    exact w.2.map (E₂.val.restrictScalars A)
  -- `E₂ = K(b)`: every element of `E₂` is a quotient of elements of `A[β]`.
  have hE₂ : E₂ = K⟮b⟯ := by
    refine le_antisymm (fun z hz => ?_) (adjoin_simple_le_iff.mpr (β : E₂).2)
    have : IsFractionRing (integralClosure A E₂) E₂ :=
      integralClosure.isFractionRing_of_finite_extension K E₂
    have hmem (y : integralClosure A E₂) : ((y : E₂) : Ω) ∈ K⟮b⟯ := by
      have hy : y ∈ Algebra.adjoin A {β} := by rw [hβ]; trivial
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨p, rfl⟩ := hy
      change ι₂ (aeval β p) ∈ K⟮b⟯
      rw [← hι₂, ← aeval_map_algebraMap K b p]
      exact IntermediateField.algebra_adjoin_le_adjoin K {b}
        (Polynomial.aeval_mem_adjoin_singleton K b)
    obtain ⟨y, t, -, hyt⟩ :=
      IsFractionRing.div_surjective (A := integralClosure A E₂) (⟨z, hz⟩ : E₂)
    have hz' : z = ((y : E₂) : Ω) / ((t : E₂) : Ω) := by
      have := congrArg (fun v : E₂ => (v : Ω)) hyt
      simp only [IntermediateField.coe_div] at this
      exact this.symm
    rw [hz']
    exact div_mem (hmem y) (hmem t)
  -- `E₁ ⊔ E₂ = E₁(b)`, as sets; `N` is `E₁(b)` as an intermediate field over `E₁`.
  set N : IntermediateField E₁ Ω := IntermediateField.adjoin E₁ {b}
  have hsup : E₁ ⊔ E₂ = restrictScalars K N := by
    rw [restrictScalars_adjoin_eq_sup, ← hE₂]
  have hNM (y : Ω) : y ∈ N ↔ y ∈ E₁ ⊔ E₂ := by rw [hsup, mem_restrictScalars]
  let _ : Algebra A N := ((algebraMap E₁ N).comp (algebraMap A E₁)).toAlgebra
  have : IsScalarTower A E₁ N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A E₁ Ω :=
    IsScalarTower.of_algebraMap_eq fun a => (coe_algebraMap_base E₁ a).symm
  have : IsScalarTower A (integralClosure A E₁) N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsIntegrallyClosed (integralClosure A E₁) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension K
  have : IsFractionRing (integralClosure A E₁) E₁ :=
    integralClosure.isFractionRing_of_finite_extension K E₁
  have : FiniteDimensional E₁ N := adjoin.finiteDimensional hbint.tower_top
  have : Algebra.FormallyUnramified A (integralClosure A E₁) := h₁.2
  -- The hypotheses of the private lemma, for `R = 𝒪_{E₁}`, `F = E₁`, `L = N` and `β' = b`.
  let β' : N := ⟨b, mem_adjoin_simple_self E₁ b⟩
  let ψ : N →ₐ[A] Ω := N.val.restrictScalars A
  have hψinj : Function.Injective ψ := Subtype.val_injective
  have hψ (p : A[X]) : ψ (aeval β' p) = aeval b p := (aeval_algHom_apply ψ β' p).symm
  have hβ' : IsIntegral A β' := (isIntegral_algHom_iff ψ hψinj).mp hbint
  have hgen : IntermediateField.adjoin E₁ {β'} = ⊤ := by
    apply lift_injective N
    rw [lift_adjoin, lift_top, Set.image_singleton]
  have hg : aeval β' g = 0 := hψinj (by rw [hψ, map_zero, hι₂, minpoly.aeval, map_zero])
  have hg0 : aeval β' (derivative g) ≠ 0 := fun h => hb0 (by rw [← hψ, h, map_zero])
  have hginv : IsIntegral A (aeval β' (derivative g))⁻¹ :=
    (isIntegral_algHom_iff ψ hψinj).mp (by rw [map_inv₀, hψ]; exact hbinv)
  have hFU : Algebra.FormallyUnramified A (integralClosure A N) :=
    formallyUnramified_integralClosure_of_adjoin (R := integralClosure A E₁) (F := E₁) hβ' hgen
      hg hg0 hginv
  -- Transport from `N` to `E₁ ⊔ E₂`, which has the same elements.
  let θ : N →ₐ[A] ↥(E₁ ⊔ E₂) :=
    { toFun := fun y => ⟨y, (hNM y).mp y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun a => Subtype.ext <| by
        change ((algebraMap A E₁ a : E₁) : Ω) = _
        rw [coe_algebraMap_base, coe_algebraMap_base] }
  have hθ : Function.Injective θ := fun y z h =>
    Subtype.ext (congrArg (fun v : ↥(E₁ ⊔ E₂) => (v : Ω)) h)
  refine ⟨IntermediateField.finiteDimensional_sup E₁ E₂,
    Algebra.FormallyUnramified.of_surjective θ.mapIntegralClosure fun y => ?_⟩
  refine ⟨⟨⟨((y : ↥(E₁ ⊔ E₂)) : Ω), (hNM _).mpr (y : ↥(E₁ ⊔ E₂)).2⟩, ?_⟩, rfl⟩
  exact (isIntegral_algHom_iff θ hθ).mp y.2

end IntermediateField
