/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RamificationInertia.MaximalUnramified
public import MathlibExt.RingTheory.DiscreteValuationRing.UnramifiedMonogenic
import MathlibExt.RingTheory.DiscreteValuationRing.TotallyRamified
import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# Finite unramified extensions are monogenic with invertible derivative

Let `A` be a complete discrete valuation ring with fraction field `K`, `Ω / K` a field extension
and `E` an intermediate field whose integral closure `𝒪_E` of `A` is a discrete valuation ring
and a finite `A`-module. If `E` is finite unramified relative to `A`
(`IntermediateField.IsFiniteUnramified`), then `𝒪_E = A[β]` for some `β` at which the derivative
of its minimal polynomial over `A` is a unit of `𝒪_E`
(`IntermediateField.IsFiniteUnramified.exists_adjoin_eq_top_isUnit_aeval_derivative`).

As `𝒪_E` is formally unramified over `A`, its residue field is separable over that of `A`
(`Algebra.FormallyUnramified.iff_map_maximalIdeal_eq`) and the ramification index is `1`
(Mathlib's `Ideal.ramificationIdx_eq_one`), so the rank of `𝒪_E` is the residue degree
(`IsDiscreteValuationRing.finrank_eq_ramificationIdx_mul_finrank_residueField`). The
characterization `IsDiscreteValuationRing.unramified_iff_exists_monogenic_separable_reduced_minpoly`
then gives a generator `β` whose minimal polynomial `g` has separable reduction `ḡ`; as the residue
of `β` is a root of `ḡ`, the residue of `g'(β)` is `ḡ'(β̄) ≠ 0`, and `g'(β)` is a unit.

## Main results

* `IntermediateField.IsFiniteUnramified.exists_adjoin_eq_top_isUnit_aeval_derivative`.

## References

* J. S. Milne, *Algebraic Number Theory* (v3.08): proof of Proposition 7.50, p. 128; footnote 10,
  p. 127; Corollary 7.42, p. 124.
-/

@[expose] public section

open IsLocalRing Polynomial

/-- **Finite unramified extensions are monogenic with invertible derivative.** Let `A` be a
complete discrete valuation ring with fraction field `K`, `Ω / K` a field extension, and `E` an
intermediate field whose integral closure `𝒪_E` of `A` is a discrete valuation ring and a finite
`A`-module. If `E` is finite unramified relative to `A`, then there is `β : 𝒪_E` with
`A[β] = 𝒪_E` such that `g'(β)` is a unit of `𝒪_E`, where `g` is the minimal polynomial of `β` over
`A`. -/
theorem IntermediateField.IsFiniteUnramified.exists_adjoin_eq_top_isUnit_aeval_derivative
    {A K Ω : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K]
    [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] {E : IntermediateField K Ω}
    [IsDiscreteValuationRing (integralClosure A E)] [Module.Finite A (integralClosure A E)]
    (hE : IsFiniteUnramified A E) :
    ∃ β : integralClosure A E, Algebra.adjoin A {β} = ⊤ ∧
      IsUnit (aeval β (derivative (minpoly A β))) := by
  set B := integralClosure A E
  have : FiniteDimensional K E := hE.1
  have : Algebra.FormallyUnramified A B := hE.2
  have hinj : Function.Injective (algebraMap A B) := by
    have h : Function.Injective (algebraMap A E) := by
      rw [IsScalarTower.algebraMap_eq A K E]
      exact (algebraMap K E).injective.comp (IsFractionRing.injective A K)
    intro a b hab
    apply h
    rw [IsScalarTower.algebraMap_apply A B E a, IsScalarTower.algebraMap_apply A B E b, hab]
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  have : Module.IsTorsionFree A B := Module.isTorsionFree_iff_faithfulSMul.mpr ‹_›
  have : IsLocalHom (algebraMap A B) := Algebra.IsIntegral.isLocalHom A B
  have : Algebra.FiniteType A B := Module.Finite.finiteType B
  have : Algebra.EssFiniteType A B := Algebra.EssFiniteType.of_finiteType A B
  have : IsFractionRing B E := integralClosure.isFractionRing_of_finite_extension K E
  obtain ⟨hsep, -⟩ := Algebra.FormallyUnramified.iff_map_maximalIdeal_eq.mp ‹_›
  -- The ramification index is `1`, as `𝒪_E` is unramified at its maximal ideal.
  have he : (maximalIdeal B).ramificationIdx A = 1 := by
    have : Algebra.FormallyUnramified B (Localization.AtPrime (maximalIdeal B)) :=
      Algebra.FormallyUnramified.of_isLocalization (maximalIdeal B).primeCompl
    have : Algebra.IsUnramifiedAt A (maximalIdeal B) :=
      Algebra.FormallyUnramified.comp A B (Localization.AtPrime (maximalIdeal B))
    exact Ideal.ramificationIdx_eq_one (maximalIdeal B) A
  -- So the rank of `𝒪_E` over `A` is the residue degree.
  have hrank : Module.finrank A B = Module.finrank (ResidueField A) (ResidueField B) := by
    have h1 := IsDiscreteValuationRing.finrank_eq_ramificationIdx_mul_finrank_residueField
      (A := A) (B := B) (K := K) (L := E)
    rw [he, one_mul] at h1
    rw [← h1, IsFractionRing.finrank_eq A K B E]
  obtain ⟨α, hα, hsepα⟩ :=
    IsDiscreteValuationRing.unramified_iff_exists_monogenic_separable_reduced_minpoly.mp
      ⟨hsep, hrank⟩
  refine ⟨α, hα, ?_⟩
  -- The residue of `g'(α)` is `ḡ'(ᾱ) ≠ 0`.
  let ι := IsScalarTower.toAlgHom A B (ResidueField B)
  have hred (p : A[X]) : aeval (ι α) (p.map (residue A)) = ι (aeval α p) := by
    rw [← ResidueField.algebraMap_eq, aeval_map_algebraMap, aeval_algHom_apply]
  have hroot : aeval (ι α) ((minpoly A α).map (residue A)) = 0 := by
    rw [hred, minpoly.aeval, map_zero]
  have hne := hsepα.aeval_derivative_ne_zero hroot
  rw [derivative_map, hred] at hne
  by_contra hu
  apply hne
  change residue B _ = 0
  rw [residue_eq_zero_iff]
  exact hu
