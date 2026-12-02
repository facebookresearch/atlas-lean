/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RamificationInertia.MaximalUnramified
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Unramified.Field
import MathlibExt.RingTheory.DiscreteValuationRing.EtaleResidueExtension

/-!
# Finite unramified extensions with a prescribed residue field

Let `A` be a discrete valuation ring with fraction field `K`, complete for its maximal ideal, and
`Ω / K` a separably closed extension. Every finite separable extension `k` of the residue field
of `A` is the residue field of the integral closure `𝒪_E` of `A` in some intermediate field `E`
of `Ω / K` that is finite unramified relative to `A`
(`IntermediateField.exists_isFiniteUnramified_residueField_algEquiv`).

`IsDiscreteValuationRing.exists_etale_dvr_residueField_equiv_card_algEquiv_eq_of_isAdicComplete`
on `main` gives a finite étale discrete valuation ring `W'` over `A` with residue field `k`. Its
fraction field `L` is finite and separable over `K`, so embeds into `Ω` over `K`
(`IsSepClosed.lift`); for the image `E`, the integral closure of `A` in `E` is isomorphic to `W'`
as an `A`-algebra
(`IntermediateField.exists_isFiniteUnramified_integralClosure_algEquiv_of_etale`).

## Main results

* `IntermediateField.exists_isFiniteUnramified_residueField_algEquiv`.

## References

* J. S. Milne, *Algebraic Number Theory* (v3.08): proof of Proposition 7.50, pp. 127–128, with
  footnote 10, p. 127.
-/

@[expose] public section

universe u

namespace IntermediateField

variable {A K Ω : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

-- Every finite étale `A`-algebra that is an integrally closed domain on which `A` acts
-- faithfully is, as an `A`-algebra, the integral closure of `A` in a finite unramified
-- intermediate field of a separably closed extension of `K`.
theorem exists_isFiniteUnramified_integralClosure_algEquiv_of_etale [IsSepClosed Ω]
    (W : Type*) [CommRing W] [IsDomain W] [IsIntegrallyClosed W] [Algebra A W]
    [Module.Finite A W] [FaithfulSMul A W] [Algebra.Etale A W] :
    ∃ E : IntermediateField K Ω, IsFiniteUnramified A E ∧
      Nonempty (integralClosure A E ≃ₐ[A] W) := by
  let L := FractionRing W
  have hinj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A W L]
    exact (IsFractionRing.injective W L).comp (FaithfulSMul.algebraMap_injective A W)
  let _ : Algebra K L := (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower A K L :=
    IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap hinj a).symm
  -- `L / K` is finite.
  have : Algebra.IsAlgebraic A W := Algebra.IsAlgebraic.of_finite A W
  have : Algebra.IsAlgebraic W L := IsLocalization.isAlgebraic L (nonZeroDivisors W)
  have : Algebra.IsAlgebraic A L := Algebra.IsAlgebraic.trans A W L
  have : Algebra.IsAlgebraic K L :=
    (IsFractionRing.comap_isAlgebraic_iff (A := A) (K := K) (C := L)).mp inferInstance
  have : IsIntegralClosure W A L := IsIntegralClosure.of_isIntegrallyClosed W A L
  have : IsLocalization (Algebra.algebraMapSubmonoid W (nonZeroDivisors A)) L :=
    IsIntegralClosure.isLocalization A K L W
  have : Module.Finite K L := Module.Finite.of_isLocalization A W (nonZeroDivisors A)
  -- `L / K` is separable, being formally unramified.
  have : Algebra.FormallyUnramified W L :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors W)
  have : Algebra.FormallyUnramified A L := Algebra.FormallyUnramified.comp A W L
  have : Algebra.FormallyUnramified K L :=
    Algebra.FormallyUnramified.localization_base (nonZeroDivisors A)
  have : Algebra.IsSeparable K L := Algebra.FormallyUnramified.isSeparable K L
  -- Embed `L` into `Ω` over `K`.
  let φ : L →ₐ[K] Ω := IsSepClosed.lift
  let e : L ≃ₐ[K] φ.fieldRange :=
    AlgEquiv.ofBijective (φ.codRestrict φ.fieldRange.toSubalgebra fun x => ⟨x, rfl⟩)
      ⟨fun x y h => φ.toRingHom.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ =>
        ⟨x, Subtype.ext hx⟩⟩
  have : FiniteDimensional K φ.fieldRange := LinearEquiv.finiteDimensional e.toLinearEquiv
  let c : integralClosure A φ.fieldRange ≃ₐ[A] W :=
    (((e.restrictScalars A).mapIntegralClosure).symm.trans
      (IsIntegralClosure.equiv A (integralClosure A L) L W))
  have : Algebra.FormallyUnramified A W := inferInstance
  exact ⟨φ.fieldRange, ⟨inferInstance, Algebra.FormallyUnramified.of_equiv c.symm⟩, ⟨c⟩⟩

omit [IsDomain A] in
-- A discrete valuation ring structure passes along ring isomorphisms.
private theorem isDiscreteValuationRing_of_ringEquiv {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] (e : R ≃+* S) :
    IsDiscreteValuationRing R := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible S
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨e.symm ϖ, (MulEquiv.irreducible_iff e.symm.toMulEquiv).mpr hϖ, fun {x} hx => ?_⟩
  have hx' : e x ≠ 0 := (map_ne_zero_iff e e.injective).mpr hx
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx' hϖ
  refine ⟨n, ?_⟩
  have := (hn.map e.symm.toMulEquiv).symm
  simpa using this

-- The base ring maps injectively into the integral closure of `A` in an intermediate field.
omit [IsDomain A] in
private theorem faithfulSMul_integralClosure (E : IntermediateField K Ω) :
    FaithfulSMul A (integralClosure A E) := by
  refine (faithfulSMul_iff_algebraMap_injective A _).mpr fun a b hab => ?_
  have h : (algebraMap A E a : E) = algebraMap A E b := congrArg Subtype.val hab
  rw [IsScalarTower.algebraMap_apply A K E, IsScalarTower.algebraMap_apply A K E] at h
  exact IsFractionRing.injective A K ((algebraMap K E).injective h)

/-- **Finite unramified extensions with a prescribed residue field.** Let $A$ be a discrete
valuation ring, complete for its maximal ideal, with fraction field $K$ and residue field
$\kappa$, and let $\Omega/K$ be an extension with $\Omega$ separably closed. For every finite
separable extension $k$ of $\kappa$, in the same universe as $A$, there is an intermediate field
$E$ of $\Omega/K$ that is finite unramified relative to $A$, whose integral closure
$\mathcal{O}_E$ of $A$ is a discrete valuation ring with $A \to \mathcal{O}_E$ local, and whose
residue field is isomorphic to $k$ as a $\kappa$-algebra. -/
theorem exists_isFiniteUnramified_residueField_algEquiv {A : Type u} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [Algebra A K]
    [IsFractionRing A K] [Algebra A Ω] [IsScalarTower A K Ω] [IsSepClosed Ω]
    (k : Type u) [Field k] [Algebra (IsLocalRing.ResidueField A) k]
    [FiniteDimensional (IsLocalRing.ResidueField A) k]
    [Algebra.IsSeparable (IsLocalRing.ResidueField A) k] :
    ∃ (E : IntermediateField K Ω) (_ : IsFiniteUnramified A E)
      (_ : IsDiscreteValuationRing (integralClosure A E))
      (_ : IsLocalHom (algebraMap A (integralClosure A E))),
      Nonempty (IsLocalRing.ResidueField (integralClosure A E) ≃ₐ[IsLocalRing.ResidueField A]
        k) := by
  obtain ⟨W, _, _, _, _, _, _, _, _, _, _, _, ι, -⟩ :=
    IsDiscreteValuationRing.exists_etale_dvr_residueField_equiv_card_algEquiv_eq_of_isAdicComplete
      A k
  obtain ⟨E, hE, ⟨c⟩⟩ :=
    exists_isFiniteUnramified_integralClosure_algEquiv_of_etale (A := A) (K := K) (Ω := Ω) W
  have hD : IsDiscreteValuationRing (integralClosure A E) :=
    isDiscreteValuationRing_of_ringEquiv c.toRingEquiv
  have := faithfulSMul_integralClosure (A := A) E
  have hL : IsLocalHom (algebraMap A (integralClosure A E)) :=
    Algebra.IsIntegral.isLocalHom A (integralClosure A E)
  refine ⟨E, hE, hD, hL, ⟨AlgEquiv.trans ?_ ι⟩⟩
  let r := IsLocalRing.ResidueField.mapAlgEquiv c
  refine AlgEquiv.ofRingEquiv (f := r.toRingEquiv) fun x => ?_
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  rw [IsLocalRing.ResidueField.algebraMap_residue, IsLocalRing.ResidueField.algebraMap_residue]
  exact r.commutes a

end IntermediateField
