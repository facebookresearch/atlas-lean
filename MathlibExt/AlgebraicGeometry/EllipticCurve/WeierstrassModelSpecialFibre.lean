/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassModel
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# The special fibre of a Weierstrass model

Let `R` be a discrete valuation ring with residue field `k` and fraction field `K`, `E` an
elliptic curve over `K`, and `M` an abstract integral Weierstrass model of `E` over `R`, with
total space `𝒲` and structure morphism `f : 𝒲 ⟶ Spec R`. The special fibre `𝒲_k` is the pullback
of `f` along `Spec k ⟶ Spec R`. This file records the facts about it used to show that morphisms
of Weierstrass models are finite:

* the projection `𝒲_k ⟶ 𝒲` is a closed immersion, whose image is the fibre of `f` over the
  closed point of `Spec R`;
* `𝒲_k` is irreducible (by geometric irreducibility over `k`) and noetherian;
* every point of `𝒲` lies over the generic point or over the closed point of `Spec R`.

Together with the field `topologicalKrullDim_specialFibre` of `M`, the special fibre is an
irreducible noetherian scheme of dimension `1`.

## Main results

* `WeierstrassCurve.WeierstrassModel.isClosedImmersion_specialFibre`,
  `WeierstrassCurve.WeierstrassModel.irreducibleSpace_specialFibre`,
  `WeierstrassCurve.WeierstrassModel.isNoetherian_specialFibre`: facts about the special fibre,
  registered as instances.
* `WeierstrassCurve.WeierstrassModel.mem_range_specialFibre_of_ne_genericPoint`: a point of `𝒲`
  not over the generic point of `Spec R` lies in the special fibre.
* `WeierstrassCurve.WeierstrassModel.f_specialFibre_ne_genericPoint`: a point of the special fibre
  does not lie over the generic point of `Spec R`.

## References

* B. Conrad, *Minimal models for elliptic curves* (21 November 2015), Example 2.5, p. 2.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace WeierstrassCurve.WeierstrassModel

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type u} [Field K]
  [Algebra R K] [IsFractionRing R K] {E : WeierstrassCurve K} [E.IsElliptic]

-- `Spec k ⟶ Spec R` is a closed immersion.
private instance isClosedImmersion_specMap_residue :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) :=
  IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective

-- The point of `Spec k` maps to the closed point of `Spec R`.
private theorem specMap_residue_apply (x : Spec (CommRingCat.of (IsLocalRing.ResidueField R))) :
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) x = IsLocalRing.closedPoint R := by
  apply PrimeSpectrum.ext
  have hx : (x : PrimeSpectrum (IsLocalRing.ResidueField R)).asIdeal = ⊥ :=
    @Ideal.eq_bot_of_prime _ _ _ (PrimeSpectrum.isPrime x)
  change Ideal.comap (IsLocalRing.residue R) x.asIdeal = IsLocalRing.maximalIdeal R
  rw [hx, ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]

-- Every point of `Spec R` is its generic point or its closed point.
private theorem eq_genericPoint_or_eq_closedPoint (x : Spec (CommRingCat.of R)) :
    x = genericPoint (Spec (CommRingCat.of R)) ∨ x = IsLocalRing.closedPoint R := by
  have : IsDomain (CommRingCat.of R) := ‹_›
  rw [genericPoint_eq_bot_of_affine]
  by_cases hx : x.asIdeal = ⊥
  · exact Or.inl (PrimeSpectrum.ext hx)
  · exact Or.inr (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal
      (Ring.DimensionLEOne.maximalOfPrime hx x.isPrime)))

-- The closed point of `Spec R` is not its generic point.
private theorem closedPoint_ne_genericPoint :
    IsLocalRing.closedPoint R ≠ genericPoint (Spec (CommRingCat.of R)) := by
  have : IsDomain (CommRingCat.of R) := ‹_›
  rw [genericPoint_eq_bot_of_affine]
  intro h
  have h' : IsLocalRing.maximalIdeal R = ⊥ := congrArg PrimeSpectrum.asIdeal h
  exact IsDiscreteValuationRing.not_isField R
    ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr h')

/-- The projection from the special fibre of a Weierstrass model to its total space is a closed
immersion. -/
theorem isClosedImmersion_specialFibre (M : E.WeierstrassModel R) :
    IsClosedImmersion (pullback.fst M.f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) :=
  inferInstance

/-- The special fibre of a Weierstrass model is irreducible. -/
theorem irreducibleSpace_specialFibre (M : E.WeierstrassModel R) :
    IrreducibleSpace
      (pullback M.f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) : Scheme.{u}) :=
  M.geometricallyIrreducible_specialFibre.geometrically_irreducibleSpace (𝟙 _) (𝟙 _) _
    IsPullback.of_id_fst

/-- The special fibre of a Weierstrass model is noetherian. -/
theorem isNoetherian_specialFibre (M : E.WeierstrassModel R) :
    IsNoetherian (pullback M.f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) := {}

attribute [instance] isClosedImmersion_specialFibre irreducibleSpace_specialFibre
  isNoetherian_specialFibre

/-- A point of the total space of a Weierstrass model that does not lie over the generic point of
`Spec R` lies in the special fibre. -/
theorem mem_range_specialFibre_of_ne_genericPoint (M : E.WeierstrassModel R) {x : M.𝒲}
    (hx : M.f x ≠ genericPoint (Spec (CommRingCat.of R))) :
    x ∈ Set.range (pullback.fst M.f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) := by
  rw [Scheme.Pullback.range_fst]
  obtain ⟨y⟩ : Nonempty (Spec (CommRingCat.of (IsLocalRing.ResidueField R))) := inferInstance
  refine ⟨y, ?_⟩
  rw [specMap_residue_apply]
  exact ((eq_genericPoint_or_eq_closedPoint (M.f x)).resolve_left hx).symm

/-- A point of the special fibre of a Weierstrass model does not lie over the generic point of
`Spec R`. -/
theorem f_specialFibre_ne_genericPoint (M : E.WeierstrassModel R)
    (c : (pullback M.f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) : Scheme.{u})) :
    M.f (pullback.fst M.f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) c) ≠
      genericPoint (Spec (CommRingCat.of R)) := by
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, specMap_residue_apply]
  exact closedPoint_ne_genericPoint

end WeierstrassCurve.WeierstrassModel
