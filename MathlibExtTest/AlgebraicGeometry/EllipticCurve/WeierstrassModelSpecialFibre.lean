/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassModelSpecialFibre
public import MathlibExt.Topology.KrullDimensionOne

/-! Tests for `MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassModelSpecialFibre`. -/

open AlgebraicGeometry CategoryTheory Limits

namespace WeierstrassModelSpecialFibreTest

#check @WeierstrassCurve.WeierstrassModel.isClosedImmersion_specialFibre
#check @WeierstrassCurve.WeierstrassModel.irreducibleSpace_specialFibre
#check @WeierstrassCurve.WeierstrassModel.isNoetherian_specialFibre
#check @WeierstrassCurve.WeierstrassModel.mem_range_specialFibre_of_ne_genericPoint
#check @WeierstrassCurve.WeierstrassModel.f_specialFibre_ne_genericPoint

variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {E : WeierstrassCurve K} [E.IsElliptic] (M : E.WeierstrassModel R)

/-- The special fibre is a noetherian topological space. -/
example : TopologicalSpace.NoetherianSpace
    (pullback M.f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) : Scheme) :=
  inferInstance

/-- The special fibre is irreducible, by instance search. -/
example : IrreducibleSpace
    (pullback M.f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) : Scheme) :=
  inferInstance

/-- The projection from the special fibre is a closed immersion, by instance search. -/
example : IsClosedImmersion
    (pullback.fst M.f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) :=
  inferInstance

/-- A proper closed subset of the special fibre is finite. -/
example {F : Set (pullback M.f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) : Scheme)}
    (hF : IsClosed F) (hne : F ≠ Set.univ) : F.Finite :=
  finite_of_isClosed_of_ne_univ_of_topologicalKrullDim_le_one M.topologicalKrullDim_specialFibre.le
    hF hne

/-- The projection from the special fibre is injective on points. -/
example : Function.Injective
    (pullback.fst M.f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) :=
  (Scheme.Hom.isClosedEmbedding _).injective

/-- Every point of the total space lies over the generic point or in the special fibre, and the
two cases exclude each other. -/
example (x : M.𝒲) :
    (M.f x = genericPoint (Spec (CommRingCat.of R)) ∨
      x ∈ Set.range (pullback.fst M.f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))) ∧
    ¬ (M.f x = genericPoint (Spec (CommRingCat.of R)) ∧
      x ∈ Set.range (pullback.fst M.f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))) := by
  refine ⟨?_, ?_⟩
  · by_cases hx : M.f x = genericPoint (Spec (CommRingCat.of R))
    · exact Or.inl hx
    · exact Or.inr (M.mem_range_specialFibre_of_ne_genericPoint hx)
  · rintro ⟨hx, c, rfl⟩
    exact M.f_specialFibre_ne_genericPoint c hx

end WeierstrassModelSpecialFibreTest
