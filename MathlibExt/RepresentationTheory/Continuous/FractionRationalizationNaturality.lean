/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Continuous.FractionRationalizationExact
public import Mathlib.RepresentationTheory.Intertwining

/-!
# Naturality of rationalization sequences

An equivariant coefficient map induces maps on torsion submodules, torsion
quotients, tensor rationalizations and cokernels. Their inclusion and projection
squares define morphisms of the two rationalization exact sequences.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe uR uK v w

namespace TopRep.FractionRationalization

variable {R : Type uR} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {K : Type uK} [CommRing K] [Algebra R K] [IsFractionRing R K]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M N : TopRep.{max uK w} R G} [DiscreteTopology M] [DiscreteTopology N]

private lemma maps_torsion (φ : M ⟶ N) :
    Submodule.torsion R M ≤ (Submodule.torsion R N).comap φ.hom.toLinearMap := by
  intro m hm
  obtain ⟨a, ha⟩ := hm
  refine ⟨a, ?_⟩
  change (a : R) • φ.hom m = 0
  rw [← φ.hom.toLinearMap.map_smul, ha, φ.hom.toLinearMap.map_zero]

/-- Tensor the coefficient map with the identity of the fraction ring. -/
def rationalMap (φ : M ⟶ N) : rationalObject (K := K) M ⟶ rationalObject (K := K) N := by
  let f := φ.hom.toIntertwiningMap.lTensor (Representation.trivial R G K)
  exact ConcreteCategory.ofHom (C := TopRep R G)
    { toLinearMap := f.toLinearMap
      cont := continuous_of_discreteTopology
      isIntertwining' g := by
        apply ContinuousLinearMap.ext
        intro x
        exact f.isIntertwining g x }

/-- The tensor map on pure tensors. -/
@[simp]
theorem rationalMap_tmul (φ : M ⟶ N) (a : K) (m : M) :
    rationalMap (K := K) φ (a ⊗ₜ[R] m) = a ⊗ₜ[R] φ.hom m := rfl

/-- Restrict the coefficient map to the torsion submodule. -/
def torsionMap (φ : M ⟶ N) : torsionObject (K := K) M ⟶ torsionObject (K := K) N :=
  ConcreteCategory.ofHom (C := TopRep R G)
    { toLinearMap :=
        (φ.hom.toLinearMap.comp (Submodule.torsion R M).subtype).codRestrict
          (Submodule.torsion R N) (fun m => by exact maps_torsion φ m.property)
      cont := continuous_of_discreteTopology
      isIntertwining' g := by
        apply ContinuousLinearMap.ext
        intro m
        apply Subtype.ext
        change φ.hom (M.ρ g m) = N.ρ g (φ.hom m)
        exact φ.hom.toIntertwiningMap.isIntertwining g m }

/-- The map induced on the torsion quotient. -/
def quotientMap (φ : M ⟶ N) : quotientObject (K := K) M ⟶ quotientObject (K := K) N :=
  ConcreteCategory.ofHom (C := TopRep R G)
    { toLinearMap := (Submodule.torsion R M).mapQ (Submodule.torsion R N)
        φ.hom.toLinearMap (by exact maps_torsion φ)
      cont := continuous_of_discreteTopology
      isIntertwining' g := by
        apply ContinuousLinearMap.ext
        intro x
        refine Submodule.Quotient.induction_on x ?_
        intro m
        change (Submodule.torsion R N).mkQ (φ.hom (M.ρ g m)) =
          (Submodule.torsion R N).mkQ (N.ρ g (φ.hom m))
        exact congrArg (Submodule.torsion R N).mkQ
          (φ.hom.toIntertwiningMap.isIntertwining g m) }

/-- The quotient map on representatives. -/
@[simp]
theorem quotientMap_mkQ (φ : M ⟶ N) (m : M) :
    quotientMap (K := K) φ ((Submodule.torsion R M).mkQ m) =
      (Submodule.torsion R N).mkQ (φ.hom m) := rfl

private lemma maps_rationalization_range (φ : M ⟶ N) :
    LinearMap.range (ModuleCat.FractionRationalization.map (R := R) (K := K) M) ≤
      (LinearMap.range (ModuleCat.FractionRationalization.map (R := R) (K := K) N)).comap
        (rationalMap (K := K) φ).hom.toLinearMap := by
  rintro x ⟨m, rfl⟩
  exact ⟨φ.hom m, (rationalMap_tmul (K := K) φ 1 m).symm⟩

/-- The map induced on rationalization cokernels. -/
def cokernelMap (φ : M ⟶ N) : cokernelObject (K := K) M ⟶ cokernelObject (K := K) N :=
  ConcreteCategory.ofHom (C := TopRep R G)
    { toLinearMap :=
        (LinearMap.range (ModuleCat.FractionRationalization.map (R := R) (K := K) M)).mapQ
          (LinearMap.range (ModuleCat.FractionRationalization.map (R := R) (K := K) N))
          (rationalMap (K := K) φ).hom.toLinearMap (by exact maps_rationalization_range (K := K) φ)
      cont := continuous_of_discreteTopology
      isIntertwining' g := by
        apply ContinuousLinearMap.ext
        intro x
        refine Submodule.Quotient.induction_on x ?_
        intro y
        change
          (LinearMap.range (ModuleCat.FractionRationalization.map (R := R) (K := K) N)).mkQ
              ((rationalMap (K := K) φ).hom ((rationalObject (K := K) M).ρ g y)) =
            (LinearMap.range (ModuleCat.FractionRationalization.map (R := R) (K := K) N)).mkQ
              ((rationalObject (K := K) N).ρ g ((rationalMap (K := K) φ).hom y))
        exact congrArg
          (LinearMap.range (ModuleCat.FractionRationalization.map (R := R) (K := K) N)).mkQ
          ((rationalMap (K := K) φ).hom.toIntertwiningMap.isIntertwining g y) }

/-- The cokernel map on tensor representatives. -/
@[simp]
theorem cokernelMap_mkQ (φ : M ⟶ N) (x : K ⊗[R] M) :
    cokernelMap (K := K) φ
        ((LinearMap.range (ModuleCat.FractionRationalization.map (R := R) (K := K) M)).mkQ x) =
      (LinearMap.range (ModuleCat.FractionRationalization.map (R := R) (K := K) N)).mkQ
        (rationalMap (K := K) φ x) := rfl

/-- Torsion inclusions are natural in coefficient maps. -/
@[reassoc]
theorem torsionInclusion_naturality (φ : M ⟶ N) :
    torsionMap (K := K) φ ≫ torsionInclusion (K := K) N =
      torsionInclusion (K := K) M ≫ φ := by
  apply TopRep.hom_ext
  ext m
  rfl

/-- Torsion quotient projections are natural in coefficient maps. -/
@[reassoc]
theorem torsionProjection_naturality (φ : M ⟶ N) :
    φ ≫ torsionProjection (K := K) N =
      torsionProjection (K := K) M ≫ quotientMap (K := K) φ := by
  apply TopRep.hom_ext
  ext m
  rfl

/-- Rationalization is natural in coefficient maps. -/
@[reassoc]
theorem map_naturality (φ : M ⟶ N) :
    φ ≫ map (K := K) N = map (K := K) M ≫ rationalMap (K := K) φ := by
  apply TopRep.hom_ext
  ext m
  exact (rationalMap_tmul (K := K) φ 1 m).symm

/-- Quotient embeddings are natural in coefficient maps. -/
@[reassoc]
theorem reducedMap_naturality (φ : M ⟶ N) :
    quotientMap (K := K) φ ≫ reducedMap (K := K) N =
      reducedMap (K := K) M ≫ rationalMap (K := K) φ := by
  apply TopRep.hom_ext
  ext x
  refine Submodule.Quotient.induction_on x ?_
  intro m
  exact (rationalMap_tmul (K := K) φ 1 m).symm

/-- Cokernel projections are natural in coefficient maps. -/
@[reassoc]
theorem cokernelProjection_naturality (φ : M ⟶ N) :
    rationalMap (K := K) φ ≫ cokernelProjection (K := K) N =
      cokernelProjection (K := K) M ≫ cokernelMap (K := K) φ := by
  apply TopRep.hom_ext
  ext x
  rfl

/-- The morphism of torsion exact sequences induced by a coefficient map. -/
def torsionSequenceMap (φ : M ⟶ N) :
    torsionSequence (K := K) M ⟶ torsionSequence (K := K) N where
  τ₁ := torsionMap (K := K) φ
  τ₂ := φ
  τ₃ := quotientMap (K := K) φ
  comm₁₂ := torsionInclusion_naturality (K := K) φ
  comm₂₃ := torsionProjection_naturality (K := K) φ

/-- The morphism of rationalization exact sequences induced by a coefficient map. -/
def rationalSequenceMap (φ : M ⟶ N) :
    rationalSequence (K := K) M ⟶ rationalSequence (K := K) N where
  τ₁ := quotientMap (K := K) φ
  τ₂ := rationalMap (K := K) φ
  τ₃ := cokernelMap (K := K) φ
  comm₁₂ := reducedMap_naturality (K := K) φ
  comm₂₃ := cokernelProjection_naturality (K := K) φ

end TopRep.FractionRationalization
