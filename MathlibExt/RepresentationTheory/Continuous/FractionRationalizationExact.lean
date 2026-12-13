/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.FractionRationalization
public import MathlibExt.RepresentationTheory.Continuous.OfDiscrete
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.ContShortExactDiscrete

/-!
# Rationalization exact sequences of discrete representations

The tensor, torsion, quotient and cokernel representations carry discrete
topologies. Their equivariant inclusions and projections are continuous.
Localization identifies the torsion kernel, giving two continuous short exact
sequences with the given representation as their common coefficient object.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe uR uK v w

namespace TopRep

section DiscreteRepresentation

variable {R : Type uR} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {G : Type v} [Group G] {X : Type w} [AddCommGroup X] [Module R X]

/-- The discrete topological representation associated to a representation. -/
def ofDiscreteRepresentation (ρ : Representation R G X) : TopRep.{w} R G := by
  letI : DistribMulAction G X := DistribMulAction.compHom X ρ
  letI : SMulCommClass G R X := ⟨fun g r x => by
    change ρ g (r • x) = r • ρ g x
    exact (ρ g).map_smul r x⟩
  exact ofDiscrete R G X

@[simp]
theorem ofDiscreteRepresentation_ρ_apply (ρ : Representation R G X) (g : G) (x : X) :
    (ofDiscreteRepresentation ρ).ρ g x = ρ g x := rfl

instance (ρ : Representation R G X) : DiscreteTopology (ofDiscreteRepresentation ρ) := by
  dsimp only [ofDiscreteRepresentation]
  infer_instance

end DiscreteRepresentation

namespace FractionRationalization

variable {R : Type uR} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {K : Type uK} [CommRing K] [Algebra R K] [IsFractionRing R K]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : TopRep.{max uK w} R G) [DiscreteTopology M]

local notation "rho" => M.ρ.toRepresentation
local notation "T" => Submodule.torsion R M
local notation "iota" => ModuleCat.FractionRationalization.map (R := R) (K := K) M
local notation "iotaQ" => ModuleCat.FractionRationalization.reducedMap (R := R) (K := K) M

/-- Tensor rationalization as a discrete topological representation. -/
def rationalObject : TopRep.{max uK w} R G :=
  ofDiscreteRepresentation (Representation.FractionRationalization.rationalRepresentation
    (K := K) rho)

/-- The torsion submodule with its restricted action. -/
def torsionObject : TopRep.{max uK w} R G :=
  ofDiscreteRepresentation (Representation.FractionRationalization.torsionSubrepresentation
    (K := K) rho).toRepresentation

/-- The discrete quotient by the torsion submodule. -/
def quotientObject : TopRep.{max uK w} R G :=
  ofDiscreteRepresentation (Representation.FractionRationalization.torsionQuotientRepresentation
    (K := K) rho)

/-- The discrete rationalization cokernel. -/
def cokernelObject : TopRep.{max uK w} R G :=
  ofDiscreteRepresentation (Representation.FractionRationalization.cokernelRepresentation
    (K := K) rho)

/-- The continuous equivariant torsion inclusion. -/
def torsionInclusion : torsionObject (K := K) M ⟶ M :=
  ConcreteCategory.ofHom (C := TopRep R G)
    { toLinearMap := T.subtype
      cont := continuous_of_discreteTopology
      isIntertwining' g := by
        ext x
        exact (Representation.FractionRationalization.torsionInclusion
          (K := K) rho).isIntertwining g x }

/-- The continuous equivariant torsion quotient projection. -/
def torsionProjection : M ⟶ quotientObject (K := K) M :=
  ConcreteCategory.ofHom (C := TopRep R G)
    { toLinearMap := T.mkQ
      cont := continuous_of_discreteTopology
      isIntertwining' g := by
        ext x
        exact (Representation.FractionRationalization.torsionProjection
          (K := K) rho).isIntertwining g x }

/-- The continuous equivariant map `m ↦ 1 ⊗ m`. -/
def map : M ⟶ rationalObject (K := K) M :=
  ConcreteCategory.ofHom (C := TopRep R G)
    { toLinearMap := iota
      cont := continuous_of_discreteTopology
      isIntertwining' g := by
        ext x
        exact (Representation.FractionRationalization.tmulMap (K := K) rho 1).isIntertwining g x }

/-- The continuous equivariant embedding of the torsion quotient. -/
def reducedMap : quotientObject (K := K) M ⟶ rationalObject (K := K) M :=
  ConcreteCategory.ofHom (C := TopRep R G)
    { toLinearMap := iotaQ
      cont := continuous_of_discreteTopology
      isIntertwining' g := by
        ext x
        exact (Representation.FractionRationalization.reducedMap (K := K) rho).isIntertwining g x }

/-- The continuous equivariant rationalization cokernel projection. -/
def cokernelProjection : rationalObject (K := K) M ⟶ cokernelObject (K := K) M :=
  ConcreteCategory.ofHom (C := TopRep R G)
    { toLinearMap := (LinearMap.range iota).mkQ
      cont := continuous_of_discreteTopology
      isIntertwining' g := by
        ext x
        exact (Representation.FractionRationalization.cokernelProjection
          (K := K) rho).isIntertwining g x }

/-- The kernel of rationalization is the torsion submodule. -/
theorem map_eq_zero_iff_torsion (m : M) : map (K := K) M m = 0 ↔ m ∈ T := by
  change iota m = 0 ↔ m ∈ T
  rw [← ModuleCat.FractionRationalization.ker_map (R := R) (K := K) M]

/-- The torsion coefficient object is a torsion module. -/
theorem torsionObject_isTorsion : Module.IsTorsion R (torsionObject (K := K) M) :=
  ModuleCat.FractionRationalization.torsion_isTorsion (R := R) M

/-- Localization denominators annihilate the cokernel classes. -/
theorem cokernelObject_isTorsion : Module.IsTorsion R (cokernelObject (K := K) M) :=
  ModuleCat.FractionRationalization.cokernel_isTorsion (R := R) (K := K) M

/-- The quotient factor composes to rationalization. -/
theorem torsionProjection_comp_reducedMap :
    torsionProjection (K := K) M ≫ reducedMap (K := K) M = map (K := K) M := by
  apply TopRep.hom_ext
  ext m
  rfl

@[implicit_reducible]
/-- The continuous short complex of the torsion inclusion and quotient. -/
def torsionSequence : ShortComplex (TopRep.{max uK w} R G) := by
  exact ShortComplex.mk (torsionInclusion (K := K) M) (torsionProjection (K := K) M) (by
    apply TopRep.hom_ext
    ext m
    exact congrArg (fun f : ModuleCat.of R T ⟶ ModuleCat.of R (M ⧸ T) => f.hom m)
      (ModuleCat.FractionRationalization.torsionSequence (R := R) M).zero)

@[implicit_reducible]
/-- The continuous short complex of the quotient embedding and cokernel projection. -/
def rationalSequence : ShortComplex (TopRep.{max uK w} R G) := by
  exact ShortComplex.mk (reducedMap (K := K) M) (cokernelProjection (K := K) M) (by
    apply TopRep.hom_ext
    ext m
    exact congrArg (fun f : ModuleCat.of R (M ⧸ T) ⟶
      ModuleCat.of R ((K ⊗[R] M) ⧸ LinearMap.range iota) => f.hom m)
      (ModuleCat.FractionRationalization.rationalSequence (R := R) (K := K) M).zero)

variable (hM : ∀ m : M, IsOpen {g : G | M.ρ g m = m})

/-- Tensor rationalization has open stabilizers. -/
theorem rationalObject_openStabilizers :
    ∀ x : rationalObject (K := K) M, IsOpen {g : G | (rationalObject (K := K) M).ρ g x = x} :=
  Representation.FractionRationalization.rationalRepresentation_openStabilizers (K := K) rho hM

/-- The torsion subobject has open stabilizers. -/
theorem torsionObject_openStabilizers :
    ∀ x : torsionObject (K := K) M, IsOpen {g : G | (torsionObject (K := K) M).ρ g x = x} :=
  Representation.FractionRationalization.torsionSubrepresentation_openStabilizers (K := K) rho hM

/-- The torsion quotient has open stabilizers. -/
theorem quotientObject_openStabilizers :
    ∀ x : quotientObject (K := K) M, IsOpen {g : G | (quotientObject (K := K) M).ρ g x = x} :=
  Representation.FractionRationalization.torsionQuotientRepresentation_openStabilizers
    (K := K) rho hM

/-- The rationalization cokernel has open stabilizers. -/
theorem cokernelObject_openStabilizers :
    ∀ x : cokernelObject (K := K) M, IsOpen {g : G | (cokernelObject (K := K) M).ρ g x = x} :=
  Representation.FractionRationalization.cokernelRepresentation_openStabilizers (K := K) rho hM

/-- The torsion inclusion and quotient form a continuous short exact sequence. -/
theorem torsionSequence_contShortExact : ContShortExact (torsionSequence (K := K) M) := by
  refine ContShortExact.of_discrete T.subtype_injective ?_ T.mkQ_surjective hM
  intro m hm
  have he : Function.Exact T.subtype T.mkQ :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      (ModuleCat.FractionRationalization.torsionSequence (R := R) M)).mp
        (ModuleCat.FractionRationalization.torsionSequence_shortExact (R := R) M).exact
  exact (he m).mp hm

/-- The quotient embedding and cokernel projection form a continuous short exact sequence. -/
theorem rationalSequence_contShortExact : ContShortExact (rationalSequence (K := K) M) := by
  refine ContShortExact.of_discrete
    (ModuleCat.FractionRationalization.reducedMap_injective (R := R) (K := K) M) ?_
    (LinearMap.range iota).mkQ_surjective (rationalObject_openStabilizers (K := K) M hM)
  intro x hx
  have he : Function.Exact iotaQ (LinearMap.range iota).mkQ :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      (ModuleCat.FractionRationalization.rationalSequence (R := R) (K := K) M)).mp
        (ModuleCat.FractionRationalization.rationalSequence_shortExact (R := R) (K := K) M).exact
  exact (he x).mp hx

end FractionRationalization

end TopRep
