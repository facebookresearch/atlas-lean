/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.InitialFirstCoordinateSupport
public import MathlibExt.Algebra.Homology.SpectralSequence.Opposite

/-!
# Initial support and finite quotients of full spectral-sequence morphisms

Initial support transfers through epimorphic initial components, or in the
reverse direction through monomorphic initial components. Arbitrary full
morphisms induce maps of the actual zeroth-stage kernel cokernels, with their
original projection and page charts. Categorical op/unop keeps r, r₀ and
(p,q); the page displacement reverses from (r,1-r) to (-r,r-1). The same
lower or upper object-support bound is retained at the unchanged coordinates.
-/

@[expose] public noncomputable section

namespace CategoryTheory.SpectralSequence

open CategoryTheory Limits HomologicalComplex

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- The finite quotient map is constructed by the native kernel and cokernel maps. -/
def initialKernelQuotientMap {S T : SpectralSequence C c r₀} (φ : S ⟶ T) (i : κ) :
    cokernel (kernel.ι (initialPageStage S i 0).proj) ⟶
      cokernel (kernel.ι (initialPageStage T i 0).proj) := by
  let f := (φ.hom (r₀ + ((0 : ℕ) : ℤ)) (by omega)).f i
  exact cokernel.map _ _
    (kernel.map (initialPageStage S i 0).proj (initialPageStage T i 0).proj f f
      (by simp [initialPageStage])) f (by simp [kernel.map])

@[reassoc]
theorem initialKernelQuotientMap_π {S T : SpectralSequence C c r₀} (φ : S ⟶ T) (i : κ) :
    cokernel.π (kernel.ι (initialPageStage S i 0).proj) ≫ initialKernelQuotientMap φ i =
      (φ.hom (r₀ + ((0 : ℕ) : ℤ)) (by omega)).f i ≫
        cokernel.π (kernel.ι (initialPageStage T i 0).proj) := by
  simp only [initialKernelQuotientMap, cokernel.map, cokernel.π_desc]

/-- The original finite quotient charts retain the actual initial-page component. -/
@[reassoc]
theorem initialKernelQuotientMap_chart {S T : SpectralSequence C c r₀}
    (φ : S ⟶ T) (i : κ) :
    initialKernelQuotientMap φ i ≫ (initialPageStageKernelQuotientIso T i 0).hom =
      (initialPageStageKernelQuotientIso S i 0).hom ≫
        (φ.hom (r₀ + ((0 : ℕ) : ℤ)) (by omega)).f i := by
  apply (cancel_epi (cokernel.π (kernel.ι (initialPageStage S i 0).proj))).1
  simp only [Category.assoc, initialKernelQuotientMap_π_assoc,
    initialPageStageKernelQuotientIso_π, initialPageStageKernelQuotientIso_π_assoc,
    initialPageStage, Category.id_comp, Category.comp_id]

theorem initialKernelQuotientMap_id (S : SpectralSequence C c r₀) (i : κ) :
    initialKernelQuotientMap (𝟙 S) i = 𝟙 _ := by
  apply (cancel_mono (initialPageStageKernelQuotientIso S i 0).hom).1
  simpa using initialKernelQuotientMap_chart (𝟙 S) i

theorem initialKernelQuotientMap_comp {S T U : SpectralSequence C c r₀}
    (φ : S ⟶ T) (ψ : T ⟶ U) (i : κ) :
    initialKernelQuotientMap (φ ≫ ψ) i =
      initialKernelQuotientMap φ i ≫ initialKernelQuotientMap ψ i := by
  apply (cancel_mono (initialPageStageKernelQuotientIso U i 0).hom).1
  simp [Category.assoc, initialKernelQuotientMap_chart, initialKernelQuotientMap_chart_assoc]

/-- The actual finite kernel quotients are functorial in the full native morphism. -/
def initialKernelQuotientFunctor (C : Type u) [Category.{v} C] [Abelian C]
    (c : ℤ → ComplexShape κ) (r₀ : ℤ) (i : κ) : SpectralSequence C c r₀ ⥤ C where
  obj S := cokernel (kernel.ι (initialPageStage S i 0).proj)
  map φ := initialKernelQuotientMap φ i
  map_id S := initialKernelQuotientMap_id S i
  map_comp φ ψ := initialKernelQuotientMap_comp φ ψ i

section CoordinateSupport

variable {c : ℤ → ComplexShape (ℤ × ℤ)}

/-- A lower first-coordinate bound on the original initial page. -/
def InitialLowerSupport (S : SpectralSequence C c r₀) (a : ℤ) : Prop :=
  ∀ p q : ℤ, p < a → IsZero ((S.page r₀ le_rfl).X (p, q))

/-- An upper first-coordinate bound on that same initial page. -/
def InitialUpperSupport (S : SpectralSequence C c r₀) (b : ℤ) : Prop :=
  ∀ p q : ℤ, b < p → IsZero ((S.page r₀ le_rfl).X (p, q))

theorem initialLowerSupport_of_epi {S T : SpectralSequence C c r₀} (φ : S ⟶ T) (a : ℤ)
    (hS : InitialLowerSupport S a)
    (hφ : ∀ p q : ℤ, p < a → Epi ((φ.hom r₀ le_rfl).f (p, q))) : InitialLowerSupport T a := by
  intro p q hp
  letI := hφ p q hp
  exact IsZero.of_epi ((φ.hom r₀ le_rfl).f (p, q)) (hS p q hp)

theorem initialLowerSupport_of_mono {S T : SpectralSequence C c r₀} (φ : S ⟶ T) (a : ℤ)
    (hT : InitialLowerSupport T a)
    (hφ : ∀ p q : ℤ, p < a → Mono ((φ.hom r₀ le_rfl).f (p, q))) : InitialLowerSupport S a := by
  intro p q hp
  letI := hφ p q hp
  exact IsZero.of_mono ((φ.hom r₀ le_rfl).f (p, q)) (hT p q hp)

/-- An arbitrary full morphism vanishes on the source's unsupported initial positions. -/
theorem initialMap_eq_zero_below {S T : SpectralSequence C c r₀} (φ : S ⟶ T) (a : ℤ)
    (hS : InitialLowerSupport S a) (p q : ℤ) (hp : p < a) :
    (φ.hom r₀ le_rfl).f (p, q) = 0 := (hS p q hp).eq_zero_of_src _

theorem initialLowerSupport_op_iff (S : SpectralSequence C c r₀) (a : ℤ) :
    InitialLowerSupport S.op a ↔ InitialLowerSupport S a := by
  constructor
  · intro h p q hp
    exact (h p q hp).unop
  · intro h p q hp
    exact (h p q hp).op

theorem initialUpperSupport_op_iff (S : SpectralSequence C c r₀) (b : ℤ) :
    InitialUpperSupport S.op b ↔ InitialUpperSupport S b := by
  constructor
  · intro h p q hp
    exact (h p q hp).unop
  · intro h p q hp
    exact (h p q hp).op

theorem initialLowerSupport_unop_iff (S : SpectralSequence Cᵒᵖ c r₀) (a : ℤ) :
    InitialLowerSupport S.unop a ↔ InitialLowerSupport S a := by
  constructor
  · intro h p q hp
    exact (h p q hp).op
  · intro h p q hp
    exact (h p q hp).unop

theorem initialUpperSupport_unop_iff (S : SpectralSequence Cᵒᵖ c r₀) (b : ℤ) :
    InitialUpperSupport S.unop b ↔ InitialUpperSupport S b := by
  constructor
  · intro h p q hp
    exact (h p q hp).op
  · intro h p q hp
    exact (h p q hp).unop

end CoordinateSupport

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

/-- The target's boundary stabilization is earned from the source support and initial epimorphisms. -/
theorem boundariesInfinity_eq_finite_of_initial_epi
    {S T : SpectralSequence C (fun r => ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) r₀}
    (φ : S ⟶ T) (a : ℤ) (hS : InitialLowerSupport S a)
    (hφ : ∀ p q : ℤ, p < a → Epi ((φ.hom r₀ le_rfl).f (p, q))) (p q : ℤ) :
    initialPageBoundariesInfinity T (p, q) = initialPageBoundarySubobject T (p, q)
      (InitialFirstCoordinateSupport.incomingStabilityOffset a r₀ p) :=
  InitialFirstCoordinateSupport.boundariesInfinity_eq_finite T a
    (initialLowerSupport_of_epi φ a hS hφ) p q

end CategoryTheory.SpectralSequence
