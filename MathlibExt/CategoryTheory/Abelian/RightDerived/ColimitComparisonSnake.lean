/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ColimitComparisonKernelCokernel
public import MathlibExt.Algebra.Homology.ShortComplex.ShortExactSequences
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# The degree-zero snake sequence of the canonical derived-colimit comparison

For an exact additive source functor, the actual degree-zero comparison maps
between two earned short exact rows. Exactness of the indexing colimits is
explicit in both categories. No preservation of those colimits by the source
functor is assumed. Native snake gives the six-term deviation sequence on the
actual comparison kernels and cokernels, with its original representative law.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uJ vJ uC vC uD vD

namespace CategoryTheory.Functor.RightDerivedColimitSnake

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasColimitsOfShape J D] [HasExactColimitsOfShape J D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local instance : PreservesFiniteLimits (F.rightDerived 0) :=
  preservesFiniteLimits_of_natIso F.rightDerivedZeroIsoSelf.symm
local instance : PreservesFiniteColimits (F.rightDerived 0) :=
  preservesFiniteColimits_of_natIso F.rightDerivedZeroIsoSelf.symm

local notation "P₁" => (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₁
local notation "P₂" => (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₂
local notation "P₃" => (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃

variable (S : J ⥤ ShortComplex.ShortExactSequences C)

/-- Map the actual short exact diagram by R0F, then take its native exact colimit. -/
def source : ShortComplex.ShortExactSequences D :=
  ShortComplex.ShortExactSequences.colimitSequence
    (S ⋙ ShortComplex.mapFunctor (F.rightDerived 0) (fun _ h => h.map_of_exact _))

/-- Take the actual short exact input colimit first, then apply the same R0F. -/
def target : ShortComplex.ShortExactSequences D :=
  (ShortComplex.mapFunctor (F.rightDerived 0) (fun _ h => h.map_of_exact _)).obj
    (ShortComplex.ShortExactSequences.colimitSequence S)

/-- The three original canonical comparisons form a morphism of these earned rows. -/
def comparison : (source F S).obj ⟶ (target F S).obj where
  τ₁ := (F.rightDerivedColimitComparison 0).app (S ⋙ P₁)
  τ₂ := (F.rightDerivedColimitComparison 0).app (S ⋙ P₂)
  τ₃ := (F.rightDerivedColimitComparison 0).app (S ⋙ P₃)
  comm₁₂ := ((F.rightDerivedColimitComparison 0).naturality
    (whiskerLeft (S ⋙ (ShortComplex.isShortExact C).ι) ShortComplex.π₁Toπ₂)).symm
  comm₂₃ := ((F.rightDerivedColimitComparison 0).naturality
    (whiskerLeft (S ⋙ (ShortComplex.isShortExact C).ι) ShortComplex.π₂Toπ₃)).symm

/-- Native kernels/cokernels of the actual row morphism supply the snake input. -/
def snakeInput : ShortComplex.SnakeInput D where
  L₀ := kernel (comparison F S)
  L₁ := (source F S).obj
  L₂ := (target F S).obj
  L₃ := cokernel (comparison F S)
  v₀₁ := kernel.ι (comparison F S)
  v₁₂ := comparison F S
  v₂₃ := cokernel.π (comparison F S)
  w₀₂ := kernel.condition _
  w₁₃ := cokernel.condition _
  h₀ := kernelIsKernel _
  h₃ := cokernelIsCokernel _
  L₁_exact := (source F S).property.exact
  epi_L₁_g := (source F S).property.epi_g
  L₂_exact := (target F S).property.exact
  mono_L₂_f := (target F S).property.mono_f

/-- The first snake kernel is the actual canonical comparison kernel. -/
def kernel₁Iso : (snakeInput F S).L₀.X₁ ≅
    (Functor.rightDerivedColimitComparisonKernel F 0).obj (S ⋙ P₁) :=
  PreservesKernel.iso ShortComplex.π₁ (comparison F S)
/-- The middle snake kernel retains the same comparison, without an Iso assumption. -/
def kernel₂Iso : (snakeInput F S).L₀.X₂ ≅
    (Functor.rightDerivedColimitComparisonKernel F 0).obj (S ⋙ P₂) :=
  PreservesKernel.iso ShortComplex.π₂ (comparison F S)
/-- The last snake kernel is the original third-component comparison kernel. -/
def kernel₃Iso : (snakeInput F S).L₀.X₃ ≅
    (Functor.rightDerivedColimitComparisonKernel F 0).obj (S ⋙ P₃) :=
  PreservesKernel.iso ShortComplex.π₃ (comparison F S)

/-- The first snake cokernel is the actual first-component comparison cokernel. -/
def cokernel₁Iso : (snakeInput F S).L₃.X₁ ≅
    (Functor.rightDerivedColimitComparisonCokernel F 0).obj (S ⋙ P₁) :=
  PreservesCokernel.iso ShortComplex.π₁ (comparison F S)
/-- The middle snake cokernel retains the original comparison projection. -/
def cokernel₂Iso : (snakeInput F S).L₃.X₂ ≅
    (Functor.rightDerivedColimitComparisonCokernel F 0).obj (S ⋙ P₂) :=
  PreservesCokernel.iso ShortComplex.π₂ (comparison F S)
/-- The last snake cokernel is the original third-component comparison cokernel. -/
def cokernel₃Iso : (snakeInput F S).L₃.X₃ ≅
    (Functor.rightDerivedColimitComparisonCokernel F 0).obj (S ⋙ P₃) :=
  PreservesCokernel.iso ShortComplex.π₃ (comparison F S)

/-- The canonical snake boundary between the actual degree-zero comparison objects. -/
def connecting : (Functor.rightDerivedColimitComparisonKernel F 0).obj (S ⋙ P₃) ⟶
    (Functor.rightDerivedColimitComparisonCokernel F 0).obj (S ⋙ P₁) :=
  (kernel₃Iso F S).inv ≫ (snakeInput F S).δ ≫ (cokernel₁Iso F S).hom

/-- The six actual kernel/cokernel terms and the same canonical snake boundary. -/
def sequence : ComposableArrows D 5 :=
  ComposableArrows.mk₅
    ((kernel₁Iso F S).inv ≫ (snakeInput F S).L₀.f ≫ (kernel₂Iso F S).hom)
    ((kernel₂Iso F S).inv ≫ (snakeInput F S).L₀.g ≫ (kernel₃Iso F S).hom)
    (connecting F S)
    ((cokernel₁Iso F S).inv ≫ (snakeInput F S).L₃.f ≫ (cokernel₂Iso F S).hom)
    ((cokernel₂Iso F S).inv ≫ (snakeInput F S).L₃.g ≫ (cokernel₃Iso F S).hom)

/-- Every endpoint chart is computed from native projection preservation. -/
def sequenceIso : (snakeInput F S).composableArrows ≅ sequence F S :=
  ComposableArrows.isoMk₅
    (kernel₁Iso F S) (kernel₂Iso F S) (kernel₃Iso F S)
    (cokernel₁Iso F S) (cokernel₂Iso F S) (cokernel₃Iso F S)
    (by simp [sequence, Category.assoc, Iso.hom_inv_id_assoc])
    (by simp [sequence, Category.assoc, Iso.hom_inv_id_assoc])
    (by simp [sequence, connecting, Category.assoc, Iso.hom_inv_id_assoc])
    (by simp [sequence, Category.assoc, Iso.hom_inv_id_assoc])
    (by simp [sequence, Category.assoc, Iso.hom_inv_id_assoc])

/-- Exactness is inherited from native snake through the computed six endpoint charts. -/
theorem sequence_exact : (sequence F S).Exact :=
  ComposableArrows.exact_of_iso (sequenceIso F S) (snakeInput F S).snake_lemma

/-- The earned source short exactness gives the initial monomorphism. -/
theorem sequence_first_mono : Mono ((sequence F S).map' 0 1) := by
  letI : Mono (snakeInput F S).L₁.f := (source F S).property.mono_f
  change Mono ((kernel₁Iso F S).inv ≫ (snakeInput F S).L₀.f ≫ (kernel₂Iso F S).hom)
  infer_instance

/-- The earned target short exactness gives the final epimorphism. -/
theorem sequence_last_epi : Epi ((sequence F S).map' 4 5) := by
  letI : Epi (snakeInput F S).L₂.g := (target F S).property.epi_g
  change Epi ((cokernel₂Iso F S).inv ≫ (snakeInput F S).L₃.g ≫ (cokernel₃Iso F S).hom)
  infer_instance

/-- The boundary is computed on the ORIGINAL lifting equations of native snake. -/
@[reassoc]
theorem connecting_eq {A : D}
    (x₃ : A ⟶ (Functor.rightDerivedColimitComparisonKernel F 0).obj (S ⋙ P₃))
    (x₂ : A ⟶ (source F S).obj.X₂) (x₁ : A ⟶ (target F S).obj.X₁)
    (h₂ : x₂ ≫ (source F S).obj.g =
      x₃ ≫ kernel.ι ((F.rightDerivedColimitComparison 0).app (S ⋙ P₃)))
    (h₁ : x₁ ≫ (target F S).obj.f =
      x₂ ≫ (F.rightDerivedColimitComparison 0).app (S ⋙ P₂)) :
    x₃ ≫ connecting F S =
      x₁ ≫ cokernel.π ((F.rightDerivedColimitComparison 0).app (S ⋙ P₁)) := by
  have h₂' : x₂ ≫ (snakeInput F S).L₁.g =
      (x₃ ≫ (kernel₃Iso F S).inv) ≫ (snakeInput F S).v₀₁.τ₃ := by
    rw [Category.assoc, PreservesKernel.iso_inv_ι]
    exact h₂
  change x₃ ≫ ((kernel₃Iso F S).inv ≫ (snakeInput F S).δ ≫
    (cokernel₁Iso F S).hom) = _
  rw [← Category.assoc, ← Category.assoc,
    (snakeInput F S).δ_eq (x₃ ≫ (kernel₃Iso F S).inv) x₂ x₁ h₂' h₁,
    Category.assoc, PreservesCokernel.π_iso_hom]

end CategoryTheory.Functor.RightDerivedColimitSnake
