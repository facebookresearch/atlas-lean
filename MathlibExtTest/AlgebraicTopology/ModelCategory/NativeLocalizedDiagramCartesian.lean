/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.NativeLocalizedDiagramCartesian

/-!
# The original cartesian tensor on the canonical diagram localization

Use the checked pointwise weak-preservation theorem to install the cartesian refinement on the
canonical localization, then check its actual source projections, unit and original braid.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe v

open CategoryTheory Limits MorphismProperty MonoidalCategory BraidedCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators (scalar unitDiagram)
open SSet.DerivedNativeRealizationTensor
open scoped Simplicial

namespace NativeLocalizedDiagramCartesianTest

variable [ModelCategory SSet.{v}]
  {U : SSet.{v}ᵒᵖ ⥤ SSet.{v} ⥤ SSet.{v}} (tc : scalar.{v} ⊣₂ U)
  (cof_cof : ∀ ⦃K K' : SSet.{v}⦄ (k : K ⟶ K') ⦃A B : SSet.{v}⦄ (i : A ⟶ B),
    Mono k → cofibrations SSet.{v} i →
      cofibrations SSet.{v} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{v}⦄ (k : K ⟶ K') ⦃A B : SSet.{v}⦄ (i : A ⟶ B),
    Mono k → trivialCofibrations SSet.{v} i →
      trivialCofibrations SSet.{v} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (hcof : cofibrations SSet.{v} = monomorphisms SSet.{v})

local notation "dl" => MorphismProperty.Q diagramWeak
local notation "L" => tensorLocalization dl
local notation "E" => LocalizedDiagramTensor dl
local notation "cart" => nativeLocalizedDiagramCartesian dl

/-- The existing source monoidal data are exactly the data of the cartesian refinement. -/
theorem exact_monoidal_data :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    (cart).toMonoidalCategory = (inferInstance : MonoidalCategory E) := rfl

example (X Y : SimplicialObject SSet.{v}) :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := cart
    (CartesianMonoidalCategory.fst ((L).obj X) ((L).obj Y) =
      (diagramTensorChart dl X Y).hom ≫ (L).map (CartesianMonoidalCategory.fst X Y)) ∧
    (CartesianMonoidalCategory.snd ((L).obj X) ((L).obj Y) =
      (diagramTensorChart dl X Y).hom ≫ (L).map (CartesianMonoidalCategory.snd X Y)) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  exact nativeLocalizedDiagramCartesian_projections dl X Y

example :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := cart
    ∀ A B : E,
      ((nativeLocalizedDiagramFst dl).app (A, B) =
        A ◁ CartesianMonoidalCategory.toUnit B ≫ (ρ_ A).hom) ∧
      ((nativeLocalizedDiagramSnd dl).app (A, B) =
        CartesianMonoidalCategory.toUnit A ▷ B ≫ (λ_ B).hom) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  intro A B
  exact ⟨nativeLocalizedDiagram_fst_def dl A B, nativeLocalizedDiagram_snd_def dl A B⟩

example :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := cart
    (𝟙_ E) = (L).obj ((SimplicialObject.const _).obj (Δ[0] : SSet.{v})) := rfl

example (X : SimplicialObject SSet.{v}) :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := cart
    CartesianMonoidalCategory.toUnit ((L).obj X) =
      (L).map (CartesianMonoidalCategory.toUnit X ≫ diagramUnitIso.hom) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  exact (nativeLocalizedUnitIsTerminal_from dl X).trans
    (congrArg (fun k => (L).map k) (nativeUnitDiagramIsTerminal_from X))

example :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := cart
    nativeLocalizedDiagramBraiding dl =
      (BraidedCategory.ofCartesianMonoidalCategory : BraidedCategory E) := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  exact nativeLocalizedDiagramCartesian_braiding dl

example (X Y : SimplicialObject SSet.{v}) :
    letI := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
    letI := cart
    letI := nativeLocalizedDiagramBraiding dl
    (β_ ((L).obj X) ((L).obj Y)).hom =
      (diagramTensorChart dl X Y).hom ≫ (L).map (β_ X Y).hom ≫
        (diagramTensorChart dl Y X).inv := by
  let _ := diagramWeak_isMonoidal tc cof_cof cof_triv hcof
  exact localized_diagram_braiding dl X Y

end NativeLocalizedDiagramCartesianTest
