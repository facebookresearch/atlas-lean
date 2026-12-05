/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.NativeLocalizedDiagramCartesian

/-!
# The same chosen geometric realization preserves finite products

Use the two existing cartesian refinements, the actual image binary fan and the actual image of
`const Δ[0]` to apply Mathlib's binary-and-terminal criterion for finite products. The cartesian
comparisons are the already verified tensor and unit maps of the chosen geometric realization.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v wκ uH vH uD vD

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open CategoryTheory.Functor.OplaxMonoidal (δ η)
open SSet.RealizationDiagonalGenerators (scalar unitDiagram)
open scoped CGWH

namespace SSet.DerivedNativeRealizationTensor

variable [ModelCategory SSet.{v}]
  (hfib : fibrations SSet.{v} = SSet.modelCategoryQuillen.J.{v}.rlp)
  {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData SSet.{v} κ)
  {U : SSet.{v}ᵒᵖ ⥤ SSet.{v} ⥤ SSet.{v}} (tc : scalar.{v} ⊣₂ U)
  {V : SSet.{v} → SSet.{v} ⥤ SSet.{v}ᵒᵖ} (sk : ∀ X, V X ⊣ U.flip.obj X)
  (cof_cof : ∀ ⦃K K' : SSet.{v}⦄ (k : K ⟶ K') ⦃A B : SSet.{v}⦄ (i : A ⟶ B),
    Mono k → cofibrations SSet.{v} i →
      cofibrations SSet.{v} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{v}⦄ (k : K ⟶ K') ⦃A B : SSet.{v}⦄ (i : A ⟶ B),
    Mono k → trivialCofibrations SSet.{v} i →
      trivialCofibrations SSet.{v} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (hcof : cofibrations SSet.{v} = monomorphisms SSet.{v})
  {H : Type uH} [Category.{vH} H] (loc : CGWH.{u, v} ⥤ H)
  [loc.IsLocalization (CGWH.weakHomotopyEquivalences.{u, v})]
  [diagramWeak.{v}.IsMonoidal]
  {D : Type uD} [Category.{vD} D] (dl : SimplicialObject SSet.{v} ⥤ D)
  [dl.IsLocalization diagramWeak]

local notation "E" => LocalizedDiagramTensor dl
local notation "K" => CGWH.LocalizedPointProductCategory loc
local notation "G" => chosenGeometricRealizationLift hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "hGB" => chosenGeometricRealizationBraided hfib d tc sk cof_cof cof_triv hcof loc dl
local notation "sourceCartesian" => nativeLocalizedDiagramCartesian dl
local notation "targetCartesian" => CGWH.localizedPointProductCartesian loc

/-- The binary preservation instance uses exactly the actual two mapped projections. -/
theorem chosenGeometric_preservesPair (A B : E) : PreservesLimit (pair A B) G := by
  let _ := sourceCartesian
  let _ := targetCartesian
  let fan := BinaryFan.mk (CartesianMonoidalCategory.fst A B) (CartesianMonoidalCategory.snd A B)
  exact preservesLimit_of_preserves_limit_cone
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct A B)
    ((BinaryFan.isLimitMapConeEquiv (F := G) (s := fan)).symm
      (chosenGeometric_nativeBinaryFanIsLimit hfib d tc sk cof_cof cof_triv hcof loc dl A B))

/-- Preservation of the empty diagram uses the literal localized zero-simplex cone and its image. -/
theorem chosenGeometric_preservesEmpty : PreservesLimit (Functor.empty.{0} E) G := by
  let _ := sourceCartesian
  let _ := targetCartesian
  exact preservesLimit_of_preserves_limit_cone (nativeLocalizedUnitIsTerminal dl)
    (chosenGeometric_mapUnitConeIsLimit hfib d tc sk cof_cof cof_triv hcof loc dl)

/-- The actual chosen lift preserves finite products, by its binary fan and empty-cone images. -/
theorem chosenGeometric_preservesFiniteProducts : PreservesFiniteProducts G := by
  let _ := sourceCartesian
  let _ := targetCartesian
  let _ : PreservesLimitsOfShape (Discrete WalkingPair) G :=
    { preservesLimit {J} := by
        let _ := chosenGeometric_preservesPair hfib d tc sk cof_cof cof_triv hcof loc dl
          (J.obj ⟨WalkingPair.left⟩) (J.obj ⟨WalkingPair.right⟩)
        exact preservesLimit_of_iso_diagram G (diagramIsoPair J).symm }
  let _ := chosenGeometric_preservesEmpty hfib d tc sk cof_cof cof_triv hcof loc dl
  let _ := preservesLimitsOfShape_pempty_of_preservesTerminal G
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal G

/-- The canonical cartesian comparison is the unchanged geometric cotensorator. -/
theorem chosenGeometric_cartesian_prodComparison (A B : E) :
    letI := sourceCartesian
    letI := targetCartesian
    letI := nativeLocalizedDiagramBraiding dl
    letI := CGWH.instBraidedLocalizedPointProduct loc
    letI := hGB
    CartesianMonoidalCategory.prodComparison G A B = δ G A B := by
  let _ := sourceCartesian
  let _ := targetCartesian
  let _ := nativeLocalizedDiagramBraiding dl
  let _ := CGWH.instBraidedLocalizedPointProduct loc
  let _ := hGB
  exact (Functor.OplaxMonoidal.δ_of_cartesianMonoidalCategory G A B).symm

/-- The canonical terminal comparison is the unchanged geometric zero-simplex unit map. -/
theorem chosenGeometric_cartesian_terminalComparison :
    letI := sourceCartesian
    letI := targetCartesian
    letI := nativeLocalizedDiagramBraiding dl
    letI := CGWH.instBraidedLocalizedPointProduct loc
    letI := hGB
    CartesianMonoidalCategory.terminalComparison G = η G := by
  let _ := sourceCartesian
  let _ := targetCartesian
  let _ := nativeLocalizedDiagramBraiding dl
  let _ := CGWH.instBraidedLocalizedPointProduct loc
  let _ := hGB
  exact (Functor.OplaxMonoidal.η_of_cartesianMonoidalCategory G).symm

end SSet.DerivedNativeRealizationTensor
