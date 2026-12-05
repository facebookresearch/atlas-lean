/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceHom
import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHReplacements
import MathlibExt.Topology.Category.PointedCGWH.CurrentCanonicalSmashSM7

/-!
# The derived based mapping object of pointed CGWH spaces

The original derived internal-Hom producer `DerivedTensorSource.derivedInternalHom` is
instantiated at the actual pointed category `PointedCGWH = Under CGWH.point` with its native
smash product, based internal Hom, unit `S⁰` and the transferred smash SM7 instance. Its
precomposition input is the original SM7 corner. The replacements are the original
fixed-cardinal small-object factorization of CGWH, read on underlying maps of pointed arrows,
and the identity fibrant replacement (every pointed space is fibrant). No enrichment, derived
comparison or weak-Hom outcome is assumed.
-/

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra Opposite
open MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

universe u v

noncomputable section

namespace PointedCGWHDerivedHomClient

local notation "Qₚ" => PointedCGWH.cofibrantReplacement
local notation "Rₚ" => PointedCGWH.fibrantReplacement

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)

/-- The derived based mapping object on the pointed homotopy category. -/
def derivedHom :
    (weakEquivalences PointedCGWH.{u, v}).Localizationᵒᵖ ⥤
      (weakEquivalences PointedCGWH.{u, v}).Localization ⥤
        (weakEquivalences PointedCGWH.{u, v}).Localization :=
  DerivedTensorSource.derivedInternalHom Qₚ Rₚ

/-- The SM7 corner input: precomposition by a literal free pointed horn is a trivial fibration
of based mapping objects. -/
example (n : ℕ) (i : Fin (n + 2)) (Z : PointedCGWH.{u, v}) :
    trivialFibrations PointedCGWH.{u, v}
      ((MonoidalClosed.pre
        ((Under.costar CGWH.point.{u, v}).map (CGWH.realizedHornInclusion.{v, u} n i))).app Z) := by
  have h : trivialCofibrations PointedCGWH.{u, v}
      ((Under.costar CGWH.point.{u, v}).map (CGWH.realizedHornInclusion.{v, u} n i)) := by
    apply (Under.costarAdjForget_isQuillenAdjunction CGWH.point.{u, v}).preservesTrivialCofibrations
    rw [← IsWeakFactorizationSystem.llp (W₁ := trivialCofibrations CGWH.{u, v})
      (W₂ := fibrations CGWH.{u, v}), ← CGWH.cofibrantGenerationData.{u, v}.J_rlp]
    exact le_llp_rlp _ _ (CGWH.horn_mem_realizedHornInclusions n i)
  obtain ⟨_, _⟩ := (mem_trivialCofibrations_iff _).1 h
  let _ : IsFibrant Z := PointedCGWH.modelCategory.allObjectsFibrant Z
  exact DerivedTensorSource.pre_trivialFibration _

/-- Its value on the actual objects is the actual based mapping object of the replacements. -/
example (X Y : PointedCGWH.{u, v}) :
    (derivedHom.obj (op ((π).obj X))).obj ((π).obj Y) ≅
      (π).obj ((ihom ((Qₚ).Q.obj X)).obj Y) :=
  DerivedTensorSource.homComparison Qₚ Rₚ X Y

/-- Exact point-set compatibility: at a cofibrant pointed source the derived based mapping object
is the ordinary based mapping object `ihom X Y`. -/
def cofibrantHomIso (X Y : PointedCGWH.{u, v}) [IsCofibrant X] :
    (derivedHom.obj (op ((π).obj X))).obj ((π).obj Y) ≅ (π).obj ((ihom X).obj Y) :=
  let _ : IsFibrant Y := PointedCGWH.modelCategory.allObjectsFibrant Y
  DerivedTensorSource.cofibrantFibrantHomComparison Qₚ
    Rₚ X Y

/-- In particular the derived based mapping object out of the cofibrant smash unit `S⁰`. -/
example (Y : PointedCGWH.{u, v}) :
    (derivedHom.obj (op ((π).obj (𝟙_ PointedCGWH.{u, v})))).obj ((π).obj Y) ≅
      (π).obj ((ihom (𝟙_ PointedCGWH.{u, v})).obj Y) :=
  let _ : IsCofibrant (𝟙_ PointedCGWH.{u, v}) := PointedCGWH.modelCategory.smashUnit_isCofibrant
  cofibrantHomIso _ Y

/-- The comparison is natural in the target, through the actual identity replacement. -/
example (X : PointedCGWH.{u, v}) {Y Y' : PointedCGWH.{u, v}} (g : Y ⟶ Y') :
    (derivedHom.obj (op ((π).obj X))).map ((π).map g) ≫
        (DerivedTensorSource.homComparison Qₚ
          Rₚ X Y').hom =
      (DerivedTensorSource.homComparison Qₚ
          Rₚ X Y).hom ≫
        (π).map ((ihom ((Qₚ).Q.obj X)).map g) :=
  DerivedTensorSource.homComparison_naturality_target _ _ X g

/-- The actual pointed replacement maps are cofibrant trivial fibrations. -/
example (X : PointedCGWH.{u, v}) :
    IsCofibrant ((Qₚ).Q.obj X) ∧
      trivialFibrations PointedCGWH.{u, v} ((Qₚ).q.app X) :=
  ⟨(Qₚ).q_cofibrant X, (Qₚ).q_trivialFibration X⟩

end PointedCGWHDerivedHomClient

end
