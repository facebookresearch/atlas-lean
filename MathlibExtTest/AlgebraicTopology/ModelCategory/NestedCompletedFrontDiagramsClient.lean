/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedCompletedFrontDiagrams

open CategoryTheory Limits HomotopicalAlgebra
open TransfiniteCompositionOfShape.OriginalWithTop (diagram diagram_topMap)
open CellularNestedRawFrontComparison (a smallFront largeFront)
open CellularNestedRawFrontStages (comparisonNat)
open CellularNestedCompletedFrontDiagrams (compare smallCocone largeCocone)
open EffectiveCellularSubcomplexContainment (SupportLE)

universe u v w

noncomputable section
set_option autoImplicit false

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ) (hCell : CellularSource d)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (s t : CellularSubcomplex c) (hst : SupportLE d c s t)
  {D : C} (k : s.endpoint ⟶ D)

local notation "S" => diagram (smallCocone d hCell c s t hst k)
local notation "L" => diagram (largeCocone d hCell c s k)
local notation "A" => compare d hCell c s t hst k
local notation "γ" => comparisonNat d hCell c s t hst k

public theorem nested_completed_front_legs :
    pushout.inl (a d hCell c s t hst) k ≫ (A).app ⊤ =
      t.inclusion ≫ pushout.inl s.inclusion k ∧
    pushout.inr (a d hCell c s t hst) k ≫ (A).app ⊤ = pushout.inr s.inclusion k :=
  ⟨CellularNestedCompletedFrontDiagrams.compare_top_inl d hCell c s t hst k,
    CellularNestedCompletedFrontDiagrams.compare_top_inr d hCell c s t hst k⟩

example (i j : O) (p : i ⟶ j) :
    (S).map (WithTop.coe_mono.functor.map p) ≫ (γ).app j =
      (γ).app i ≫ (L).map (WithTop.coe_mono.functor.map p) :=
  (A).naturality (WithTop.coe_mono.functor.map p)

example (i : O) :
    (S).map (homOfLE (le_top : (i : WithTop O) ≤ ⊤)) ≫ (A).app ⊤ =
      (γ).app i ≫ (largeFront d hCell c s k).incl.app i :=
  ((A).naturality (homOfLE (le_top : (i : WithTop O) ≤ ⊤))).trans
    (congrArg (fun m => (γ).app i ≫ m) (diagram_topMap (largeCocone d hCell c s k) i))

example : (smallFront d hCell c s t hst k).isoBot.inv ≫
      (A).app (⊥ : WithTop O) = (largeFront d hCell c s k).isoBot.inv :=
  CellularNestedCompletedFrontDiagrams.compare_bottom d hCell c s t hst k
