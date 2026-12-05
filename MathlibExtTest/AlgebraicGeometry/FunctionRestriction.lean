/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.CriticalFunctionSheafModels
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Tests for restriction of regular functions over a field

Pullback composes in the reverse order on sections, commutes with restriction to smaller opens,
and evaluates the coordinate on the affine line at the chosen rational point.
-/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Polynomial
open MathlibExt.AlgebraicGeometry.CriticalFunctionSheafModels
open WantedExt.AlgebraicGeometry.CriticalFunctionSheafModelsWanted

noncomputable section

example {k : Type} [Field k] {X Y Z : Over (Spec (.of k))}
    (f : Y ⟶ X) (g : Z ⟶ Y) (U : X.left.Opens) (a : Γ(X.left, U)) :
    ((nativeFunctionRestriction k X Z (g ≫ f)).map.hom.app (op U)).hom a =
      ((nativeFunctionRestriction k Y Z g).map.hom.app (op (f.left ⁻¹ᵁ U))).hom
        (((nativeFunctionRestriction k X Y f).map.hom.app (op U)).hom a) := by
  simp only [FunctionRestriction.normalized]
  rfl

example {k : Type} [Field k] {X Y : Over (Spec (.of k))} (f : Y ⟶ X)
    {U V : X.left.Opens} (h : V ≤ U) (a : Γ(X.left, U)) :
    ((nativeFunctionRestriction k X Y f).map.hom.app (op V)).hom
        (X.left.presheaf.map (homOfLE h).op a) =
      Y.left.presheaf.map ((Opens.map f.left.base).map (homOfLE h)).op
        (((nativeFunctionRestriction k X Y f).map.hom.app (op U)).hom a) := by
  simp only [FunctionRestriction.normalized]
  exact ConcreteCategory.congr_hom (f.left.naturality (homOfLE h).op) a

private abbrev affineLine : Over (Spec (.of ℚ)) := Over.mk (Spec.algebraMap ℚ ℚ[X])

private abbrev point : Over (Spec (.of ℚ)) := Over.mk (𝟙 _)

private def evalPoint (r : ℚ) : point ⟶ affineLine :=
  Over.homMk (Spec.map (CommRingCat.ofHom (evalRingHom r))) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact eval_C)

example (r : ℚ) :
    (Scheme.ΓSpecIso (.of ℚ)).hom
      (((nativeFunctionRestriction ℚ affineLine point (evalPoint r)).map.hom.app (op ⊤)).hom
        ((Scheme.ΓSpecIso (.of ℚ[X])).inv X)) = r := by
  rw [FunctionRestriction.normalized]
  change (Scheme.ΓSpecIso (.of ℚ)).hom
    ((Spec.map (CommRingCat.ofHom (evalRingHom r))).appTop ((Scheme.ΓSpecIso _).inv X)) = r
  rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply,
    Iso.inv_hom_id_apply]
  exact eval_X
