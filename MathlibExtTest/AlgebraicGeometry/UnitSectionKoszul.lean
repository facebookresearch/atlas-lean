/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.UnitSectionKoszul
import MathlibExt.AlgebraicGeometry.SheafTensorSections
import Batteries.Tactic.Lint

/-! # Tests of the unit-coordinate Koszul complex -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace MathlibExtTest.AlgebraicGeometry.UnitSectionKoszul

open CategoryTheory _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries DeligneSymbolModels DeligneCubicalModels
open WantedExt.AlgebraicGeometry.DeligneCubicalModels (unitKoszul)

-- In two slots, inserting the second after the first picks up a minus sign.
example {X : Scheme.{0}} (L : Fin 2 → X.Modules) (hL : ∀ i, IsLineBundle (L i))
    (h : L 1 = structureModule X) :
    let K := unitKoszul 2 L (hL := hL) 1 h
    K.toKoszulSubsetTerms.block {0} (insert 1 {0}) = -K.insertion {0} 1 (by decide) := by
  dsimp only
  have H := (unitKoszul 2 L hL 1 h).differential_insert {0} 1 (by decide)
  have hs : (({0} : Finset (Fin 2)).filter (· < (1 : Fin 2))).card = 1 := by decide
  simpa only [hs, pow_one, neg_one_zsmul] using H

-- A non-distinguished singleton receives the zero section on every open, even
-- when no nonzero section of its line bundle has been chosen.
example {X : Scheme.{0}} (L : Fin 2 → X.Modules) (hL : ∀ i, IsLineBundle (L i))
    (h : L 0 = structureModule X) (U : X.Opens) (e : ∀ i, Γ(L i, U)) :
    ((unitKoszul 2 L hL 0 h).insertion ∅ 1 (by simp)).app U (subsetSection L U e ∅) = 0 := by
  rw [(unitKoszul 2 L hL 0 h).insertion_normalized ∅ 1 (by simp) U e]
  let v (i : Fin 2) : Γ(L i, U) := if i = 1 then
    (L i).val.map (homOfLE (le_top : U ≤ ⊤)).op (unitSections L 0 h i) else e i
  have hz : unitSections L 0 h 1 = 0 := by simp [unitSections]
  have hv : v 1 = 0 :=
    (congrArg (fun x : Γ(L 1, ⊤) ↦ (L 1).val.map (homOfLE (le_top : U ≤ ⊤)).op x) hz).trans
      ((L 1).val.map (homOfLE (le_top : U ≤ ⊤)).op).hom.map_zero
  have H (xs : List (Fin 2)) (hs : xs = [1]) : sectionTensor L U v xs = 0 := by
    subst xs
    let f := fun x : Γ(L 1, U) ↦
      MetrizedFibrePowerModels.tensorSectionAt (L 1) (structureModule X) U x (1 : Γ(X, U))
    exact (congrArg f hv).trans
      (SheafTensorSections.tensorSection_zero_left X (L 1) (structureModule X) U (1 : Γ(X, U)))
  exact H _ (by simp)

-- For a single slot, there are no edges out of the upper vertex, including a loop.
example (X : Scheme.{0}) :
    let K := unitKoszul 1 (fun _ ↦ structureModule X) (fun _ ↦ isLineBundle_structureModule X) 0 rfl
    K.toKoszulSubsetTerms.block {0} {0} = 0 := by
  dsimp only
  apply FullSectionKoszul.differential_other
  intro j hj
  exact (hj (by simp [Subsingleton.elim j (0 : Fin 1)])).elim

end MathlibExtTest.AlgebraicGeometry.UnitSectionKoszul

#print axioms WantedExt.AlgebraicGeometry.DeligneCubicalModels.unitKoszul
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.UnitSectionKoszul
