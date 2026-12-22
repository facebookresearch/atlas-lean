/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AugmentedWeilAlgebra.FiniteLimits
import Mathlib.Algebra.Algebra.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
The augmented terminal map retains the scalar coordinate of a dual number. The comparison
to the ordinary terminal algebra identifies two such scalars, so it has no left inverse.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AugmentedWeilAlgebra

namespace AugmentedWeilTerminalComparisonTest

private abbrev AW := AugmentedWeilAlgebra.{0} ℚ
private abbrev F : AW ⥤ CommAlgCat.{0} ℚ := forgetToCommAlgCat
private abbrev W : AW := finiteSquareZero ℚ 1
private abbrev identify := terminalIsoIsTerminal (scalarCoefficientIsTerminal.{0} ℚ)
private abbrev comparison := terminalComparison F

private def input (q : ℚ) : W.carrier := ULift.up (q, fun _ ↦ 5)

private abbrev inTerminal (q : ℚ) : (F.obj (⊤_ AW) : Type) :=
  (F.map (terminal.from W)).hom (input q)

private theorem retained (q : ℚ) : ((F.map identify.hom).hom (inTerminal q)).down = q := by
  have h : terminal.from W ≫ identify.hom = toScalarCoefficient ℚ W :=
    (scalarCoefficientIsTerminal.{0} ℚ).hom_ext _ _
  change ((F.map (terminal.from W) ≫ F.map identify.hom).hom (input q)).down = q
  rw [← Functor.map_comp, h]
  rfl

/-- The same independent inputs are distinguished by the original augmented terminal map. -/
example : ((F.map identify.hom).hom (inTerminal 0)).down = 0 ∧
    ((F.map identify.hom).hom (inTerminal 1)).down = 1 :=
  ⟨retained 0, retained 1⟩

private theorem different : inTerminal 0 ≠ inTerminal 1 := by
  intro h
  exact (zero_ne_one : (0 : ℚ) ≠ 1) ((retained 0).symm.trans
    ((congrArg (fun x ↦ ((F.map identify.hom).hom x).down) h).trans (retained 1)))

private abbrev oneElementAlgebra := CommAlgCat.of ℚ PUnit
private def uniquePoint (X : CommAlgCat ℚ) : X ⟶ oneElementAlgebra :=
  CommAlgCat.ofHom
    { toFun := fun _ ↦ PUnit.unit
      map_zero' := Subsingleton.elim _ _
      map_one' := Subsingleton.elim _ _
      map_add' _ _ := Subsingleton.elim _ _
      map_mul' _ _ := Subsingleton.elim _ _
      commutes' _ := Subsingleton.elim _ _ }

private def oneElementIsTerminal : IsTerminal oneElementAlgebra :=
  IsTerminal.ofUniqueHom uniquePoint fun _ _ ↦
    CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ Subsingleton.elim _ _)

private abbrev ordinaryIso := terminalIsoIsTerminal oneElementIsTerminal

private theorem same : comparison.hom (inTerminal 0) = comparison.hom (inTerminal 1) := by
  have h : (ordinaryIso.hom.hom : (⊤_ CommAlgCat ℚ) → PUnit)
      (comparison.hom (inTerminal 0)) = ordinaryIso.hom.hom (comparison.hom (inTerminal 1)) :=
    Subsingleton.elim _ _
  have hinv (a : ⊤_ CommAlgCat ℚ) : ordinaryIso.inv.hom (ordinaryIso.hom.hom a) = a :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ordinaryIso.hom_inv_id) a
  exact (hinv _).symm.trans ((congrArg ordinaryIso.inv.hom h).trans (hinv _))

/-- The literal comparison, unlike the augmented terminal map, identifies these two inputs. -/
example : ¬ Function.Injective comparison.hom := fun h ↦ different (h same)

example (g : (⊤_ CommAlgCat ℚ) ⟶ F.obj (⊤_ AW)) : comparison ≫ g ≠ 𝟙 _ := by
  intro h
  have retract (x : F.obj (⊤_ AW)) : g.hom (comparison.hom x) = x :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) x
  exact different ((retract _).symm.trans ((congrArg g.hom same).trans (retract _)))

end AugmentedWeilTerminalComparisonTest
