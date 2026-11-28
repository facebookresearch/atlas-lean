/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Action.DiscreteCoinductionNativeAcyclicity
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum

/-!
# Diagonal coinduction multiplication with lifted integer coefficients

The group C₂ lies in universe zero, and its discrete coefficient group ULift ℤ lies in
universe one. A nested coinduced function has matrix values 2,5,7,11. The monad multiplication
has diagonal values 2 and 11, with distinct off-diagonal values 5 and 7. Its image is nonzero.
The native positive-cohomology theorems then apply to this actual nonzero coinduced object
and to its positive monad powers.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.DiscreteAbelianAction
noncomputable section
set_option autoImplicit false

namespace DiscreteCoinductionMonadLiftedIntegerTests

private abbrev G := Multiplicative (ZMod 2)
private instance : TopologicalSpace G := ⊥
private instance : DiscreteTopology G := ⟨rfl⟩
private abbrev Z := ULift.{1} ℤ
private instance : TopologicalSpace Z := ⊥
private instance : DiscreteTopology Z := ⟨rfl⟩
private abbrev A : DiscreteAbelianAction.{0, 1} G :=
  trivialObject G (AddCommGrpCat.of Z)
private abbrev F : DiscreteAbelianAction.{0, 1} G ⥤ DiscreteAbelianAction.{0, 1} G :=
  coind.{0, 1} (G := G)
private abbrev B := F.obj A
private def s : G := Multiplicative.ofAdd (1 : ZMod 2)
private lemma s_ne_one : s ≠ 1 := by decide

private def value (g h : G) : ℤ :=
  if g = 1 then (if h = 1 then 2 else 5) else (if h = 1 then 7 else 11)
private def row (g : G) : underlying B :=
  ⟨fun h => (ULift.up (value g h) : Z), continuous_of_discreteTopology⟩
private def matrix : underlying (F.obj B) := ⟨row, continuous_of_discreteTopology⟩
private abbrev multiplied : underlying B :=
  homToAdd ((coindMonad.{0, 1} G).μ.app A) matrix
private abbrev unitThree : underlying B :=
  homToAdd ((coindMonad.{0, 1} G).η.app A) (ULift.up (3 : ℤ) : Z)

example : coindFunction A unitThree s = (ULift.up (3 : ℤ) : Z) :=
  coindMonad_unit_apply.{0, 1} G A (ULift.up (3 : ℤ) : Z) s

example : coindFunction A (coindFunction B matrix 1) s = (ULift.up (5 : ℤ) : Z) := by
  change (ULift.up (value 1 s) : Z) = ULift.up (5 : ℤ)
  simp only [value, ite_eq_right s_ne_one, ite_true]

example : coindFunction A (coindFunction B matrix s) 1 = (ULift.up (7 : ℤ) : Z) := by
  change (ULift.up (value s 1) : Z) = ULift.up (7 : ℤ)
  simp only [value, ite_eq_right s_ne_one, ite_true]

example : coindFunction A multiplied 1 = (ULift.up (2 : ℤ) : Z) := by
  rw [coindMonad_mul_apply.{0, 1} G A matrix 1]
  change (ULift.up (value 1 1) : Z) = ULift.up (2 : ℤ)
  simp only [value, ite_true]

private lemma diagonal_s : coindFunction A multiplied s = (ULift.up (11 : ℤ) : Z) := by
  rw [coindMonad_mul_apply.{0, 1} G A matrix s]
  change (ULift.up (value s s) : Z) = ULift.up (11 : ℤ)
  simp only [value, ite_eq_right s_ne_one]

example : coindFunction A multiplied s = (ULift.up (11 : ℤ) : Z) := diagonal_s

example : multiplied ≠ 0 := by
  intro h
  have he := congrArg (fun z : underlying B => coindFunction A z s) h
  rw [diagonal_s, coindFunction_zero] at he
  have hn := congrArg ULift.down he
  exact (by norm_num : (11 : ℤ) ≠ 0) hn

example : IsZero (continuousCohomology.{0, 0, 1} 3 (toTopRep.obj B)) :=
  coind_native_isZero_succ.{0, 1} G A 2

example : IsZero (continuousCohomology.{0, 0, 1} 4
    (toTopRep.obj ((Monad.monadPow (coindMonad.{0, 1} G) 3).obj A))) :=
  coindPower_native_isZero_succ.{0, 1} G A 2 3

end DiscreteCoinductionMonadLiftedIntegerTests
