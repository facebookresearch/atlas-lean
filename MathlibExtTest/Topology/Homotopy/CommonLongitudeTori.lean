/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.CommonLongitudeTori.Pushout
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.Tactic

/-! # Tests for marked loops in the two glued tori -/

noncomputable section
open CategoryTheory Limits FundamentalGroup CommonLongitude
namespace CommonLongitudeTest

private def turn (n : ℤ) := Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop (1 : ℝ) 0 n)
private def slope (m n : ℤ) : FundamentalGroup (UnitAddCircle × UnitAddCircle) (0, 0) :=
  .of (Path.Homotopic.prod (turn m) (turn n))
private def loop (k : Bool) (m n : ℤ) :=
  FundamentalGroup.mapOfEq (torusMap k) (torusMap_zero k) (slope m n)

private lemma winding (a : ℤ) : AddCircle.windingNumber (fromPath (turn a)) = a :=
  AddCircle.windingNumber_zsmulLoop 0 a

private lemma read_slope (k : Bool) (m n : ℤ) :
    coordinates (loop k m n) = (Multiplicative.ofAdd m, FreeGroup.of k ^ n) := by
  rw [loop, coordinates_torusMap]
  have a : FundamentalGroup.map (.fst : C(UnitAddCircle × UnitAddCircle, UnitAddCircle))
      (0, 0) (slope m n) = fromPath (turn m) := by rfl
  have b : FundamentalGroup.map (.snd : C(UnitAddCircle × UnitAddCircle, UnitAddCircle))
      (0, 0) (slope m n) = fromPath (turn n) := by rfl
  apply Prod.ext
  · change Multiplicative.ofAdd (AddCircle.windingNumber _) = _
    rw [a, winding]
  · change FreeGroup.of k ^ AddCircle.windingNumber _ = _; rw [b]
    exact congrArg (fun n : ℤ => FreeGroup.of k ^ n) (winding n)

-- A negative longitude can be carried through the seam without changing its class.
-- The two nontrivial meridian factors, unlike their images in homology, retain word order.
example : loop false (-3) 0 = loop true (-3) 0 ∧
    loop false 2 1 * loop true (-2) 1 ≠ loop true (-2) 1 * loop false 2 1 := by
  constructor
  · apply coordinates.injective; simp [read_slope]
  · intro e
    have eq := congrArg (fun x => (coordinates x).2) e
    simp only [map_mul, Prod.snd_mul, read_slope, zpow_one] at eq
    have h := FreeGroup.commute_of_iff.mp
      (show Commute (FreeGroup.of false) (FreeGroup.of true) from eq)
    have v := FreeGroup.mem_zpowers_of_iff.mp h (true,true) (by simp)
    exact Bool.noConfusion v

-- The opposite longitude windings cancel, leaving the ordered word of meridian powers.
example : coordinates (loop false 3 (-2) * loop true (-3) 2) =
    (1, FreeGroup.of false ^ (-2 : ℤ) * FreeGroup.of true ^ (2 : ℤ)) := by
  rw [map_mul, read_slope, read_slope]; rfl

end CommonLongitudeTest
