/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AffineExponentColumns

open AffineExponentProduct

variable {G : Type*} [CommGroup G]

private def two : Finset Bool := {false, true}
private def rowBase (a b : G) (r : Bool) : G := if r then b else a
private def offset (r : Bool) : Int := if r then -2 else 3
private def coeff : Bool → Bool → Int
  | false, false => 1
  | false, true => 2
  | true, false => -1
  | true, true => 3

-- Both variables occur in both rows, with a signed coefficient and a separate offset.
example (a b : G) (x y : Int) :
    affineExponentEval two two (rowBase a b) offset coeff (fun v => if v then y else x) =
      (a ^ (3 : Int) * b ^ (-2 : Int)) *
        ((a * b⁻¹) ^ x * (a ^ (2 : Int) * b ^ (3 : Int)) ^ y) := by
  rw [affineExponentEval_eq_columns]
  simp [two, exponentOffset, exponentColumn, rowBase, offset, coeff]

-- The equation target is shifted by the inverse of the whole offset, not by a column factor.
example (a b target : G) (x y : Int) :
    affineExponentEval two two (rowBase a b) offset coeff (fun v => if v then y else x) = target ↔
      (a * b⁻¹) ^ x * (a ^ (2 : Int) * b ^ (3 : Int)) ^ y =
        (a ^ (3 : Int) * b ^ (-2 : Int))⁻¹ * target := by
  rw [affineExponentEval_eq_target_iff]
  simp [two, exponentOffset, exponentColumn, rowBase, offset, coeff]

-- Equal and opposite powers cancel the only grouped base, so changes to its variable disappear.
example (a : G) (x y : Unit → Int) :
    affineExponentEval two {()} (fun _ => a) offset (fun r _ => if r then -1 else 1) x =
      affineExponentEval two {()} (fun _ => a) offset (fun r _ => if r then -1 else 1) y := by
  apply affineExponentEval_congr_on_nontrivial_columns
  intro v _ nontrivial
  exact False.elim (nontrivial (by simp [two, exponentColumn]))
