/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.RelativeFundamentalCosets
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Tactic

/-! # Tests of the moving-endpoint classification and the side of the cosets -/

noncomputable section

open Metric Set ContinuousMap RelativeHomotopy RelativeHomotopy.OneDisk
open scoped unitInterval

namespace RelativeCosetTest

variable (s : {z : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 // ‖z.val‖ = 1})

-- The path along the whole interval, marked at its right end, cannot come from
-- any based loop if the subspace is just the two ends.
example : let A : Set I := {0,1}
    let a : A := ⟨0, by simp [A]⟩
    let x : A := ⟨1, by simp [A]⟩
    ofPath s x (a := a) Path.id ∉ range (ofLoop s x) := by
  intro A a x h
  obtain ⟨u⟩ := (Quotient.exact ((startComponent_ofPath s x (a := a) Path.id).symm.trans
    ((mem_range_iff s x _).mp h)) : Joined a x)
  have : Finite A := (inferInstance : Finite ({0,1} : Set I))
  have hc := isPreconnected_range u.continuous
  have eq : a = x := hc.subsingleton ⟨0,u.source⟩ ⟨1,u.target⟩
  exact zero_ne_one (congrArg Subtype.val eq : (0 : I) = 1)

-- With only the circle basepoint allowed to move, lift winding distinguishes every
-- integer, including negative turns, after passing to relative one-disk classes.
example (m n : ℤ) : let A : Set UnitAddCircle := {0}
    let x : A := ⟨0,rfl⟩
    ofPath s x (a := x) (AddCircle.zsmulLoop 1 0 m) =
      ofPath s x (a := x) (AddCircle.zsmulLoop 1 0 n) ↔ m = n := by
  intro A x; constructor
  · intro eq
    let g (k : ℤ) : FundamentalGroup UnitAddCircle x.val :=
      FundamentalGroup.fromPath (.mk (AddCircle.zsmulLoop 1 0 k))
    have rel : ofLoop s x (g m) = ofLoop s x (g n) := by
      simpa only [g, ofLoop_mk] using eq
    obtain ⟨u,hu⟩ := (ofLoop_eq_iff s x _ _).mp rel
    have : Unique A := inferInstanceAs (Unique ({0} : Set UnitAddCircle))
    have uu : u = 1 := Subsingleton.elim ..
    rw [uu, map_one] at hu
    have e : g m = g n := inv_mul_eq_one.mp hu.symm
    have t := congrArg AddCircle.windingNumber e
    exact (AddCircle.windingNumber_zsmulLoop (p := 1) 0 m).symm.trans
      (t.trans (AddCircle.windingNumber_zsmulLoop (p := 1) 0 n))
  · rintro rfl; rfl

-- A loop in A can be inserted first (right multiplication in the Lean group).
-- Inserting it last is different if the conjugated loop is outside the image.
example {X : Type*} [TopologicalSpace X] {A : Set X} (x : A)
    (g h : FundamentalGroup X x.val) (hh : h ∈ (FundamentalGroup.map (.subtypeVal A) x).range)
    (hc : g⁻¹ * h * g ∉ (FundamentalGroup.map (.subtypeVal A) x).range) :
    ofLoop s x (g * h) = ofLoop s x g ∧ ofLoop s x (h * g) ≠ ofLoop s x g := by
  constructor
  · symm; exact (ofLoop_eq_iff s x _ _).mpr (by simpa only [inv_mul_cancel_left] using hh)
  · intro e; exact hc (by simpa only [mul_assoc] using (ofLoop_eq_iff s x _ _).mp e.symm)

-- Concrete algebra-side probe: the two permutations differ on the image of the marked
-- letter only when the stabilizer element acts last. This checks the quotient convention,
-- not a claim that these permutations are the fundamental group of a particular space.
example : let H := MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)
    let g := Equiv.swap (0 : Fin 3) 1
    let h := Equiv.swap (1 : Fin 3) 2
    (QuotientGroup.mk (s := H) (g * h) = QuotientGroup.mk g) ∧
      (QuotientGroup.mk (s := H) (h * g) ≠ QuotientGroup.mk g) := by
  intro H g h
  constructor
  · symm; apply QuotientGroup.eq.mpr; rw [inv_mul_cancel_left]
    change h (0 : Fin 3) = 0; decide
  · intro e; have bad := QuotientGroup.eq.mp e.symm
    change (g⁻¹ * (h * g)) (0 : Fin 3) = 0 at bad
    exact (by decide : (Equiv.swap (0 : Fin 3) 1)⁻¹
      ((Equiv.swap (1 : Fin 3) 2) ((Equiv.swap (0 : Fin 3) 1) 0)) ≠ 0) bad

end RelativeCosetTest
