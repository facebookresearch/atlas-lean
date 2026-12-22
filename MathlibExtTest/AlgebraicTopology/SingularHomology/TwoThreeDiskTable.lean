/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.TwoThreeDiskTable

/-! # Ordinary-import checks for the disk subcomplexes and quotient maps -/

noncomputable section
open Set Metric Topology Function CategoryTheory CategoryTheory.Limits ZeroObject AlgebraicTopology
open DiskFamily DiskFamily.Glued TwoThreeDisks
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "S" => sphere (0 : V) 1
local notation "D" => closedBall (0 : V) 1
local notation "Z" => AddCommGrpCat.of ℤ
local notation "H" => singularHomologyℤFunctor

variable (a : Attaching) (t : Selection)
local notation "Full" => Glued (a.family Selection.both)
local notation "HZ" => singularHomologyℤ

example {J Y : Type} [TopologicalSpace Y] (f : J → C(S, Y)) :
    IsPushout (edgeMap f) (rims J) (TopCat.ofHom (⟨base, continuous_base f⟩ : C(Y, Glued f)))
      (diskMap f) := Glued.isPushout f

section PushoutMaps

variable {J Y : Type} [TopologicalSpace Y] (f : J → C(S, Y))

example (j : J) (u : S) : edgeMap f ⟨j, u⟩ = f j u := edgeMap_apply f j u
example (j : J) (u : S) : rims J ⟨j, u⟩ = ⟨j, boundary u⟩ := rims_apply j u
example (j : J) (z : D) : diskMap f ⟨j, z⟩ = param f j z := diskMap_apply f j z

end PushoutMaps

example (A : Set Full) : a.CellUnion A ↔ IsClosed A ∧
    (∀ x y : S, x ≠ Attaching.vertex → y ≠ Attaching.vertex → (base x ∈ A ↔ base y ∈ A)) ∧
    ∀ i : Selection.both.Slot, ∀ u v : ball (0 : V) 1, inside i u ∈ A ↔ inside i v ∈ A :=
  a.cellUnion_iff A

example (v : C(S, S)) : nativeDegree v = sphereIntegerDegree
    (TopCat.ofHom (X := TopCat.sphere.{0} 1) (Y := TopCat.sphere.{0} 1)
      ⟨fun z ↦ ULift.up (v z.down),
        continuous_uliftUp.comp (v.continuous.comp continuous_uliftDown)⟩) := nativeDegree_eq v
example (j : t.Slot) (x : S) : param (a.family t) j (boundary x) = base (a.attach j.val x) :=
  param_boundary _ _ _
example (j : t.Slot) (z : D) : a.inclusion t (param (a.family t) j z) =
    param (a.family .both) (Attaching.allSlot j.val) z := a.inclusion_param t j z
example : IsClosedEmbedding (a.inclusion t) := a.isClosedEmbedding_inclusion t
example (p : Part) : a.CellUnion (a.carrier p) := a.carrier_is_subcomplex p
example (A : Set Full) (hA : a.CellUnion A) : ∃ p : Part, A = a.carrier p := a.classify hA
example (x : Selection.both.Slot →₀ ℤ) :
    Selection.both.weight x = 2 * x ⟨false, rfl⟩ + 3 * x ⟨true, rfl⟩ := Selection.weight_apply _ x
example (n : ℤ) : (Selection.relationZ.symm n).val (Attaching.allSlot false) = 3 * n := by
  rw [Selection.relation_marked]; rfl
example (n : ℤ) : (Selection.relationZ.symm n).val (Attaching.allSlot true) = -2 * n := by
  rw [Selection.relation_marked]; rfl
example (x : t.Slot →₀ ℤ) : circleOrientation.hom (attachingRow (a.family t) x) = t.weight x :=
  a.row_read t x
example : HZ 2 (TopCat.of Full) ≅ Z := a.secondIso
example (n : ℤ) : topCoordinates (a.family .both) (a.secondIso.inv n) =
    Selection.both.vector (3 * n) (-2 * n) := a.marked_top n
example (n : ℕ) : HZ n (TopCat.of (a.carrier .empty)) ≅ 0 := a.subcomplexHomology .empty n
example : HZ 0 (TopCat.of (a.carrier .vertex)) ≅ Z := a.subcomplexHomology .vertex 0
example : HZ 1 (TopCat.of (a.carrier (.family .neither))) ≅ Z := a.subcomplexHomology _ 1
example : HZ 1 (TopCat.of (a.carrier (.family .two))) ≅ AddCommGrpCat.of (ZMod 2) :=
  a.subcomplexHomology _ 1
example : HZ 1 (TopCat.of (a.carrier (.family .three))) ≅ AddCommGrpCat.of (ZMod 3) :=
  a.subcomplexHomology _ 1
example : HZ 1 (TopCat.of (a.carrier (.family .both))) ≅ 0 := a.subcomplexHomology _ 1
example : HZ 2 (TopCat.of (a.carrier (.family .both))) ≅ Z := a.subcomplexHomology _ 2
example (n : ℕ) : HZ (n + 3) (TopCat.of (a.carrier (.family t))) ≅ 0 := a.subcomplexHomology _ _

local notation "QSpace" p => TopCat.of (Quotient (pin (a.carrier p)))
example : HZ 2 (QSpace Part.empty) ≅ Z := a.quotientHomology .empty 2
example : HZ 2 (QSpace Part.vertex) ≅ Z := a.quotientHomology .vertex 2
example : HZ 2 (QSpace (Part.family .neither)) ≅ AddCommGrpCat.of (ℤ × ℤ) :=
  a.quotientHomology _ 2
example : HZ 2 (QSpace (Part.family .two)) ≅ Z := a.quotientHomology _ 2
example : HZ 2 (QSpace (Part.family .three)) ≅ Z := a.quotientHomology _ 2
example : HZ 2 (QSpace (Part.family .both)) ≅ 0 := a.quotientHomology _ 2
example (n : ℕ) : HZ (n + 3) (QSpace (Part.family t)) ≅ 0 := a.quotientHomology _ _
example : HZ 0 (QSpace (Part.family .both)) ≅ Z := a.quotientHomology _ 0
example : HZ 1 (QSpace (Part.family t)) ≅ 0 := a.quotientHomology _ 1

example : (a.quotientTop .two).hom ((H 2).map (TopCat.ofHom
    ⟨Quotient.mk (pin (range (a.inclusion .two))), continuous_quotient_mk'⟩) (a.secondIso.inv 1))
    ⟨true, rfl⟩ = -2 := by simpa using a.quotient_marked .two 1 ⟨true, rfl⟩
example : (a.quotientTop .three).hom ((H 2).map (TopCat.ofHom
    ⟨Quotient.mk (pin (range (a.inclusion .three))), continuous_quotient_mk'⟩) (a.secondIso.inv 1))
    ⟨false, rfl⟩ = 3 := by simpa using a.quotient_marked .three 1 ⟨false, rfl⟩
