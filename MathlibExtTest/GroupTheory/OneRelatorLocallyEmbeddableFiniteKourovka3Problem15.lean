/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OneRelatorLocallyEmbeddableFiniteKourovka3Problem15
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.ZMod.Basic

open MathlibExt.GroupTheory.OneRelatorLocallyEmbeddableFiniteKourovka3Problem15Wanted

-- The identity embeds each finite multiplication table of a finite cyclic group.
example : IsLocallyEmbeddableIntoFinite (Multiplicative (ZMod 5)) := by
  refine isLocallyEmbeddableIntoFinite_iff_mul_eq.mpr fun _ ↦
    ⟨Multiplicative (ZMod 5), inferInstance, inferInstance, id, Set.injOn_id _, ?_⟩
  intro x _ y _ z _
  rfl

-- Reduction modulo a large enough integer reflects products on any finite subset of ℤ.
-- This would not work if local embeddability required a globally injective map.
example : IsLocallyEmbeddableIntoFinite (Multiplicative ℤ) := by
  classical
  apply isLocallyEmbeddableIntoFinite_iff_mul_eq.mpr
  intro M
  let B := M.sup fun x ↦ x.toAdd.natAbs
  let n := 3 * B + 1
  have : NeZero n := ⟨by dsimp [n]; omega⟩
  let f (x : Multiplicative ℤ) : Multiplicative (ZMod n) :=
    Multiplicative.ofAdd (x.toAdd : ZMod n)
  have bound (x : Multiplicative ℤ) (hx : x ∈ M) : x.toAdd.natAbs ≤ B := Finset.le_sup hx
  have diff_bound (a b : ℤ) : (b - a).natAbs ≤ b.natAbs + a.natAbs := by
    simpa only [sub_eq_add_neg, Int.natAbs_neg] using Int.natAbs_add_le b (-a)
  have separate (a b : ℤ) (hbound : (b - a).natAbs ≤ 3 * B)
      (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).mp h
    by_contra hn
    have hle : n ≤ (b - a).natAbs := by
      simpa using Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr (Ne.symm hn))
    dsimp [n] at hle
    omega
  refine ⟨Multiplicative (ZMod n), inferInstance, inferInstance, f, ?_, ?_⟩
  · intro x hx y hy he
    change x.toAdd = y.toAdd
    have hx' := bound x hx
    have hy' := bound y hy
    have hdiff := diff_bound x.toAdd y.toAdd
    exact separate _ _ (by omega) (congrArg Multiplicative.toAdd he)
  · intro x hx y hy z hz
    change (x.toAdd : ZMod n) + (y.toAdd : ZMod n) = (z.toAdd : ZMod n) ↔
      x.toAdd + y.toAdd = z.toAdd
    rw [← Int.cast_add]
    have hx' := bound x hx
    have hy' := bound y hy
    have hz' := bound z hz
    have hsum := Int.natAbs_add_le x.toAdd y.toAdd
    have hdiff := diff_bound (x.toAdd + y.toAdd) z.toAdd
    exact ⟨separate _ _ (by omega), congrArg (fun i : ℤ ↦ (i : ZMod n))⟩

-- Compute both sides of the relator and both conjugate products at 2 in a finite model.
example :
    let a : Equiv.Perm (ZMod 5) := ⟨fun x ↦ -x, fun x ↦ -x,
      fun x ↦ neg_neg x, fun x ↦ neg_neg x⟩
    let b := Equiv.addRight (1 : ZMod 5)
    let c := a * b * a⁻¹
    (a * b ^ 2) 2 = 1 ∧ (b ^ 3 * a) 2 = 1 ∧ (c * b) 2 = 2 ∧ (b * c) 2 = 2 := by
  decide

-- Exercise the exported refutation without asking typeclass search to unfold the group alias.
example := bs23_not_locally_embeddable

example : ¬ oneRelatorGroupsLocallyEmbeddable :=
  oneRelatorGroupsLocallyEmbeddable_refuted
