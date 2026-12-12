/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.LatticeFolding.StrongSamplingSet

/-!
# Strong sampling set tests

In the degree-two ring over `ZMod 5`, `0` and `1` differ by units, but `X - 2` is a nonzero
nonunit: evaluation at `2` sends it to zero, and evaluation at `3` sends it to one.
-/

open AdjoinRoot Polynomial Cslib.Crypto.Protocols.LatticeFolding

noncomputable section

private instance : Fact (1 < (5 : ℕ)) := ⟨by decide⟩

private abbrev f : (ZMod 5)[X] := X ^ 2 + 1

private def evalTwo : AdjoinRoot f →+* ZMod 5 :=
  AdjoinRoot.lift (RingHom.id _) 2 (by
    simp only [f, eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
    decide)

private def evalThree : AdjoinRoot f →+* ZMod 5 :=
  AdjoinRoot.lift (RingHom.id _) 3 (by
    simp only [f, eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
    decide)

example : IsStrongSamplingSet (q := 5) (j := 1) (∅ : Finset (AdjoinRoot f)) := by
  rw [isStrongSamplingSet_iff]
  simp

example (c : AdjoinRoot f) : IsStrongSamplingSet (q := 5) (j := 1) {c} := by
  rw [isStrongSamplingSet_iff]
  simp

open Classical in
example : IsStrongSamplingSet (q := 5) (j := 1) ({0, 1} : Finset (AdjoinRoot f)) := by
  apply isStrongSamplingSet_iff.mpr
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · simpa only [zero_sub] using (isUnit_one.neg : IsUnit (-(1 : AdjoinRoot f)))
  · simpa only [sub_zero] using (isUnit_one : IsUnit (1 : AdjoinRoot f))
  · exact (hab rfl).elim

open Classical in
example : ¬ IsStrongSamplingSet (q := 5) (j := 1) {root f - 2, 0} := by
  intro hs
  have hn : root f - 2 ≠ 0 := by
    intro h
    have e := congrArg evalThree h
    rw [map_sub, map_ofNat, map_zero] at e
    simp only [evalThree, lift_root] at e
    exact (by decide : (3 : ZMod 5) - 2 ≠ 0) e
  have hu := isStrongSamplingSet_iff.mp hs (root f - 2) (by simp) 0 (by simp) hn
  have h := hu.map evalTwo
  rw [sub_zero, map_sub, map_ofNat] at h
  have hroot : evalTwo (root f) = 2 := by simp [evalTwo]
  rw [hroot, sub_self] at h
  exact not_isUnit_zero h
