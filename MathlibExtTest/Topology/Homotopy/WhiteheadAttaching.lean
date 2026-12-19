/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.WhiteheadAttaching
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-! # Strict torus extensions with homotopy units and signed circle coordinates -/

open OnePoint Whitehead ContinuousMap
open scoped OnePoint unitInterval
noncomputable section
namespace WhiteheadTest

private abbrev T := AddCircle (1 : ℝ)
private abbrev Z := ℝ × T

-- On the cylinder, double the real input in each slot of the multiplication.
-- Neither unit law is a strict identity, but scaling back fixes the basepoint.
private def twice : C(Z, Z) := ⟨fun z ↦ (2 * z.1, z.2), by fun_prop⟩
private def shrink : twice.HomotopyRel (.id Z) {(0 : Z)} where
  toFun p := ((2 - p.1.val) * p.2.1, p.2.2)
  continuous_toFun := by fun_prop
  map_zero_left x := by apply Prod.ext <;> simp [twice]
  map_one_left x := by apply Prod.ext <;> norm_num
  prop' _ x hx := by obtain rfl : x = (0 : Z) := hx; simp [twice]
private def m : C(Z × Z, Z) := ⟨fun z ↦ (2 * (z.1.1 + z.2.1), z.1.2 + z.2.2), by fun_prop⟩
private local instance cylinderHSpace : HSpace Z where
  e := 0
  hmul := m
  hmul_e_e := by simp [m]
  hmulE := shrink.cast (by ext z <;> simp [twice, m]) rfl
  eHmul := shrink.cast (by ext z <;> simp [twice, m]) rfl

-- The real coordinate reaches 1 at the midpoint. The two circle windings are 3 and -2.
private def turn (n : ℤ) : Path (0 : Z) 0 where
  toFun t := (4 * t.val * (1 - t.val), AddCircle.zsmulLoop 1 0 n t)
  continuous_toFun := by apply Continuous.prodMk <;> fun_prop
  source' := by simp
  target' := by simp
private def f := ofLoop (turn 3)
private def g := ofLoop (turn (-2))
private lemma hf : f ∞ = (0 : Z) := ofLoop_infty _
private lemma hg : g ∞ = (0 : Z) := ofLoop_infty _

example : ¬ (∀ a : OnePoint ℝ, m (f a, g ∞) = f a) ∧
    ∃ u : C(OnePoint ℝ × OnePoint ℝ, Z),
      (∀ t : unitInterval, u (traversal t, ∞) = turn 3 t) ∧
      ∀ t : unitInterval, u (∞, traversal t) = turn (-2) t := by
  constructor
  · intro bad
    let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have eq := congrArg Prod.fst (bad (traversal t))
    have ev : f (traversal t) = turn 3 t := ofLoop_traversal _ _
    rw [ev, hg] at eq; norm_num [m, turn, t] at eq
  · obtain ⟨u, hl, hr⟩ := (extends_iff f g (hf.trans hg.symm)).mpr (hSpace_null f g hf hg)
    exact ⟨u, fun t ↦ (hl _).trans (ofLoop_traversal ..),
      fun t ↦ (hr _).trans (ofLoop_traversal ..)⟩

-- A boundary obstruction is covariant in the target, including after it forgets one factor.
example : bracket ((ContinuousMap.snd : C(Z, T)).comp f) (ContinuousMap.snd.comp g)
      (congrArg Prod.snd (hf.trans hg.symm)) =
      ContinuousMap.snd.comp (bracket f g (hf.trans hg.symm)) :=
  bracket_comp _ f g _

end WhiteheadTest
