/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Ordered

/-!
# Prime ideals of C([0, 1], ℝ) vanish at no more than one point

A prime ideal of `C(Set.Icc 0 1, ℝ)` cannot have two distinct common zeros: for `a ≠ b` and
`c` their midpoint, the functions `max (x - c) 0` and `min (x - c) 0` multiply to `0`, so one lies
in the ideal, yet each is nonzero at `a` or at `b`.

## Main results

* `ContinuousMap.false_of_isPrime_of_forall_apply_eq_zero`
-/

@[expose] public section

namespace ContinuousMap

/-- If `P` is a prime ideal of `C(Set.Icc (0 : ℝ) 1, ℝ)` and every `f ∈ P` vanishes at both `a`
and `b`, then `a = b` (stated as `a ≠ b → False`). -/
theorem false_of_isPrime_of_forall_apply_eq_zero {a b : Set.Icc (0 : ℝ) 1} (hab : a ≠ b)
    (P : Ideal C(Set.Icc (0 : ℝ) 1, ℝ))
    (hP : P.IsPrime)
    (ha : ∀ f ∈ P, f a = 0)
    (hb : ∀ f ∈ P, f b = 0) :
    False := by
  have hne : (a : ℝ) ≠ (b : ℝ) := Subtype.val_injective.ne hab
  let c : ℝ := ((a : ℝ) + (b : ℝ)) / 2
  let φ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x => (x : ℝ) - c, continuous_subtype_val.sub continuous_const⟩
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) := φ ⊔ 0
  let g : C(Set.Icc (0 : ℝ) 1, ℝ) := φ ⊓ 0
  have hfg : f * g = 0 := by
    ext ⟨x, hx⟩
    simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply, f, g,
               ContinuousMap.sup_apply, ContinuousMap.inf_apply,
               ContinuousMap.coe_mk, φ]
    rcases le_total (x - c) 0 with hle | hge
    · have : (x - c) ⊔ 0 = 0 := sup_eq_right.mpr hle
      rw [this, zero_mul]
    · have : (x - c) ⊓ 0 = 0 := inf_eq_right.mpr hge
      rw [this, mul_zero]
  have hfgP : f * g ∈ P := by rw [hfg]; exact P.zero_mem
  have halt : (a : ℝ) < (b : ℝ) ∨ (b : ℝ) < (a : ℝ) := lt_or_gt_of_ne hne
  rcases hP.mem_or_mem hfgP with hfP | hgP
  · have hfval : (f : C(Set.Icc (0 : ℝ) 1, ℝ)) b ≠ 0 ∨ (f : C(Set.Icc (0 : ℝ) 1, ℝ)) a ≠ 0 := by
      simp only [f, ContinuousMap.sup_apply, ContinuousMap.zero_apply,
                 ContinuousMap.coe_mk, φ, c]
      rcases halt with halt | halt
      · left
        have hpos : (b : ℝ) - ((↑a + ↑b) / 2) > 0 := by linarith
        have : ((b : ℝ) - ((↑a + ↑b) / 2)) ⊔ 0 = (b : ℝ) - ((↑a + ↑b) / 2) :=
          sup_eq_left.mpr (le_of_lt hpos)
        rw [this]; linarith
      · right
        have hpos : (a : ℝ) - ((↑a + ↑b) / 2) > 0 := by linarith
        have : ((a : ℝ) - ((↑a + ↑b) / 2)) ⊔ 0 = (a : ℝ) - ((↑a + ↑b) / 2) :=
          sup_eq_left.mpr (le_of_lt hpos)
        rw [this]; linarith
    rcases hfval with hfb | hfa
    · exact hfb (hb f hfP)
    · exact hfa (ha f hfP)
  · have hgval : (g : C(Set.Icc (0 : ℝ) 1, ℝ)) a ≠ 0 ∨ (g : C(Set.Icc (0 : ℝ) 1, ℝ)) b ≠ 0 := by
      simp only [g, ContinuousMap.inf_apply, ContinuousMap.zero_apply,
                 ContinuousMap.coe_mk, φ, c]
      rcases halt with halt | halt
      · left
        have hneg : (a : ℝ) - ((↑a + ↑b) / 2) < 0 := by linarith
        have : ((a : ℝ) - ((↑a + ↑b) / 2)) ⊓ 0 = (a : ℝ) - ((↑a + ↑b) / 2) :=
          inf_eq_left.mpr (le_of_lt hneg)
        rw [this]; linarith
      · right
        have hneg : (b : ℝ) - ((↑a + ↑b) / 2) < 0 := by linarith
        have : ((b : ℝ) - ((↑a + ↑b) / 2)) ⊓ 0 = (b : ℝ) - ((↑a + ↑b) / 2) :=
          inf_eq_left.mpr (le_of_lt hneg)
        rw [this]; linarith
    rcases hgval with hga | hgb
    · exact hga (ha g hgP)
    · exact hgb (hb g hgP)

end ContinuousMap
