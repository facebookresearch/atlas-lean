/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Transfer of near-minimizers under a common Lipschitz tilt

Adding a constant to a perturbation does not affect near-minimality, so normalize it to
zero at the candidate point `x`. Two lower bounds then apply at `y`: the cone from `x`,
and the bounds imposed by near-minimality at `x` propagated from every comparison point.
When `x` passes the distance test, their maximum is itself an admissible perturbation.
It tests transfer to a second objective against every competitor at once.
-/

public section

namespace MathlibExt.Analysis.Variational

open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X]

private theorem tilt_gap (K : ℝ≥0) (p : X → ℝ) (hp : LipschitzWith K p) (z y : X) :
    p z - p y ≤ K * dist z y := by
  have h := hp.dist_le_mul z y
  rw [Real.dist_eq] at h
  exact (le_abs_self _).trans h

/-- Suppose `f x ≤ f z + K * dist x z + ε` for every `z`. Among all real `K`-Lipschitz
perturbations vanishing at `x` for which `x` is an `ε`-near-minimizer of the perturbed
objective, the pointwise least is the maximum of the negative distance cone from `x`
and `f x - ε` minus the infimum of `f z + K * dist z y` over `z` at each `y`.
The objective need not be bounded below. -/
theorem isLeast_normalized_tilt (f : X → ℝ) (K : ℝ≥0) (ε : ℝ) (x : X)
    (hx : ∀ z, f x ≤ f z + K * dist x z + ε) :
    IsLeast {p : X → ℝ | LipschitzWith K p ∧ p x = 0 ∧ ∀ z, f x ≤ f z + p z + ε}
      (fun y => max (-(K * dist x y))
        (f x - ε - sInf (Set.range fun z => f z + K * dist z y))) := by
  let C (y : X) := Set.range fun z => f z + K * dist z y
  let m (y : X) := sInf (C y)
  have ne (y : X) : (C y).Nonempty := ⟨_, x, rfl⟩
  have lower (y : X) : f x - ε - K * dist x y ∈ lowerBounds (C y) := by
    rintro _ ⟨z, rfl⟩
    have tri := mul_le_mul_of_nonneg_left (dist_triangle x y z) K.coe_nonneg
    rw [dist_comm y z] at tri
    linarith only [hx z, tri]
  have upper (y z : X) : m y ≤ f z + K * dist z y :=
    csInf_le (s := C y) ⟨_, lower y⟩ ⟨z, rfl⟩
  have shift (y t : X) : m t ≤ m y + K * dist y t := by
    -- Compare at each cone before passing to the infimum.
    apply sub_le_iff_le_add.mp
    refine le_csInf (ne y) ?_
    rintro _ ⟨z, rfl⟩
    have tri := mul_le_mul_of_nonneg_left (dist_triangle z y t) K.coe_nonneg
    linarith only [upper t z, tri]
  let q (y : X) := max (-(K * dist x y)) (f x - ε - m y)
  change IsLeast _ q
  constructor
  · refine ⟨LipschitzWith.of_le_add_mul K ?_, ?_, ?_⟩
    · intro y t
      have tri := mul_le_mul_of_nonneg_left (dist_triangle x y t) K.coe_nonneg
      have ht : -(K * dist x t) ≤ q t := le_max_left _ _
      have hm : f x - ε - m t ≤ q t := le_max_right _ _
      exact max_le (by linarith only [tri, ht]) (by linarith only [shift y t, hm])
    · have h : f x - ε - K * dist x x ≤ m x := le_csInf (ne x) (lower x)
      simp only [dist_self, mul_zero, sub_zero] at h
      simp [q, max_eq_left (sub_nonpos.mpr h)]
    · intro z
      have hm := upper z z
      rw [dist_self, mul_zero, add_zero] at hm
      have hq : f x - ε - m z ≤ q z := le_max_right _ _
      linarith only [hm, hq]
  · rintro p ⟨hp, h0, hmin⟩ y
    refine max_le (by linarith only [h0, tilt_gap K p hp x y]) ?_
    have h : f x - ε - p y ≤ m y := by
      refine le_csInf (ne y) ?_
      rintro _ ⟨z, rfl⟩
      linarith only [hmin z, tilt_gap K p hp z y]
    linarith only [h]

/-- For real objectives `f, g` on a pseudometric space, every `ε`-near-minimizer of `f + p`
is a `δ`-near-minimizer of `g + p` for every common `K`-Lipschitz perturbation `p` exactly
when the displayed comparison holds for every candidate `x` satisfying the distance test
and every rival `y`. Near-minimality means comparison with every point up to the given
additive tolerance; no attainment, continuity or global lower bound is assumed. -/
theorem near_min_transfer_iff (f g : X → ℝ) (K : ℝ≥0) (ε δ : ℝ) :
    (∀ p : X → ℝ, LipschitzWith K p → ∀ x, (∀ z, f x + p x ≤ f z + p z + ε) →
      ∀ y, g x + p x ≤ g y + p y + δ) ↔
    ∀ x, (∀ z, f x ≤ f z + K * dist x z + ε) → ∀ y,
      g x ≤ g y + max (-(K * dist x y))
        (f x - ε - sInf (Set.range fun z => f z + K * dist z y)) + δ := by
  constructor
  · intro h x hx y
    obtain ⟨hp, h0, hm⟩ := (isLeast_normalized_tilt f K ε x hx).1
    change max (-(K * dist x x)) (f x - ε - sInf (Set.range fun z => f z + K * dist z x)) = 0 at h0
    have ht := h _ hp x (fun z => by rw [h0, add_zero]; exact hm z) y
    rwa [h0, add_zero] at ht
  · intro h p hp x hm y
    have hx (z : X) : f x ≤ f z + K * dist x z + ε := by
      have hz := tilt_gap K p hp z x
      rw [dist_comm] at hz
      linarith only [hm z, hz]
    have hnorm : LipschitzWith K (fun z => p z - p x) := by
      apply LipschitzWith.of_le_add_mul
      intro u v
      linarith only [tilt_gap K p hp u v]
    have hmem : (fun z => p z - p x) ∈
        {q : X → ℝ | LipschitzWith K q ∧ q x = 0 ∧ ∀ z, f x ≤ f z + q z + ε} :=
      ⟨hnorm, sub_self _, fun z => by linarith only [hm z]⟩
    have hq := (isLeast_normalized_tilt f K ε x hx).2 hmem y
    linarith only [h x hx y, hq]

end MathlibExt.Analysis.Variational
