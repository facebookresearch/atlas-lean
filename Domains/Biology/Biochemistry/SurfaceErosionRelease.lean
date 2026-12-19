/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Surface-erosion release from a slab, cylinder or sphere

Under constant-rate surface erosion, a uniformly loaded slab, infinite cylinder or sphere of
characteristic dimension `a` keeps the remaining dimension `r(t) = max (a - v t) 0`.
`surfaceErosion_release` shows that the cumulative released fraction is `1 - (1 - t / t_f)^n`
up to the exhaustion time `t_f = a / v` and `1` afterwards, also in Hopfenberg's form, and that
release from a slab is zero order.
-/

@[expose] public section

namespace Domains.Biology.Biochemistry.SurfaceErosionRelease

/-- **Surface-erosion release from a slab, cylinder or sphere.** Let `a > 0` be the initial
characteristic dimension, `C₀ > 0` the uniform initial drug concentration and `v > 0` the
constant normal recession speed, let `t_f = a / v` be the exhaustion time, let the geometry
exponent be `n = 1` (a sheet of thickness `2 a`), `n = 2` (an infinite cylinder of radius `a`) or
`n = 3` (a sphere of radius `a`), and let `r(t) = max (a - v t) 0` be the remaining dimension.
Let `V` be the remaining volume: `V(t) = 2 r(t)` if `n = 1`, `V(t) = π r(t)^2` if `n = 2`, and
`V(t) = (4/3) π r(t)^3` if `n = 3`, for every real `t`; and let `M_t / M_∞ = 1 - V(t) / V(0)` be
the cumulative fraction released. Then:

1. `M_t / M_∞ = 1 - (1 - t / t_f)^n` for `0 ≤ t ≤ t_f`, and `M_t / M_∞ = 1` for `t ≥ t_f`;
2. with Hopfenberg's surface erosion constant `k₀ = C₀ v`, `t_f = C₀ a / k₀` and
   `M_t / M_∞ = 1 - (1 - k₀ t / (C₀ a))^n` for `0 ≤ t ≤ C₀ a / k₀`;
3. for a sheet (`n = 1`), `M_t / M_∞ = t / t_f` for `0 ≤ t ≤ t_f`.

Sources: C. Mircioiu et al., "Mathematical Modeling of Release Kinetics from Supramolecular Drug
Delivery Systems", Pharmaceutics 11(3) (2019), 140, https://doi.org/10.3390/pharmaceutics11030140,
Sections 3.3.1, 3.3.2 and 3.3.4, Eqs. (42)–(46) and (48); S. Dash, P. N. Murthy, L. Nath and
P. Chowdhury, "Kinetic modeling on drug release from controlled drug delivery systems", Acta
Poloniae Pharmaceutica 67(3) (2010), 217–223, "Hopfenberg model", Eq. (17). -/
theorem surfaceErosion_release {a C₀ v : ℝ} {n : ℕ} (ha : 0 < a) (hC₀ : 0 < C₀) (hv : 0 < v)
    (hn : n = 1 ∨ n = 2 ∨ n = 3) (V : ℝ → ℝ)
    (hV₁ : n = 1 → ∀ t, V t = 2 * max (a - v * t) 0)
    (hV₂ : n = 2 → ∀ t, V t = Real.pi * max (a - v * t) 0 ^ 2)
    (hV₃ : n = 3 → ∀ t, V t = 4 / 3 * Real.pi * max (a - v * t) 0 ^ 3) :
    let t_f := a / v
    let F : ℝ → ℝ := fun t => 1 - V t / V 0
    ((∀ t, 0 ≤ t → t ≤ t_f → F t = 1 - (1 - t / t_f) ^ n) ∧ ∀ t, t_f ≤ t → F t = 1) ∧
    (∀ k₀ : ℝ, k₀ = C₀ * v → t_f = C₀ * a / k₀ ∧
      ∀ t, 0 ≤ t → t ≤ C₀ * a / k₀ → F t = 1 - (1 - k₀ * t / (C₀ * a)) ^ n) ∧
    (n = 1 → ∀ t, 0 ≤ t → t ≤ t_f → F t = t / t_f) := by
  intro t_f F
  have hpi := Real.pi_pos
  -- The remaining dimension before and after exhaustion.
  have hr (t : ℝ) (ht : t ≤ t_f) : max (a - v * t) 0 = a * (1 - t / t_f) := by
    have h1 : v * t ≤ a := by
      have := mul_le_mul_of_nonneg_left ht hv.le
      rwa [mul_div_cancel₀ a hv.ne'] at this
    rw [max_eq_left (by linarith)]
    simp only [t_f]
    field_simp
  have hr0 : max (a - v * 0) 0 = a := by simp [ha.le]
  have hrf (t : ℝ) (ht : t_f ≤ t) : max (a - v * t) 0 = 0 := by
    have h1 : a ≤ v * t := by
      have := mul_le_mul_of_nonneg_left ht hv.le
      rwa [mul_div_cancel₀ a hv.ne'] at this
    exact max_eq_right (by linarith)
  -- The released fraction before exhaustion and after it.
  have hbefore (t : ℝ) (ht : t ≤ t_f) : F t = 1 - (1 - t / t_f) ^ n := by
    simp only [F]
    rcases hn with rfl | rfl | rfl
    · rw [hV₁ rfl t, hV₁ rfl 0, hr t ht, hr0]
      field_simp
    · rw [hV₂ rfl t, hV₂ rfl 0, hr t ht, hr0]
      field_simp
    · rw [hV₃ rfl t, hV₃ rfl 0, hr t ht, hr0]
      field_simp
  have hafter (t : ℝ) (ht : t_f ≤ t) : F t = 1 := by
    simp only [F]
    rcases hn with rfl | rfl | rfl
    · rw [hV₁ rfl t, hrf t ht]
      simp
    · rw [hV₂ rfl t, hrf t ht]
      simp
    · rw [hV₃ rfl t, hrf t ht]
      simp
  have htf : t_f = C₀ * a / (C₀ * v) := by
    simp only [t_f]
    rw [mul_div_mul_left a v hC₀.ne']
  refine ⟨⟨fun t _ ht => hbefore t ht, hafter⟩, fun k₀ hk₀ => ⟨by rw [hk₀]; exact htf, ?_⟩,
    fun h1 t _ ht => ?_⟩
  · intro t _ ht
    rw [hk₀, ← htf] at ht
    rw [hbefore t ht, hk₀]
    congr 2
    simp only [t_f]
    field_simp
  · rw [hbefore t ht, h1]
    ring

end Domains.Biology.Biochemistry.SurfaceErosionRelease
