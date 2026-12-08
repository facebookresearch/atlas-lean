/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.EarthScience.ConservativeForceWork
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Ring

open MeasureTheory

namespace WantedExt.Physics

/-- Let `s` be the downslope coordinate, with derivative `v u` at every point `u` between `0`
and `t`, and suppose `v` is integrable on that interval. For constant downslope force `m *
g * sin α`, the work `∫ u in 0..t, m * g * sin α * v u` equals `m * g * h`, where `h = (s
t - s 0) * sin α` is the signed vertical drop. -/
public theorem rolling_gravity_work (m g α t : ℝ) (s v : ℝ → ℝ)
    (hs : ∀ u ∈ Set.uIcc 0 t, HasDerivAt s (v u) u)
    (hv : IntervalIntegrable v volume 0 t) :
    (∫ u in (0 : ℝ)..t, m * g * Real.sin α * v u) =
      m * g * ((s t - s 0) * Real.sin α) := by
  have hgrad : ∀ x : ℝ,
      HasFDerivAt (fun y : ℝ => -(m * g * Real.sin α) * y)
        (innerSL ℝ (-(m * g * Real.sin α))) x := by
    intro x
    convert ((hasDerivAt_id x).const_mul (-(m * g * Real.sin α))).hasFDerivAt
      using 1 <;> ext <;> simp [innerSL_apply_apply]
  have hw := EarthScience.conservative_force_work_eq_potential_decrease_of_hasFDerivAt
    (U := fun x : ℝ => -(m * g * Real.sin α) * x)
    (g := fun _ : ℝ => -(m * g * Real.sin α))
    (F := fun _ : ℝ => m * g * Real.sin α)
    (γ := s) (γ' := v) (a := 0) (b := t)
    (fun _ => by simp) hgrad hs (by simpa [real_inner_comm, mul_comm] using
      (hv.const_mul (m * g * Real.sin α)))
  calc
    (∫ u in (0 : ℝ)..t, m * g * Real.sin α * v u) =
        ∫ u in (0 : ℝ)..t, inner ℝ (m * g * Real.sin α) (v u) := by
      congr 1
      ext u
      simp [mul_comm]
    _ = -(-(m * g * Real.sin α) * s t - -(m * g * Real.sin α) * s 0) := hw
    _ = m * g * ((s t - s 0) * Real.sin α) := by ring

/-- **Rolling without slipping down an inclined plane.** In the scalar Newton–Euler model of a body
of mass $m$, radius $R$ and axial moment of inertia $I$ rolling without slipping down a plane of
inclination $\alpha$, the centre has constant acceleration $a = g\sin\alpha/(1+k)$ with
$k = I/(mR^2)$, and after descending a height $h$ from rest its speed is $\sqrt{2gh/(1+k)}$.

Assume $m>0$, $R>0$, $I\ge0$, $g>0$ and $0<\alpha<\pi/2$, and, for $t\ge0$, the scalar model: the
downslope centre coordinate $s$, velocity $v$, axial angular velocity $\omega$, acceleration $a$ and
angular acceleration $\beta$ satisfy $s' = v$, $v' = a$ and $\omega' = \beta$; rolling without
slipping is $v = R\omega$; and $ma = mg\sin\alpha - f$ and $I\beta = Rf$, where $f$ is the signed
upslope friction force. Let $k = I/(mR^2)$. Then, for $t \ge 0$:

1.  $a = g\sin\alpha/(1+k)$, which is positive.
2.  $f = k\,mg\sin\alpha/(1+k)$, which is nonnegative. For a nonnegative static-friction coefficient
   $\mu_s$, the required force satisfies $|f| \le \mu_s mg\cos\alpha$ throughout the motion iff
   $\mu_s \ge k\tan\alpha/(1+k)$.
3.  If $v(0) = 0$, then $v \ge 0$, and when $h = (s(t)-s(0))\sin\alpha$ is nonnegative,
   $v^2 = 2gh/(1+k)$ and $v = \sqrt{2gh/(1+k)}$.

If $I$ is $mR^2$, $mR^2/2$, or $2mR^2/5$, then $k$ is $1$, $1/2$, or $2/5$, respectively.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New
Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology,
Sec. 19-4 (rotational kinetic energy $\tfrac12I\omega^2$, used in item 3): [Chapter
19](https://www.feynmanlectures.caltech.edu/I_19.html).

Source: W. Moebs, S. J. Ling and J. Sanny, *University Physics Volume 1*, OpenStax, 2016, Section
11.1 "Rolling Motion": Example 11.1 and Eq. (11.4) (acceleration and the static-friction condition
for a cylinder rolling without slipping down an incline), and the subsection "Conservation of
Mechanical Energy in Rolling Motion" ([section
page](https://openstax.org/books/university-physics-volume-1/pages/11-1-rolling-motion)). -/
public theorem_wanted rolling_without_slipping_inclined_plane
    (m R I g α : ℝ) (hm : 0 < m) (hR : 0 < R) (hI : 0 ≤ I) (hg : 0 < g)
    (hα : 0 < α) (hα_lt : α < Real.pi / 2)
    (s v ω a β f : ℝ → ℝ)
    (hs : ∀ t : ℝ, 0 ≤ t → HasDerivAt s (v t) t)
    (hv : ∀ t : ℝ, 0 ≤ t → HasDerivAt v (a t) t)
    (hω : ∀ t : ℝ, 0 ≤ t → HasDerivAt ω (β t) t)
    (hRolling : ∀ t : ℝ, 0 ≤ t → v t - R * ω t = 0)
    (hForce : ∀ t : ℝ, 0 ≤ t → m * a t = m * g * Real.sin α - f t)
    (hTorque : ∀ t : ℝ, 0 ≤ t → I * β t = R * f t) :
    let k := I / (m * R ^ 2)
    let N := m * g * Real.cos α
    (∀ t : ℝ, 0 ≤ t → a t = g * Real.sin α / (1 + k) ∧ 0 < a t) ∧
    (∀ t : ℝ, 0 ≤ t → f t = k * m * g * Real.sin α / (1 + k) ∧ 0 ≤ f t) ∧
    (∀ μs : ℝ, 0 ≤ μs →
      ((∀ t : ℝ, 0 ≤ t → |f t| ≤ μs * N) ↔ k * Real.tan α / (1 + k) ≤ μs)) ∧
    (v 0 = 0 → ∀ t : ℝ, 0 ≤ t →
      0 ≤ v t ∧ ∀ h : ℝ, 0 ≤ h → h = (s t - s 0) * Real.sin α →
        v t ^ 2 = 2 * g * h / (1 + k) ∧ v t = Real.sqrt (2 * g * h / (1 + k))) ∧
    (I = m * R ^ 2 → k = 1) ∧
    (I = (1 / 2) * m * R ^ 2 → k = 1 / 2) ∧
    (I = (2 / 5) * m * R ^ 2 → k = 2 / 5)

end WantedExt.Physics
