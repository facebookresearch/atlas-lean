/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Near-horizon Schwarzschild geometry, Euclidean cone angle, and blackbody evaporation

This module formalizes the near-horizon coordinate geometry, conical-regularity period criterion,
and blackbody evaporation ODE of a Schwarzschild black hole of mass `M > 0` in geometric/natural
units (`G = c = ħ = k_B = 1`).

## i. Overview

Four linked components treat the Schwarzschild exterior `r > 2 M` with lapse `f(r) = 1 - 2 M / r`:

1. **Kruskal–Szekeres null coordinates.** With tortoise coordinate
   `r*(r) = r + 2 M log(r / (2 M) - 1)` and null coordinates `U = -exp(-(t - r*) / (4 M))`,
   `V = exp((t + r*) / (4 M))`, the exterior maps into `{U < 0 < V}` with
   `U V = -(r / (2 M) - 1) exp(r / (2 M))`, `-V / U = exp(t / (2 M))`, and exact metric pullback
   `-(32 M³ / r) exp(-r / (2 M)) dU dV = -f(r) dt² + f(r)⁻¹ dr²`.
2. **Near-horizon Rindler limit and surface gravity.** Proper radial distance from the horizon
   `ρ(r) = √(r (r - 2 M)) + 2 M log((√r + √(r - 2 M)) / √(2 M))` has derivative `f(r)⁻¹/²`, maps
   `(2 M, ∞)` strictly increasingly and bijectively onto `(0, ∞)`, and obeys
   `ρ(r) / √(8 M (r - 2 M)) → 1`, `√f(r) / ρ(r) → 1 / (4 M)`, and
   `f(r) / (ρ(r) / (4 M))² → 1` as `r → (2 M)⁺`. A static observer's proper acceleration
   `a(r) = (M / r²) f(r)⁻¹/²` satisfies `a(r) ρ(r) → 1` and `a(r) √f(r) → 1 / (4 M)`.
3. **Euclidean Schwarzschild cone-angle criterion.** On the Euclidean radial section
   `h_β = f(r) dτ² + f(r)⁻¹ dr²` (`τ ∈ ℝ / β ℤ`), the circle-circumference-to-proper-radius ratio
   `β √f(r) / ρ(r)` tends to `β / (4 M)` as `r → (2 M)⁺`, so the limiting ratio equals `2 π`
   (equivalently, the leading polar-to-Cartesian metric anomaly `(G(r)² - ρ(r)²) / ρ(r)²` with
   `G = (β / (2 π)) √f(r)` tends to `0`) if and only if `β = 8 π M`. Vanishing conical defect is
   the necessary cone-angle condition for smoothness across `r = 2 M`; full `C^∞` Cartesian
   extension additionally uses evenness of `r - 2 M` in `ρ`.
4. **Blackbody evaporation ODE.** Under `dM/dt = -σ A(M) T_H(M)⁴` with `A(M) = 16 π M²` and
   `T_H(M) = 1 / (8 π M)`, every initial mass `M₀ > 0` has the unique positive solution
   `M(t) = (M₀³ - 3 α t)^{1/3}` on the maximal forward positive interval `[0, t_ev)` with
   `α = σ / (256 π³)` and `t_ev = 256 π³ M₀³ / (3 σ)`: no positive continuous solution extends to
   `t_ev`, both `T_H(M(t))` and luminosity diverge as `t → t_ev⁻`, half the mass is lost at
   `7 t_ev / 8`, and the photon-only constant (`σ = π² / 60`) gives `5120 π M₀³`.

## ii. Key results

- `SchwarzschildNearHorizon.kruskal_exterior_identities` and
  `SchwarzschildNearHorizon.kruskal_metric_pullback`: exterior Kruskal–Szekeres identities and
  metric pullback.
- `SchwarzschildNearHorizon.bijOn_properDistance` and
  `SchwarzschildNearHorizon.nearHorizon_rindler_limit_and_surfaceGravity`: bijection of proper
  distance `(2 M, ∞) → (0, ∞)`, Rindler metric limit, and surface gravity `1 / (4 M)`.
- `SchwarzschildNearHorizon.euclidean_conical_period_iff`: vanishing conical defect on the
  Euclidean Schwarzschild section holds if and only if `β = 8 π M`.
- `SchwarzschildNearHorizon.evaporation_ode_unique_and_lifetime`: uniqueness, maximality,
  diverging temperature/luminosity, half-mass time, and photon-only blackbody lifetime.

## iii. Table of contents

- A. Tortoise and Kruskal–Szekeres null coordinates
- B. Proper radial distance and the near-horizon Rindler limit
- C. Euclidean Schwarzschild cone-angle criterion
- D. Stefan–Boltzmann blackbody evaporation ODE

## iv. References

D. Tong, *General Relativity*, Cambridge Part III lecture notes (2019), §6.1.4, Eqs. (6.11)–(6.15).
https://www.damtp.cam.ac.uk/user/tong/gr/gr.pdf

M. D. Kruskal, "Maximal Extension of Schwarzschild Metric", *Physical Review* **119** (1960),
1743–1745. https://doi.org/10.1103/PhysRev.119.1743

G. W. Gibbons and S. W. Hawking, "Action integrals and partition functions in quantum gravity",
*Physical Review D* **15** (1977), 2752–2756. https://doi.org/10.1103/PhysRevD.15.2752

S. Carlip, "Black hole thermodynamics", *International Journal of Modern Physics D* **23** (2014),
1430023, §5.7, Eq. (5.9). https://arxiv.org/abs/1410.1486v2

D. Harlow, "Jerusalem lectures on black holes and quantum information", *Reviews of Modern
Physics* **88** (2016), 015002; arXiv:1409.1231v5, §4.1.
https://doi.org/10.1103/RevModPhys.88.015002

K. Kassner, "Radially falling test particle approaching an evaporating black hole", *Canadian
Journal of Physics* **97** (2019), 267–276; arXiv:1801.00272v2, Eqs. (27)–(30).
https://doi.org/10.1139/cjp-2017-1001

D. N. Page, "Particle emission rates from a black hole: Massless particles from an uncharged,
nonrotating hole", *Physical Review D* **13** (1976), 198–206 (greybody-corrected emission rates).
https://doi.org/10.1103/PhysRevD.13.198
-/

open Filter Set Topology

namespace SchwarzschildNearHorizon

/-! ## A. Tortoise and Kruskal–Szekeres null coordinates -/

/-- Schwarzschild metric lapse function `f(r) = 1 - 2 M / r` in geometric units `G = c = 1`,
physically meaningful for `M > 0` and `r > 0`. -/
@[expose] public noncomputable def lapse (M r : ℝ) : ℝ :=
  1 - 2 * M / r

/-- Regge–Wheeler tortoise coordinate `r*(r) = r + 2 M log(r / (2 M) - 1)` on the Schwarzschild
exterior `r > 2 M` (`M > 0`). -/
@[expose] public noncomputable def tortoise (M r : ℝ) : ℝ :=
  r + 2 * M * Real.log (r / (2 * M) - 1)

/-- Outgoing Kruskal–Szekeres null coordinate `U(t, r) = -exp(-(t - r*(r)) / (4 M))` on the
Schwarzschild exterior `r > 2 M` (`M > 0`). -/
@[expose] public noncomputable def kruskalU (M t r : ℝ) : ℝ :=
  -Real.exp (-(t - tortoise M r) / (4 * M))

/-- Ingoing Kruskal–Szekeres null coordinate `V(t, r) = exp((t + r*(r)) / (4 M))` on the
Schwarzschild exterior `r > 2 M` (`M > 0`). -/
@[expose] public noncomputable def kruskalV (M t r : ℝ) : ℝ :=
  Real.exp ((t + tortoise M r) / (4 * M))

private lemma lapse_pos {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) : 0 < lapse M r := by
  unfold lapse
  have hr0 : 0 < r := by linarith
  rw [sub_pos, div_lt_one hr0]
  exact hr

private lemma lapse_eq_sub_div {M r : ℝ} (hr0 : r ≠ 0) :
    lapse M r = (r - 2 * M) / r := by
  unfold lapse
  field_simp [hr0]

/-- Derivative of the tortoise coordinate: `dr*/dr = (1 - 2 M / r)⁻¹` on `r > 2 M`. -/
public lemma hasDerivAt_tortoise {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    HasDerivAt (tortoise M) (lapse M r)⁻¹ r := by
  have hr0 : 0 < r := by linarith
  have h2M : (2 * M : ℝ) ≠ 0 := by positivity
  have hgap : r / (2 * M) - 1 ≠ 0 := by
    have : 1 < r / (2 * M) := (one_lt_div (by positivity : 0 < 2 * M)).mpr hr
    linarith
  have hlin : HasDerivAt (fun s : ℝ => s / (2 * M) - 1) (1 / (2 * M)) r := by
    simpa using ((hasDerivAt_id r).div_const (2 * M)).sub_const 1
  have hlog : HasDerivAt (fun s : ℝ => Real.log (s / (2 * M) - 1))
      ((1 / (2 * M)) / (r / (2 * M) - 1)) r :=
    hlin.log hgap
  have htot := (hasDerivAt_id r).add (hlog.const_mul (2 * M))
  convert htot using 1
  · ext s; rfl
  · rw [lapse_eq_sub_div hr0.ne']
    have hrm : r - 2 * M ≠ 0 := by linarith
    field_simp [h2M, hgap, hr0.ne', hrm]
    ring

/-- The tortoise coordinate is strictly increasing on `(2 M, ∞)`. -/
public lemma strictMonoOn_tortoise {M : ℝ} (hM : 0 < M) :
    StrictMonoOn (tortoise M) (Ioi (2 * M)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (2 * M))
  · intro r hr
    exact (hasDerivAt_tortoise hM hr).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioi] at hr
    rw [(hasDerivAt_tortoise hM hr).deriv]
    exact inv_pos.mpr (lapse_pos hM hr)

/-- **Kruskal–Szekeres algebraic identities on the exterior.**

For `M > 0`, `r > 2 M`, and any `t : ℝ`:
1. `U < 0 < V` (the exterior maps into the quadrant `U < 0 < V`),
2. `U V = -(r / (2 M) - 1) exp(r / (2 M))`,
3. `-V / U = exp(t / (2 M))`.

Source: D. Tong, *General Relativity* (2019), §6.1.4, Eqs. (6.11)–(6.14). -/
public theorem kruskal_exterior_identities {M t r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    kruskalU M t r < 0 ∧
      0 < kruskalV M t r ∧
      kruskalU M t r * kruskalV M t r = -(r / (2 * M) - 1) * Real.exp (r / (2 * M)) ∧
      -(kruskalV M t r / kruskalU M t r) = Real.exp (t / (2 * M)) := by
  have hgap : 0 < r / (2 * M) - 1 := by
    have : 1 < r / (2 * M) := (one_lt_div (by positivity : 0 < 2 * M)).mpr hr
    linarith
  have h4M : (4 * M : ℝ) ≠ 0 := by positivity
  refine ⟨neg_lt_zero.mpr (Real.exp_pos _), Real.exp_pos _, ?_, ?_⟩
  · unfold kruskalU kruskalV
    rw [neg_mul, ← Real.exp_add]
    have hsum : -(t - tortoise M r) / (4 * M) + (t + tortoise M r) / (4 * M) =
        r / (2 * M) + Real.log (r / (2 * M) - 1) := by
      unfold tortoise
      field_simp [h4M]
      ring
    rw [hsum, Real.exp_add, Real.exp_log hgap]
    ring
  · unfold kruskalU kruskalV
    rw [div_neg, neg_neg, ← Real.exp_sub]
    congr 1
    field_simp [h4M]
    ring

/-- **Kruskal–Szekeres metric pullback identity.**

For `M > 0`, `r > 2 M`, and any tangent vector `(dt, dr)`, the differentials of `(U, V)` are
`dU = -(U / (4 M)) (dt - f(r)⁻¹ dr)` and `dV = (V / (4 M)) (dt + f(r)⁻¹ dr)`, and they satisfy
`-(32 M³ / r) exp(-r / (2 M)) dU dV = -f(r) dt² + f(r)⁻¹ dr²`.

Source: D. Tong, *General Relativity* (2019), §6.1.4, Eq. (6.15). -/
public theorem kruskal_metric_pullback {M t r dt dr : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    let dU : ℝ := -(kruskalU M t r / (4 * M)) * (dt - (lapse M r)⁻¹ * dr)
    let dV : ℝ := (kruskalV M t r / (4 * M)) * (dt + (lapse M r)⁻¹ * dr)
    HasDerivAt (fun s : ℝ => kruskalU M (t + s * dt) (r + s * dr)) dU 0 ∧
      HasDerivAt (fun s : ℝ => kruskalV M (t + s * dt) (r + s * dr)) dV 0 ∧
      -(32 * M ^ 3 / r) * Real.exp (-(r / (2 * M))) * dU * dV =
        -(lapse M r) * dt ^ 2 + (lapse M r)⁻¹ * dr ^ 2 := by
  dsimp only
  have hr0 : 0 < r := by linarith
  have hf_pos : 0 < lapse M r := lapse_pos hM hr
  have ht_d : HasDerivAt (fun s : ℝ => t + s * dt) dt 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dt).const_add t
  have hr_d : HasDerivAt (fun s : ℝ => r + s * dr) dr 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dr).const_add r
  have hrt_d : HasDerivAt (fun s : ℝ => tortoise M (r + s * dr)) ((lapse M r)⁻¹ * dr) 0 := by
    have ht0 : HasDerivAt (tortoise M) (lapse M r)⁻¹ (r + 0 * dr) := by
      simpa using hasDerivAt_tortoise hM hr
    exact ht0.comp (0 : ℝ) hr_d
  refine ⟨?_, ?_, ?_⟩
  · have harg : HasDerivAt
        (fun s : ℝ => -((t + s * dt) - tortoise M (r + s * dr)) / (4 * M))
        (-(dt - (lapse M r)⁻¹ * dr) / (4 * M)) 0 :=
      ((ht_d.sub hrt_d).neg).div_const (4 * M)
    have hexp := (harg.exp).neg
    have hval : -(Real.exp (-((t + 0 * dt) - tortoise M (r + 0 * dr)) / (4 * M)) *
        (-(dt - (lapse M r)⁻¹ * dr) / (4 * M))) =
        -(kruskalU M t r / (4 * M)) * (dt - (lapse M r)⁻¹ * dr) := by
      unfold kruskalU
      rw [zero_mul, add_zero, zero_mul, add_zero]
      ring
    rw [hval] at hexp
    exact hexp
  · have harg : HasDerivAt
        (fun s : ℝ => ((t + s * dt) + tortoise M (r + s * dr)) / (4 * M))
        ((dt + (lapse M r)⁻¹ * dr) / (4 * M)) 0 :=
      (ht_d.add hrt_d).div_const (4 * M)
    have hexp := harg.exp
    have hval : Real.exp (((t + 0 * dt) + tortoise M (r + 0 * dr)) / (4 * M)) *
        ((dt + (lapse M r)⁻¹ * dr) / (4 * M)) =
        (kruskalV M t r / (4 * M)) * (dt + (lapse M r)⁻¹ * dr) := by
      unfold kruskalV
      rw [zero_mul, add_zero, zero_mul, add_zero]
      ring
    rw [hval] at hexp
    exact hexp
  · have hUV := (kruskal_exterior_identities (t := t) hM hr).2.2.1
    have hexp_cancel : Real.exp (-(r / (2 * M))) * Real.exp (r / (2 * M)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hprod_pref :
        -(32 * M ^ 3 / r) * Real.exp (-(r / (2 * M))) *
          (-(kruskalU M t r / (4 * M)) * (kruskalV M t r / (4 * M))) =
        -(lapse M r) := by
      have h1 : -(kruskalU M t r / (4 * M)) * (kruskalV M t r / (4 * M)) =
          -(kruskalU M t r * kruskalV M t r) / (16 * M ^ 2) := by ring
      rw [h1, hUV, lapse_eq_sub_div hr0.ne']
      have h2M : (2 * M : ℝ) ≠ 0 := by positivity
      calc
        -(32 * M ^ 3 / r) * Real.exp (-(r / (2 * M))) *
            (-(-(r / (2 * M) - 1) * Real.exp (r / (2 * M))) / (16 * M ^ 2))
            = (-(32 * M ^ 3 / r) * ((r / (2 * M) - 1) / (16 * M ^ 2))) *
              (Real.exp (-(r / (2 * M))) * Real.exp (r / (2 * M))) := by ring
        _ = -(32 * M ^ 3 / r) * ((r / (2 * M) - 1) / (16 * M ^ 2)) * 1 := by rw [hexp_cancel]
        _ = -((r - 2 * M) / r) := by field_simp [hM.ne', hr0.ne', h2M]; ring
    have hrearr :
        -(32 * M ^ 3 / r) * Real.exp (-(r / (2 * M))) *
          (-(kruskalU M t r / (4 * M)) * (dt - (lapse M r)⁻¹ * dr)) *
          ((kruskalV M t r / (4 * M)) * (dt + (lapse M r)⁻¹ * dr)) =
        (-(32 * M ^ 3 / r) * Real.exp (-(r / (2 * M))) *
          (-(kruskalU M t r / (4 * M)) * (kruskalV M t r / (4 * M)))) *
          ((dt - (lapse M r)⁻¹ * dr) * (dt + (lapse M r)⁻¹ * dr)) := by ring
    rw [hrearr, hprod_pref]
    field_simp [hf_pos.ne']
    ring

/-! ## B. Proper radial distance and the near-horizon Rindler limit -/

/-- Proper radial distance from the Schwarzschild horizon along a constant-`t` slice:
`ρ(r) = √(r (r - 2 M)) + 2 M log((√r + √(r - 2 M)) / √(2 M))`, physically meaningful for
`M > 0` and `r ≥ 2 M`. -/
@[expose] public noncomputable def properDistance (M r : ℝ) : ℝ :=
  Real.sqrt (r * (r - 2 * M)) +
    2 * M * Real.log ((Real.sqrt r + Real.sqrt (r - 2 * M)) / Real.sqrt (2 * M))

/-- Proper acceleration `a(r) = (M / r²) (1 - 2 M / r)⁻¹/²` of a static observer at Schwarzschild
radius `r > 2 M` (`M > 0`). -/
@[expose] public noncomputable def staticProperAcceleration (M r : ℝ) : ℝ :=
  (M / r ^ 2) / Real.sqrt (lapse M r)

/-- Exact derivative of the proper radial distance: `dρ/dr = (1 - 2 M / r)⁻¹/²` on `r > 2 M`. -/
public lemma hasDerivAt_properDistance {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    HasDerivAt (properDistance M) (Real.sqrt (lapse M r))⁻¹ r := by
  have hr0 : 0 < r := by linarith
  have hrm : 0 < r - 2 * M := sub_pos.mpr hr
  have hprod : 0 < r * (r - 2 * M) := mul_pos hr0 hrm
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hsrm : 0 < Real.sqrt (r - 2 * M) := Real.sqrt_pos.mpr hrm
  have hs2M : 0 < Real.sqrt (2 * M) := Real.sqrt_pos.mpr (by positivity)
  have hsum_pos : 0 < Real.sqrt r + Real.sqrt (r - 2 * M) := by linarith
  have hq_pos : 0 < (Real.sqrt r + Real.sqrt (r - 2 * M)) / Real.sqrt (2 * M) :=
    div_pos hsum_pos hs2M
  have hd1 : HasDerivAt (fun s : ℝ => Real.sqrt (s * (s - 2 * M)))
      ((1 * (r - 2 * M) + r * 1) / (2 * Real.sqrt (r * (r - 2 * M)))) r := by
    have hp : HasDerivAt (fun s : ℝ => s * (s - 2 * M)) (1 * (r - 2 * M) + r * 1) r :=
      (hasDerivAt_id r).mul ((hasDerivAt_id r).sub_const (2 * M))
    have hs := (Real.hasDerivAt_sqrt hprod.ne').comp r hp
    convert hs using 1
    · ext s; rfl
    · ring
  have hd_sr : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt r)) r :=
    Real.hasDerivAt_sqrt hr0.ne'
  have hd_srm : HasDerivAt (fun s : ℝ => Real.sqrt (s - 2 * M))
      (1 / (2 * Real.sqrt (r - 2 * M))) r := by
    have hs := (Real.hasDerivAt_sqrt hrm.ne').comp r ((hasDerivAt_id r).sub_const (2 * M))
    convert hs using 1
    · ext s; rfl
    · ring
  have hd_num : HasDerivAt (fun s : ℝ => (Real.sqrt s + Real.sqrt (s - 2 * M)) / Real.sqrt (2 * M))
      ((1 / (2 * Real.sqrt r) + 1 / (2 * Real.sqrt (r - 2 * M))) / Real.sqrt (2 * M)) r :=
    (hd_sr.add hd_srm).div_const (Real.sqrt (2 * M))
  have hd2 : HasDerivAt
      (fun s : ℝ => 2 * M * Real.log ((Real.sqrt s + Real.sqrt (s - 2 * M)) / Real.sqrt (2 * M)))
      (2 * M * (((1 / (2 * Real.sqrt r) + 1 / (2 * Real.sqrt (r - 2 * M))) / Real.sqrt (2 * M)) /
        ((Real.sqrt r + Real.sqrt (r - 2 * M)) / Real.sqrt (2 * M)))) r :=
    (hd_num.log hq_pos.ne').const_mul (2 * M)
  have htot := hd1.add hd2
  convert htot using 1
  · ext s; rfl
  · have hsq_prod : Real.sqrt (r * (r - 2 * M)) = Real.sqrt r * Real.sqrt (r - 2 * M) :=
      Real.sqrt_mul hr0.le (r - 2 * M)
    have hsq_lapse : Real.sqrt (lapse M r) = Real.sqrt (r - 2 * M) / Real.sqrt r := by
      rw [lapse_eq_sub_div hr0.ne', Real.sqrt_div hrm.le]
    have hr_sq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0.le
    rw [hsq_prod, hsq_lapse]
    field_simp [hsr.ne', hsrm.ne', hs2M.ne', hsum_pos.ne']
    nlinarith [hr_sq]

/-- Proper radial distance is strictly increasing and positive on `(2 M, ∞)`. -/
public lemma strictMonoOn_and_pos_properDistance {M : ℝ} (hM : 0 < M) :
    StrictMonoOn (properDistance M) (Ioi (2 * M)) ∧
      ∀ r : ℝ, 2 * M < r → 0 < properDistance M r := by
  have hmono : StrictMonoOn (properDistance M) (Ioi (2 * M)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi (2 * M))
    · intro r hr
      exact (hasDerivAt_properDistance hM hr).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      rw [(hasDerivAt_properDistance hM hr).deriv]
      exact inv_pos.mpr (Real.sqrt_pos.mpr (lapse_pos hM hr))
  refine ⟨hmono, fun r hr => ?_⟩
  unfold properDistance
  have hr0 : 0 < r := by linarith
  have hrm : 0 < r - 2 * M := sub_pos.mpr hr
  have h1 : 0 < Real.sqrt (r * (r - 2 * M)) := Real.sqrt_pos.mpr (mul_pos hr0 hrm)
  have h2 : 1 < (Real.sqrt r + Real.sqrt (r - 2 * M)) / Real.sqrt (2 * M) := by
    rw [one_lt_div (Real.sqrt_pos.mpr (by positivity))]
    have hlt : Real.sqrt (2 * M) < Real.sqrt r := Real.sqrt_lt_sqrt (by positivity) hr
    have hpos : 0 < Real.sqrt (r - 2 * M) := Real.sqrt_pos.mpr hrm
    linarith
  have hlog : 0 < Real.log ((Real.sqrt r + Real.sqrt (r - 2 * M)) / Real.sqrt (2 * M)) :=
    Real.log_pos h2
  nlinarith

/-- Proper radial distance vanishes at the horizon: `ρ(r) → 0` as `r → (2 M)⁺`. -/
public lemma tendsto_properDistance_horizon {M : ℝ} (hM : 0 < M) :
    Tendsto (properDistance M) (𝓝[>] (2 * M)) (𝓝 0) := by
  have hsm : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
  have hcont : ContinuousAt (properDistance M) (2 * M) := by
    unfold properDistance
    have hlog_ne : (Real.sqrt (2 * M) + Real.sqrt (2 * M - 2 * M)) / Real.sqrt (2 * M) ≠ 0 := by
      simp [hsm]
    have hc1 : ContinuousAt (fun r : ℝ => Real.sqrt (r * (r - 2 * M))) (2 * M) := by fun_prop
    have hc2 : ContinuousAt
        (fun r : ℝ => (Real.sqrt r + Real.sqrt (r - 2 * M)) / Real.sqrt (2 * M)) (2 * M) := by
      fun_prop
    exact hc1.add ((hc2.log hlog_ne).const_mul (2 * M))
  have hval : properDistance M (2 * M) = 0 := by
    unfold properDistance
    simp
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Proper radial distance diverges as `r → +∞`, and `properDistance M` is a strictly increasing
bijection from `(2 M, ∞)` onto `(0, ∞)`. -/
public lemma bijOn_properDistance {M : ℝ} (hM : 0 < M) :
    Tendsto (properDistance M) atTop atTop ∧
      BijOn (properDistance M) (Ioi (2 * M)) (Ioi 0) := by
  have htop : Tendsto (properDistance M) atTop atTop := by
    have hlin : Tendsto (fun r : ℝ => r - 2 * M) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_gt_atTop (2 * M)] with r hr
    unfold properDistance
    have hrm : 0 < r - 2 * M := sub_pos.mpr hr
    have hsq : r - 2 * M ≤ Real.sqrt (r * (r - 2 * M)) :=
      calc
        r - 2 * M = Real.sqrt ((r - 2 * M) ^ 2) := (Real.sqrt_sq hrm.le).symm
        _ ≤ Real.sqrt (r * (r - 2 * M)) := Real.sqrt_le_sqrt (by nlinarith)
    have h2 : 1 ≤ (Real.sqrt r + Real.sqrt (r - 2 * M)) / Real.sqrt (2 * M) := by
      rw [one_le_div (Real.sqrt_pos.mpr (by positivity))]
      have hle : Real.sqrt (2 * M) ≤ Real.sqrt r := Real.sqrt_le_sqrt hr.le
      linarith [Real.sqrt_nonneg (r - 2 * M)]
    have hlog : 0 ≤ Real.log ((Real.sqrt r + Real.sqrt (r - 2 * M)) / Real.sqrt (2 * M)) :=
      Real.log_nonneg h2
    nlinarith
  have hcont_ici : ContinuousOn (properDistance M) (Ici (2 * M)) := by
    intro r hr
    have hge : 2 * M ≤ r := mem_Ici.mp hr
    have hsm : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
    have hlog_ne : (Real.sqrt r + Real.sqrt (r - 2 * M)) / Real.sqrt (2 * M) ≠ 0 := by
      have hs2M : 0 < Real.sqrt (2 * M) := Real.sqrt_pos.mpr (by positivity)
      have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by linarith)
      exact (div_pos (by linarith [Real.sqrt_nonneg (r - 2 * M)]) hs2M).ne'
    unfold properDistance
    have hc1 : ContinuousAt (fun s : ℝ => Real.sqrt (s * (s - 2 * M))) r := by fun_prop
    have hc2 : ContinuousAt
        (fun s : ℝ => (Real.sqrt s + Real.sqrt (s - 2 * M)) / Real.sqrt (2 * M)) r := by
      fun_prop
    exact (hc1.add ((hc2.log hlog_ne).const_mul (2 * M))).continuousWithinAt
  have hval : properDistance M (2 * M) = 0 := by unfold properDistance; simp
  have hsurj : SurjOn (properDistance M) (Ioi (2 * M)) (Ioi 0) := by
    have hsub := intermediate_value_Ioi hcont_ici htop
    rwa [hval] at hsub
  have ⟨hmono, hpos⟩ := strictMonoOn_and_pos_properDistance hM
  exact ⟨htop, ⟨fun r hr => mem_Ioi.mpr (hpos r hr), hmono.injOn, hsurj⟩⟩

private lemma tendsto_log_ratio_part {M : ℝ} (hM : 0 < M) :
    Tendsto
      (fun r : ℝ =>
        2 * M * Real.log ((Real.sqrt r + Real.sqrt (r - 2 * M)) / Real.sqrt (2 * M)) /
          Real.sqrt (8 * M * (r - 2 * M)))
      (𝓝[>] (2 * M)) (𝓝 (1 / 2)) := by
  have h2M_pos : 0 < 2 * M := by positivity
  have hs2M_pos : 0 < Real.sqrt (2 * M) := Real.sqrt_pos.mpr h2M_pos
  have hsm : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
  let u : ℝ → ℝ := fun r => (Real.sqrt r + Real.sqrt (r - 2 * M)) / Real.sqrt (2 * M)
  let v : ℝ → ℝ := fun r => Real.sqrt (r - 2 * M) / Real.sqrt (2 * M)
  have hu_lim : Tendsto u (𝓝[>] (2 * M)) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt u (2 * M) := by unfold u; fun_prop
      have hval : u (2 * M) = 1 := by simp [u, hsm]
      rw [← hval]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      change 2 * M < r at hr
      simp only [mem_compl_iff, mem_singleton_iff]
      have hlt : Real.sqrt (2 * M) < Real.sqrt r := Real.sqrt_lt_sqrt h2M_pos.le hr
      have hpos : 0 < Real.sqrt (r - 2 * M) := Real.sqrt_pos.mpr (sub_pos.mpr hr)
      have hgt : 1 < u r := by unfold u; rw [one_lt_div hs2M_pos]; linarith
      exact hgt.ne'
  have hlog_slope : Tendsto (fun r : ℝ => Real.log (u r) / (u r - 1)) (𝓝[>] (2 * M)) (𝓝 1) := by
    have hd := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_log one_ne_zero)
    rw [inv_one] at hd
    have hslope : Tendsto (fun t : ℝ => Real.log t / (t - 1)) (𝓝[≠] 1) (𝓝 1) :=
      hd.congr fun t => by simp only [slope_def_field, Real.log_one, sub_zero]
    exact hslope.comp hu_lim
  have hratio_uv : Tendsto (fun r : ℝ => (u r - 1) / v r) (𝓝[>] (2 * M)) (𝓝 1) := by
    have hquot : Tendsto (fun r : ℝ => Real.sqrt (r - 2 * M) / (Real.sqrt r + Real.sqrt (2 * M)))
        (𝓝[>] (2 * M)) (𝓝 0) := by
      have hc : ContinuousAt
          (fun r : ℝ => Real.sqrt (r - 2 * M) / (Real.sqrt r + Real.sqrt (2 * M))) (2 * M) :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
      have hval : Real.sqrt (2 * M - 2 * M) / (Real.sqrt (2 * M) + Real.sqrt (2 * M)) = 0 := by
        simp
      rw [← hval]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto
        (fun r : ℝ => Real.sqrt (r - 2 * M) / (Real.sqrt r + Real.sqrt (2 * M)) + 1)
        (𝓝[>] (2 * M)) (𝓝 1) := by
      simpa using hquot.add tendsto_const_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 2 * M < r at hr
    have hr0 : 0 < r := by linarith
    have hrm : 0 < r - 2 * M := sub_pos.mpr hr
    have hsrm : 0 < Real.sqrt (r - 2 * M) := Real.sqrt_pos.mpr hrm
    have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
    have hsum_ne : Real.sqrt r + Real.sqrt (2 * M) ≠ 0 := by positivity
    have hconj : Real.sqrt r - Real.sqrt (2 * M) =
        (r - 2 * M) / (Real.sqrt r + Real.sqrt (2 * M)) := by
      rw [eq_div_iff hsum_ne]
      nlinarith [Real.mul_self_sqrt hr0.le, Real.mul_self_sqrt h2M_pos.le]
    have hsq_rm : Real.sqrt (r - 2 * M) * Real.sqrt (r - 2 * M) = r - 2 * M :=
      Real.mul_self_sqrt hrm.le
    unfold u v
    have hnum : (Real.sqrt r + Real.sqrt (r - 2 * M)) / Real.sqrt (2 * M) - 1 =
        ((Real.sqrt r - Real.sqrt (2 * M)) + Real.sqrt (r - 2 * M)) / Real.sqrt (2 * M) := by
      field_simp [hs2M_pos.ne']; ring
    rw [hnum, div_div_div_cancel_right₀ hs2M_pos.ne', hconj]
    field_simp [hsrm.ne', hsum_ne]
    nlinarith [hsq_rm]
  have hprod := (hlog_slope.mul hratio_uv).const_mul (1 / 2 : ℝ)
  rw [mul_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 2 * M < r at hr
  have hrm : 0 < r - 2 * M := sub_pos.mpr hr
  have hsrm : 0 < Real.sqrt (r - 2 * M) := Real.sqrt_pos.mpr hrm
  have hu_ne : u r - 1 ≠ 0 := by
    have hlt : Real.sqrt (2 * M) < Real.sqrt r := Real.sqrt_lt_sqrt h2M_pos.le hr
    have : 1 < u r := by unfold u; rw [one_lt_div hs2M_pos]; linarith
    linarith
  have hsqrt8 : Real.sqrt (8 * M * (r - 2 * M)) =
      2 * Real.sqrt (2 * M) * Real.sqrt (r - 2 * M) := by
    rw [show 8 * M * (r - 2 * M) = (2 ^ 2 * (2 * M)) * (r - 2 * M) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hnum_ne : Real.sqrt r + Real.sqrt (r - 2 * M) - Real.sqrt (2 * M) ≠ 0 := by
    have hlt : Real.sqrt (2 * M) < Real.sqrt r := Real.sqrt_lt_sqrt h2M_pos.le hr
    linarith
  rw [hsqrt8]
  unfold u v
  field_simp [hu_ne, hs2M_pos.ne', hsrm.ne', hnum_ne]
  rw [Real.sq_sqrt h2M_pos.le]

/-- **Near-horizon proper-distance asymptotic.**

As `r → (2 M)⁺`, `ρ(r) / √(8 M (r - 2 M)) → 1`, i.e., `r - 2 M ∼ ρ² / (8 M)`.

Source: D. Harlow, *Rev. Mod. Phys.* 88 (2016), §4.1, Eqs. (4.2)–(4.5). -/
public theorem tendsto_properDistance_div_sqrt_gap {M : ℝ} (hM : 0 < M) :
    Tendsto (fun r : ℝ => properDistance M r / Real.sqrt (8 * M * (r - 2 * M)))
      (𝓝[>] (2 * M)) (𝓝 1) := by
  have hpart1 : Tendsto (fun r : ℝ => Real.sqrt (r * (r - 2 * M)) / Real.sqrt (8 * M * (r - 2 * M)))
      (𝓝[>] (2 * M)) (𝓝 (1 / 2)) := by
    have hlim : Tendsto (fun r : ℝ => Real.sqrt (r / (8 * M))) (𝓝[>] (2 * M))
        (𝓝 (Real.sqrt ((2 * M) / (8 * M)))) := by
      have hc : ContinuousAt (fun r : ℝ => Real.sqrt (r / (8 * M))) (2 * M) := by fun_prop
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hval : Real.sqrt ((2 * M) / (8 * M)) = 1 / 2 := by
      rw [show (2 * M) / (8 * M) = (1 / 2 : ℝ) ^ 2 by field_simp [hM.ne']; ring,
        Real.sqrt_sq (by norm_num)]
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 2 * M < r at hr
    have hrm : 0 < r - 2 * M := sub_pos.mpr hr
    have hr0 : 0 < r := by linarith
    rw [Real.sqrt_mul hr0.le (r - 2 * M),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 8 * M) (r - 2 * M),
      mul_div_mul_right _ _ (Real.sqrt_pos.mpr hrm).ne', Real.sqrt_div hr0.le]
  have hsum := hpart1.add (tendsto_log_ratio_part hM)
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  unfold properDistance
  exact (add_div _ _ _).symm

/-- **Near-horizon Rindler limit and surface gravity.**

As `r → (2 M)⁺`:
1. `√(1 - 2 M / r) / ρ(r) → 1 / (4 M) = κ`,
2. `(1 - 2 M / r) / (ρ(r) / (4 M))² → 1` (the `dt²` coefficient matches the Rindler metric
   `-(ρ / (4 M))² dt² + dρ²`),
3. `staticProperAcceleration M r * ρ(r) → 1` (Rindler observer proper acceleration `1 / ρ`),
4. `staticProperAcceleration M r * √(1 - 2 M / r) → 1 / (4 M)` (surface gravity `κ`).

Source: D. Harlow, *Rev. Mod. Phys.* 88 (2016), §4.1, Eqs. (4.2)–(4.5). -/
public theorem nearHorizon_rindler_limit_and_surfaceGravity {M : ℝ} (hM : 0 < M) :
    Tendsto (fun r : ℝ => Real.sqrt (lapse M r) / properDistance M r)
        (𝓝[>] (2 * M)) (𝓝 (1 / (4 * M))) ∧
      Tendsto (fun r : ℝ => lapse M r / (properDistance M r / (4 * M)) ^ 2)
        (𝓝[>] (2 * M)) (𝓝 1) ∧
      Tendsto (fun r : ℝ => staticProperAcceleration M r * properDistance M r)
        (𝓝[>] (2 * M)) (𝓝 1) ∧
      Tendsto (fun r : ℝ => staticProperAcceleration M r * Real.sqrt (lapse M r))
        (𝓝[>] (2 * M)) (𝓝 (1 / (4 * M))) := by
  have hρ := tendsto_properDistance_div_sqrt_gap hM
  have hsqrt_gap : Tendsto (fun r : ℝ => Real.sqrt (lapse M r) / Real.sqrt (8 * M * (r - 2 * M)))
      (𝓝[>] (2 * M)) (𝓝 (1 / (4 * M))) := by
    have hcont : ContinuousAt (fun r : ℝ => (Real.sqrt (8 * M * r))⁻¹) (2 * M) := by
      have hpos : 0 < 8 * M * (2 * M) := by positivity
      exact (ContinuousAt.sqrt (by fun_prop)).inv₀ (Real.sqrt_pos.mpr hpos).ne'
    have hval : (Real.sqrt (8 * M * (2 * M)))⁻¹ = 1 / (4 * M) := by
      rw [show 8 * M * (2 * M) = (4 * M) ^ 2 by ring, Real.sqrt_sq (by positivity), one_div]
    rw [← hval]
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 2 * M < r at hr
    have hr0 : 0 < r := by linarith
    have hrm : 0 < r - 2 * M := sub_pos.mpr hr
    have hsrm : 0 < Real.sqrt (r - 2 * M) := Real.sqrt_pos.mpr hrm
    set d : ℝ := r - 2 * M
    rw [lapse_eq_sub_div hr0.ne', Real.sqrt_div hrm.le,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 8 * M) d,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 8 * M) r]
    field_simp [hsrm.ne', (Real.sqrt_pos.mpr hr0).ne',
      (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 8 * M)).ne']
  have h1 : Tendsto (fun r : ℝ => Real.sqrt (lapse M r) / properDistance M r)
      (𝓝[>] (2 * M)) (𝓝 (1 / (4 * M))) := by
    have hq := hsqrt_gap.div hρ one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 2 * M < r at hr
    have hrm : 0 < r - 2 * M := sub_pos.mpr hr
    have hs : Real.sqrt (8 * M * (r - 2 * M)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hs]
  have h2 : Tendsto (fun r : ℝ => lapse M r / (properDistance M r / (4 * M)) ^ 2)
      (𝓝[>] (2 * M)) (𝓝 1) := by
    have hsq := (h1.const_mul (4 * M)).pow 2
    have hval : (4 * M * (1 / (4 * M))) ^ 2 = 1 := by field_simp [hM.ne']
    rw [hval] at hsq
    refine hsq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 2 * M < r at hr
    have hf : 0 ≤ lapse M r := (lapse_pos hM hr).le
    have hρ_ne : properDistance M r ≠ 0 :=
      ((strictMonoOn_and_pos_properDistance hM).2 r hr).ne'
    rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hf]
    field_simp [hM.ne', hρ_ne]
  have h4 : Tendsto (fun r : ℝ => staticProperAcceleration M r * Real.sqrt (lapse M r))
      (𝓝[>] (2 * M)) (𝓝 (1 / (4 * M))) := by
    have hc : ContinuousAt (fun r : ℝ => M / r ^ 2) (2 * M) :=
      ContinuousAt.div continuousAt_const (continuousAt_id.pow 2) (by positivity)
    have hval : M / (2 * M) ^ 2 = 1 / (4 * M) := by field_simp [hM.ne']; ring
    rw [← hval]
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 2 * M < r at hr
    unfold staticProperAcceleration
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (lapse_pos hM hr)).ne']
  have h3 : Tendsto (fun r : ℝ => staticProperAcceleration M r * properDistance M r)
      (𝓝[>] (2 * M)) (𝓝 1) := by
    have hq := h4.div h1 (by positivity)
    rw [div_self (by positivity : (1 / (4 * M) : ℝ) ≠ 0)] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 2 * M < r at hr
    have hs_ne : Real.sqrt (lapse M r) ≠ 0 := (Real.sqrt_pos.mpr (lapse_pos hM hr)).ne'
    have hρ_ne : properDistance M r ≠ 0 :=
      ((strictMonoOn_and_pos_properDistance hM).2 r hr).ne'
    simp only [Pi.div_apply]
    field_simp [hs_ne, hρ_ne]
  exact ⟨h1, h2, h3, h4⟩

/-! ## C. Euclidean Schwarzschild cone-angle criterion -/

/-- Circumference `β √(1 - 2 M / r)` of the Euclidean time circle `τ ∈ ℝ / β ℤ` at radius `r > 2M`
in the Euclidean Schwarzschild metric `h_β = (1 - 2 M / r) dτ² + (1 - 2 M / r)⁻¹ dr²`. -/
@[expose] public noncomputable def euclideanCircumference (M β r : ℝ) : ℝ :=
  β * Real.sqrt (lapse M r)

/-- Polar radius coefficient `G(r) = (β / (2 π)) √(1 - 2 M / r)` when the Euclidean Schwarzschild
metric is written in polar form `h_β = dρ² + G(r)² dθ²` with `θ = 2 π τ / β ∈ ℝ / 2 π ℤ`. -/
@[expose] public noncomputable def euclideanPolarCoeff (M β r : ℝ) : ℝ :=
  (β / (2 * Real.pi)) * Real.sqrt (lapse M r)

/-- **Euclidean Schwarzschild cone-angle criterion fixes the period `β = 8 π M`.**

Let `M > 0` and `β > 0`. On the radial Euclidean Schwarzschild section
`h_β = (1 - 2 M / r) dτ² + (1 - 2 M / r)⁻¹ dr²` (`τ ∈ ℝ / β ℤ`):
1. The circumference-to-proper-radius ratio `β √(1 - 2 M / r) / ρ(r)` tends to `β / (4 M)`
   as `r → (2 M)⁺` (total cone angle `β / (4 M)`).
2. That limiting ratio equals `2 π` (zero conical deficit angle) if and only if `β = 8 π M`.
3. The leading polar-to-Cartesian metric anomaly `(G(r)² - ρ(r)²) / ρ(r)²` tends to
   `(β / (8 π M))² - 1` as `r → (2 M)⁺`, and tends to `0` if and only if `β = 8 π M`.

Zero conical deficit is the necessary cone-angle condition for regularity at `r = 2 M`; full `C^∞`
smoothness of the Cartesian metric tensor across the origin additionally requires evenness of
`r - 2 M` in `ρ`.

Source: G. W. Gibbons and S. W. Hawking, *Phys. Rev. D* 15 (1977), 2752–2756;
S. Carlip, *Int. J. Mod. Phys. D* 23 (2014), 1430023, §5.7, Eq. (5.9). -/
public theorem euclidean_conical_period_iff {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) :
    Tendsto (fun r : ℝ => euclideanCircumference M β r / properDistance M r)
        (𝓝[>] (2 * M)) (𝓝 (β / (4 * M))) ∧
      (Tendsto (fun r : ℝ => euclideanCircumference M β r / properDistance M r)
        (𝓝[>] (2 * M)) (𝓝 (2 * Real.pi)) ↔ β = 8 * Real.pi * M) ∧
      Tendsto (fun r : ℝ =>
          (euclideanPolarCoeff M β r ^ 2 - properDistance M r ^ 2) / properDistance M r ^ 2)
        (𝓝[>] (2 * M)) (𝓝 ((β / (8 * Real.pi * M)) ^ 2 - 1)) ∧
      (Tendsto (fun r : ℝ =>
          (euclideanPolarCoeff M β r ^ 2 - properDistance M r ^ 2) / properDistance M r ^ 2)
        (𝓝[>] (2 * M)) (𝓝 0) ↔ β = 8 * Real.pi * M) := by
  have h1 := (nearHorizon_rindler_limit_and_surfaceGravity hM).1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcirc : Tendsto (fun r : ℝ => euclideanCircumference M β r / properDistance M r)
      (𝓝[>] (2 * M)) (𝓝 (β / (4 * M))) := by
    have h := h1.const_mul β
    have hval : β * (1 / (4 * M)) = β / (4 * M) := by ring
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards with r
    unfold euclideanCircumference
    ring
  have hanom : Tendsto (fun r : ℝ =>
      (euclideanPolarCoeff M β r ^ 2 - properDistance M r ^ 2) / properDistance M r ^ 2)
      (𝓝[>] (2 * M)) (𝓝 ((β / (8 * Real.pi * M)) ^ 2 - 1)) := by
    have hG := ((h1.const_mul (β / (2 * Real.pi))).pow 2).sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hval : (β / (2 * Real.pi) * (1 / (4 * M))) ^ 2 - 1 = (β / (8 * Real.pi * M)) ^ 2 - 1 := by
      congr 2; field_simp [hpi.ne', hM.ne']; ring
    rw [hval] at hG
    refine hG.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 2 * M < r at hr
    have hρ_ne : properDistance M r ≠ 0 :=
      ((strictMonoOn_and_pos_properDistance hM).2 r hr).ne'
    unfold euclideanPolarCoeff
    field_simp [hρ_ne]
  have hcirc_iff : β / (4 * M) = 2 * Real.pi ↔ β = 8 * Real.pi * M := by
    constructor
    · intro h
      have := (div_eq_iff (by positivity : (4 * M : ℝ) ≠ 0)).mp h
      linarith
    · intro h; rw [h]; field_simp [hM.ne']; ring
  have hanom_iff : (β / (8 * Real.pi * M)) ^ 2 - 1 = 0 ↔ β = 8 * Real.pi * M := by
    have hpos : 0 < 8 * Real.pi * M := by positivity
    have hq_pos : 0 < β / (8 * Real.pi * M) := div_pos hβ hpos
    constructor
    · intro h
      have hsq : (β / (8 * Real.pi * M)) ^ 2 = 1 := by linarith
      have h1' : β / (8 * Real.pi * M) = 1 := by nlinarith
      exact (div_eq_one_iff_eq hpos.ne').mp h1'
    · intro h; rw [h, div_self hpos.ne']; norm_num
  refine ⟨hcirc, ?_, hanom, ?_⟩
  · constructor
    · intro h2pi
      exact hcirc_iff.mp (tendsto_nhds_unique hcirc h2pi)
    · intro hβeq
      rwa [hcirc_iff.mpr hβeq] at hcirc
  · constructor
    · intro h0
      exact hanom_iff.mp (tendsto_nhds_unique hanom h0)
    · intro hβeq
      rwa [hanom_iff.mpr hβeq] at hanom

/-! ## D. Stefan–Boltzmann blackbody evaporation ODE -/

/-- Effective evaporation coefficient `α = σ / (256 π³)` in `dM/dt = -σ A(M) T_H(M)⁴ = -α / M²`
with horizon area `A(M) = 16 π M²` and Hawking temperature `T_H(M) = 1 / (8 π M)`. -/
@[expose] public noncomputable def evaporationRateCoeff (σ : ℝ) : ℝ :=
  σ / (256 * Real.pi ^ 3)

/-- Blackbody evaporation lifetime `t_ev = M₀³ / (3 α) = 256 π³ M₀³ / (3 σ)` for initial mass
`M₀ > 0` and effective Stefan–Boltzmann constant `σ > 0`. -/
@[expose] public noncomputable def evaporationLifetime (σ M₀ : ℝ) : ℝ :=
  256 * Real.pi ^ 3 * M₀ ^ 3 / (3 * σ)

/-- Explicit blackbody evaporation mass trajectory `M(t) = (M₀³ - 3 α t)^{1/3}` on `[0, t_ev]`.
For `t > t_ev` the base `M₀³ - 3 α t` is negative and Mathlib's `Real.rpow` evaluates to
`|q|^{1/3} cos(π / 3) > 0`; those values are not a physical post-evaporation continuation. -/
@[expose] public noncomputable def evaporationMass (σ M₀ t : ℝ) : ℝ :=
  (M₀ ^ 3 - 3 * evaporationRateCoeff σ * t) ^ (3 : ℝ)⁻¹

private lemma evaporation_solution_unique {σ M₀ t : ℝ} (hσ : 0 < σ) (hM₀ : 0 < M₀)
    {N : ℝ → ℝ} (hNcont : ContinuousOn N (Ico 0 (evaporationLifetime σ M₀))) (hN0 : N 0 = M₀)
    (hNode : ∀ s ∈ Ioo 0 (evaporationLifetime σ M₀), 0 < N s ∧
      HasDerivAt N (-(evaporationRateCoeff σ / N s ^ 2)) s)
    (ht : t ∈ Ico 0 (evaporationLifetime σ M₀)) :
    N t = evaporationMass σ M₀ t := by
  set α : ℝ := evaporationRateCoeff σ
  set tev : ℝ := evaporationLifetime σ M₀
  have hpi : 0 < Real.pi := Real.pi_pos
  have hα : 0 < α := by unfold α evaporationRateCoeff; positivity
  have h3α : 3 * α * tev = M₀ ^ 3 := by
    unfold α tev evaporationRateCoeff evaporationLifetime
    field_simp [hpi.ne', hσ.ne']
  have hbase_pos : 0 < M₀ ^ 3 - 3 * α * t := by
    nlinarith [h3α, mul_lt_mul_of_pos_left ht.2 (show 0 < 3 * α by positivity)]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hN0]
    unfold evaporationMass
    rw [mul_zero, sub_zero]
    exact (Real.pow_rpow_inv_natCast hM₀.le (by decide : (3 : ℕ) ≠ 0)).symm
  · let F : ℝ → ℝ := fun s => N s ^ 3 + 3 * α * s
    have hFcont : ContinuousOn F (Icc 0 t) :=
      ((hNcont.mono (Icc_subset_Ico_right ht.2)).pow 3).add
        (continuous_const.mul continuous_id).continuousOn
    have hFderiv : ∀ s ∈ Ioo 0 t, HasDerivAt F 0 s := by
      intro s hs
      have ⟨hNs_pos, hNd⟩ := hNode s ⟨hs.1, lt_trans hs.2 ht.2⟩
      have h1 : HasDerivAt (fun u : ℝ => N u ^ 3)
          (((3 : ℕ) : ℝ) * N s ^ (3 - 1) * (-(α / N s ^ 2))) s := by
        convert hNd.pow 3 using 1
      have h2 : HasDerivAt (fun u : ℝ => 3 * α * u) (3 * α) s := by
        simpa using (hasDerivAt_id s).const_mul (3 * α)
      have hsum := h1.add h2
      have hz : ((3 : ℕ) : ℝ) * N s ^ (3 - 1) * (-(α / N s ^ 2)) + 3 * α = 0 := by
        norm_num
        field_simp [hNs_pos.ne']
        ring
      rwa [hz] at hsum
    have hmono : MonotoneOn F (Icc 0 t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hFcont
        (fun s hs => by rw [interior_Icc] at hs; exact (hFderiv s hs).hasDerivWithinAt)
        (fun _ _ => le_refl 0)
    have hanti : AntitoneOn F (Icc 0 t) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hFcont
        (fun s hs => by rw [interior_Icc] at hs; exact (hFderiv s hs).hasDerivWithinAt)
        (fun _ _ => le_refl 0)
    have hFt : F t = F 0 := le_antisymm
      (hanti (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1)
      (hmono (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1)
    have hN3 : N t ^ 3 = M₀ ^ 3 - 3 * α * t := by
      simp only [F, hN0, mul_zero, add_zero] at hFt
      linarith
    have hNt_nonneg : 0 ≤ N t := by
      have hlt : 0 < N t ^ 3 := by linarith [hbase_pos]
      by_contra hneg
      push Not at hneg
      have : N t ^ 3 ≤ 0 := by nlinarith [sq_nonneg (N t)]
      linarith
    calc
      N t = (N t ^ 3) ^ (3 : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast hNt_nonneg (by decide : (3 : ℕ) ≠ 0)).symm
      _ = evaporationMass σ M₀ t := by rw [hN3]; rfl

/-- **Blackbody evaporation lifetime, uniqueness, and maximality for a Schwarzschild black hole.**

Work in geometric/natural units `G = c = ħ = k_B = 1` with effective Stefan–Boltzmann constant
`σ > 0` and initial mass `M₀ > 0`. Set `A(m) = 16 π m²`, `T_H(m) = 1 / (8 π m)`, and
`t_ev = evaporationLifetime σ M₀ = 256 π³ M₀³ / (3 σ)`. Then:
1. For every `m > 0`, `σ A(m) T_H(m)⁴ = evaporationRateCoeff σ / m²`.
2. `evaporationMass σ M₀` satisfies `M(0) = M₀`, is positive and solves `dM/dt = -σ A(M) T_H(M)⁴`
   on `[0, t_ev)`, and as `t → t_ev⁻` satisfies `M(t) → 0`, `T_H(M(t)) → +∞`, and
   `σ A(M(t)) T_H(M(t))⁴ → +∞`.
3. Uniqueness and maximality: any solution `N` continuous on `[0, t_ev)` with `N(0) = M₀`,
   `N(t) > 0`, and `HasDerivAt N (-σ A(N t) T_H(N t)⁴) t` on `(0, t_ev)` equals
   `evaporationMass σ M₀` on `[0, t_ev)`; moreover, if `N` is continuous on `[0, t_ev]` then
   `N(t_ev) = 0`, so no positive continuous solution extends to `t_ev`.
4. Half-mass time: `evaporationMass σ M₀ ((7 / 8) * t_ev) = M₀ / 2`.
5. Photon-only blackbody constant: for `σ = π² / 60`,
   `evaporationLifetime (π² / 60) M₀ = 5120 π M₀³`.

Source: K. Kassner, *Can. J. Phys.* 97 (2019), 267–276, arXiv:1801.00272v2, Eqs. (27)–(30)
(photon-only blackbody model); D. N. Page, *Phys. Rev. D* 13 (1976), 198–206
(greybody refinement). -/
public theorem evaporation_ode_unique_and_lifetime {σ M₀ : ℝ} (hσ : 0 < σ) (hM₀ : 0 < M₀) :
    let A : ℝ → ℝ := fun m => 16 * Real.pi * m ^ 2
    let TH : ℝ → ℝ := fun m => 1 / (8 * Real.pi * m)
    let tev : ℝ := evaporationLifetime σ M₀
    (∀ m : ℝ, 0 < m → σ * A m * TH m ^ 4 = evaporationRateCoeff σ / m ^ 2) ∧
      evaporationMass σ M₀ 0 = M₀ ∧
      (∀ t ∈ Ico 0 tev,
        0 < evaporationMass σ M₀ t ∧
          HasDerivAt (evaporationMass σ M₀)
            (-(σ * A (evaporationMass σ M₀ t) * TH (evaporationMass σ M₀ t) ^ 4)) t) ∧
      Tendsto (evaporationMass σ M₀) (𝓝[<] tev) (𝓝 0) ∧
      Tendsto (fun t : ℝ => TH (evaporationMass σ M₀ t)) (𝓝[<] tev) atTop ∧
      Tendsto (fun t : ℝ => σ * A (evaporationMass σ M₀ t) * TH (evaporationMass σ M₀ t) ^ 4)
        (𝓝[<] tev) atTop ∧
      (∀ N : ℝ → ℝ, ContinuousOn N (Ico 0 tev) → N 0 = M₀ →
        (∀ t ∈ Ioo 0 tev, 0 < N t ∧ HasDerivAt N (-(σ * A (N t) * TH (N t) ^ 4)) t) →
        ∀ t ∈ Ico 0 tev, N t = evaporationMass σ M₀ t) ∧
      (∀ N : ℝ → ℝ, ContinuousOn N (Icc 0 tev) → N 0 = M₀ →
        (∀ t ∈ Ioo 0 tev, 0 < N t ∧ HasDerivAt N (-(σ * A (N t) * TH (N t) ^ 4)) t) →
        N tev = 0) ∧
      evaporationMass σ M₀ ((7 / 8) * tev) = M₀ / 2 ∧
      evaporationLifetime (Real.pi ^ 2 / 60) M₀ = 5120 * Real.pi * M₀ ^ 3 := by
  dsimp only
  set α : ℝ := evaporationRateCoeff σ
  set tev : ℝ := evaporationLifetime σ M₀
  have hpi : 0 < Real.pi := Real.pi_pos
  have hα : 0 < α := by unfold α evaporationRateCoeff; positivity
  have htev_pos : 0 < tev := by unfold tev evaporationLifetime; positivity
  have h3α : 3 * α * tev = M₀ ^ 3 := by
    unfold α tev evaporationRateCoeff evaporationLifetime
    field_simp [hpi.ne', hσ.ne']
  have hflux : ∀ m : ℝ, 0 < m →
      σ * (16 * Real.pi * m ^ 2) * (1 / (8 * Real.pi * m)) ^ 4 = α / m ^ 2 := by
    intro m hm
    unfold α evaporationRateCoeff
    field_simp [hpi.ne', hm.ne']
    ring
  have hbase_pos : ∀ t : ℝ, t < tev → 0 < M₀ ^ 3 - 3 * α * t := by
    intro t ht
    nlinarith [h3α, mul_lt_mul_of_pos_left ht (show 0 < 3 * α by positivity)]
  have hcube : ∀ t : ℝ, t < tev → evaporationMass σ M₀ t ^ 3 = M₀ ^ 3 - 3 * α * t := by
    intro t ht
    unfold evaporationMass
    exact Real.rpow_inv_natCast_pow (hbase_pos t ht).le (by decide : (3 : ℕ) ≠ 0)
  have htend0 : Tendsto (evaporationMass σ M₀) (𝓝[<] tev) (𝓝 0) := by
    have hcont : Continuous (evaporationMass σ M₀) := by unfold evaporationMass; fun_prop
    have hval : evaporationMass σ M₀ tev = 0 := by
      unfold evaporationMass
      change (M₀ ^ 3 - 3 * α * tev) ^ (3 : ℝ)⁻¹ = 0
      rw [h3α, sub_self, Real.zero_rpow (by norm_num)]
    rw [← hval]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend0_pos : Tendsto (evaporationMass σ M₀) (𝓝[<] tev) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨htend0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Real.rpow_pos_of_pos (hbase_pos t ht) _
  have hT_top : Tendsto (fun t : ℝ => 1 / (8 * Real.pi * evaporationMass σ M₀ t))
      (𝓝[<] tev) atTop := by
    have hinv : Tendsto (fun t : ℝ => (evaporationMass σ M₀ t)⁻¹) (𝓝[<] tev) atTop :=
      tendsto_inv_nhdsGT_zero.comp htend0_pos
    have hmul := (tendsto_const_nhds (x := (8 * Real.pi)⁻¹)).pos_mul_atTop (by positivity) hinv
    refine hmul.congr fun t => ?_
    rw [one_div, ← mul_inv]
  have hL_top : Tendsto (fun t : ℝ =>
      σ * (16 * Real.pi * evaporationMass σ M₀ t ^ 2) *
        (1 / (8 * Real.pi * evaporationMass σ M₀ t)) ^ 4) (𝓝[<] tev) atTop := by
    have hsq0 : Tendsto (fun t : ℝ => evaporationMass σ M₀ t ^ 2) (𝓝[<] tev) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using htend0.pow 2, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact pow_pos (Real.rpow_pos_of_pos (hbase_pos t ht) _) 2
    have hinv : Tendsto (fun t : ℝ => (evaporationMass σ M₀ t ^ 2)⁻¹) (𝓝[<] tev) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsq0
    have hmul := (tendsto_const_nhds (x := α)).pos_mul_atTop hα hinv
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpos : 0 < evaporationMass σ M₀ t := Real.rpow_pos_of_pos (hbase_pos t ht) _
    rw [hflux _ hpos, div_eq_mul_inv]
  have huniq_fn : ∀ N : ℝ → ℝ, ContinuousOn N (Ico 0 tev) → N 0 = M₀ →
      (∀ t ∈ Ioo 0 tev, 0 < N t ∧
        HasDerivAt N (-(σ * (16 * Real.pi * N t ^ 2) * (1 / (8 * Real.pi * N t)) ^ 4)) t) →
      ∀ t ∈ Ico 0 tev, N t = evaporationMass σ M₀ t := by
    intro N hNcont hN0 hNode t ht
    exact evaporation_solution_unique hσ hM₀ hNcont hN0 (fun s hs => by
      have ⟨hp, hd⟩ := hNode s hs
      rw [hflux (N s) hp] at hd
      exact ⟨hp, hd⟩) ht
  refine ⟨hflux, ?_, ?_, htend0, hT_top, hL_top, huniq_fn, ?_, ?_, ?_⟩
  · unfold evaporationMass
    rw [mul_zero, sub_zero]
    exact Real.pow_rpow_inv_natCast hM₀.le (by decide : (3 : ℕ) ≠ 0)
  · intro t ht
    have hb : 0 < M₀ ^ 3 - 3 * α * t := hbase_pos t ht.2
    have hMpos : 0 < evaporationMass σ M₀ t := Real.rpow_pos_of_pos hb _
    refine ⟨hMpos, ?_⟩
    have hlin : HasDerivAt (fun s : ℝ => M₀ ^ 3 - 3 * α * s) (-(3 * α)) t := by
      simpa using ((hasDerivAt_id t).const_mul (3 * α)).const_sub (M₀ ^ 3)
    have hrp := hlin.rpow_const (p := (3 : ℝ)⁻¹) (Or.inl hb.ne')
    change HasDerivAt (evaporationMass σ M₀) _ t at hrp
    set d : ℝ := -(3 * α) * (3 : ℝ)⁻¹ * (M₀ ^ 3 - 3 * α * t) ^ ((3 : ℝ)⁻¹ - 1)
    have hc := (hrp.pow 3).congr_of_eventuallyEq (f₁ := fun s => M₀ ^ 3 - 3 * α * s) (by
      filter_upwards [gt_mem_nhds ht.2] with s hs using (hcube s hs).symm)
    have huniq : ((3 : ℕ) : ℝ) * evaporationMass σ M₀ t ^ (3 - 1) * d = -(3 * α) :=
      hc.unique hlin
    have hd_eq : d = -(α / evaporationMass σ M₀ t ^ 2) := by
      have huniq' : 3 * evaporationMass σ M₀ t ^ 2 * d = -(3 * α) := by simpa using huniq
      rw [eq_neg_iff_add_eq_zero, add_comm]
      have hne : evaporationMass σ M₀ t ^ 2 ≠ 0 := pow_ne_zero 2 hMpos.ne'
      rw [← mul_left_inj' hne, zero_mul, add_mul, div_mul_cancel₀ _ hne]
      linarith
    rw [hflux (evaporationMass σ M₀ t) hMpos, ← hd_eq]
    exact hrp
  · intro N hNcont hN0 hNode
    have heq : ∀ t ∈ Ico 0 tev, N t = evaporationMass σ M₀ t :=
      huniq_fn N (hNcont.mono Ico_subset_Icc_self) hN0 hNode
    have hNlim : Tendsto N (𝓝[<] tev) (𝓝 (N tev)) := by
      have hc := hNcont.continuousWithinAt (right_mem_Icc.mpr htev_pos.le)
      have hmem : Icc 0 tev ∈ 𝓝[<] tev :=
        Ioo_mem_nhdsLT htev_pos |> fun h => Filter.mem_of_superset h Ioo_subset_Icc_self
      exact hc.tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem))
    have hNlim0 : Tendsto N (𝓝[<] tev) (𝓝 0) := by
      refine htend0.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT htev_pos] with t ht
      exact (heq t ⟨ht.1.le, ht.2⟩).symm
    exact tendsto_nhds_unique hNlim hNlim0
  · unfold evaporationMass
    change (M₀ ^ 3 - 3 * α * ((7 / 8) * tev)) ^ (3 : ℝ)⁻¹ = M₀ / 2
    have harg : M₀ ^ 3 - 3 * α * ((7 / 8) * tev) = (M₀ / 2) ^ 3 := by
      have : 3 * α * ((7 / 8) * tev) = (7 / 8) * (3 * α * tev) := by ring
      rw [this, h3α]
      ring
    rw [harg]
    exact Real.pow_rpow_inv_natCast (by positivity) (by decide : (3 : ℕ) ≠ 0)
  · unfold evaporationLifetime
    field_simp [hpi.ne']
    ring

end SchwarzschildNearHorizon
