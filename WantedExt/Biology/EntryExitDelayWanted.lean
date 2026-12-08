/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace WantedExt.Biology.EntryExitDelayWanted

open Filter Set Topology

abbrev State := ℝ × ℝ × ℝ

structure Params where
  βn : ℝ
  βa : ℝ
  γ : ℝ
  mn : ℝ
  ma : ℝ
  k : ℝ

noncomputable def criticalInfection (p : Params) : ℝ :=
  p.k / (p.mn - p.ma)

def Admissible (p : Params) : Prop :=
  0 < p.γ ∧ 0 < p.βa ∧ p.βa < p.βn ∧ p.βa / p.γ < 1 ∧ 1 < p.βn / p.γ ∧
    0 < p.ma ∧ p.ma < p.mn ∧ 0 < p.k ∧ criticalInfection p < 1

def Initial (p : Params) (z₀ : State) : Prop :=
  0 < z₀.1 ∧ 0 < z₀.2.1 ∧ z₀.1 + z₀.2.1 ≤ 1 ∧
    z₀.2.1 ≠ criticalInfection p ∧ 0 < z₀.2.2 ∧ z₀.2.2 < 1

/-- The behavior coordinate of a sheet: 1 on the normal-behavior sheet `x = 1`
(`b = true`) and 0 on the altered-behavior sheet `x = 0` (`b = false`). -/
def sheetValue (b : Bool) : ℝ := if b then 1 else 0

def sheetTransmission (p : Params) (b : Bool) : ℝ := if b then p.βn else p.βa

/-- The full slow-time vector field at `(S, I, x)`: `(-β * S * I, β * S * I - γ * I,
x * (1 - x) * (βa - βn) * I + x * (1 - x) * (k - (mn - ma) * I) / ε)` with mean
transmission rate `β = βn * x + βa * (1 - x)`, including both terms in the behavioral
equation. -/
noncomputable def fullField (p : Params) (ε : ℝ) (z : State) : State :=
  let β := p.βn * z.2.2 + p.βa * (1 - z.2.2)
  (-β * z.1 * z.2.1,
    β * z.1 * z.2.1 - p.γ * z.2.1,
    z.2.2 * (1 - z.2.2) * (p.βa - p.βn) * z.2.1 +
      z.2.2 * (1 - z.2.2) * (p.k - (p.mn - p.ma) * z.2.1) / ε)

/-- The entry–exit integral `∫ s in 0..t, (k - (mn - ma) * I s)` along the slow arc
`u`, where `I s = (u s).2` is its infective coordinate (Schecter's (27)); on the
normal-behavior sheet his (29) is its negative, with the same zeros, so reversing its sign
there leaves its return times unchanged. -/
noncomputable def entryExit (p : Params) (u : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (p.k - (p.mn - p.ma) * (u s).2)

/-- A singular chain from `(S₀, I₀)` with `n` sheet departures: slow SIR arcs `arc j`,
`j ≤ n`, on alternating sheets `sheet j`, starting at `(S₀, I₀)`; each arc entered on its
attracting side (`I < I_c` on the normal-behavior sheet, `I > I_c` on the altered-behavior
sheet); each arc `j < n` lasts a positive time `duration j` and exits at the first positive
zero of the entry–exit integral with infective fraction off the threshold, then hands off to
the next arc on the opposite sheet; the terminal arc lies on the normal-behavior sheet, has
no further zero of the entry–exit integral, and tends to `(Sf, 0)`. Each slow arc solves the
classical SIR system with its sheet's transmission rate (`βn` on the normal-behavior sheet,
`βa` on the altered-behavior sheet), recovery rate `γ`, and removed fraction `1 - S - I`. -/
structure SingularChain (p : Params) (z₀ : State) (Sf : ℝ) where
  n : ℕ
  sheet : ℕ → Bool
  arc : ℕ → ℝ → ℝ × ℝ
  duration : ℕ → ℝ
  slow : ∀ j, j ≤ n →
    MathlibExt.Biology.Epidemiology.SIR.IsSolution (sheetTransmission p (sheet j)) p.γ 1
      (fun t => (arc j t).1) (fun t => (arc j t).2)
      (fun t => 1 - (arc j t).1 - (arc j t).2)
  initial : arc 0 0 = (z₀.1, z₀.2.1)
  entry_attracting : ∀ j, j ≤ n →
    if sheet j then (arc j 0).2 < criticalInfection p
    else criticalInfection p < (arc j 0).2
  duration_pos : ∀ j, j < n → 0 < duration j
  return_zero : ∀ j, j < n → entryExit p (arc j) (duration j) = 0
  first_return : ∀ j, j < n → ∀ t, 0 < t → t < duration j → entryExit p (arc j) t ≠ 0
  nondegenerate : ∀ j, j < n → (arc j (duration j)).2 ≠ criticalInfection p
  matching : ∀ j, j < n → arc (j + 1) 0 = arc j (duration j)
  alternating : ∀ j, j < n → sheet (j + 1) = !(sheet j)
  terminal_sheet : sheet n = true
  terminal_no_return : ∀ t, 0 < t → entryExit p (arc n) t ≠ 0
  terminal_limit : Tendsto (arc n) atTop (𝓝 (Sf, 0))

def liftToSheet (u : ℝ × ℝ) (b : Bool) : State :=
  (u.1, u.2, sheetValue b)

/-- The vertical segment over `u`: the set of states `(S, I, x)` with `(S, I) = u` and
`x` in the closed interval between `a` and `b`. -/
def verticalSegment (u : ℝ × ℝ) (a b : ℝ) : Set State :=
  {z | (z.1, z.2.1) = u ∧ z.2.2 ∈ Icc (min a b) (max a b)}

/-- The singular orbit as an unparametrized trace: the initial fast segment over
`(S₀, I₀)` from `x₀` to the first sheet's behavior coordinate, for each `j < n` the slow
arc `j` lifted to its sheet over `[0, duration j]` together with the sheet-switching
vertical segment over its exit point from `x = 0` to `x = 1`, the terminal slow arc lifted
to the normal-behavior sheet (`x = 1`) over `t ≥ 0`, and the epidemic endpoint `(Sf, 0, 1)`. -/
noncomputable def singularOrbit (p : Params) (z₀ : State) (Sf : ℝ)
    (c : SingularChain p z₀ Sf) : Set State :=
  verticalSegment (z₀.1, z₀.2.1) z₀.2.2 (sheetValue (c.sheet 0)) ∪
    {z | ∃ j, j < c.n ∧
      (z ∈ (fun t => liftToSheet (c.arc j t) (c.sheet j)) '' Icc 0 (c.duration j) ∨
        z ∈ verticalSegment (c.arc j (c.duration j)) 0 1)} ∪
    (fun t => liftToSheet (c.arc c.n t) true) '' Ici 0 ∪ {(Sf, 0, 1)}

/-- **Entry–exit delay convergence.** For admissible parameters — `γ > 0`, `0 < βa < βn`
with `βa / γ < 1 < βn / γ`, `mn > ma > 0`, `k > 0` and threshold `I_c = k / (mn - ma) < 1`
— and an initial state `(S₀, I₀, x₀)` with `S₀ > 0`, `I₀ > 0`, `S₀ + I₀ ≤ 1`, `I₀ ≠ I_c`
and `0 < x₀ < 1`, suppose the alternating singular construction has finitely many
nondegenerate sheet departures and a terminal normal-behavior SIR arc tending to `(Sf, 0)`.
Then the full-system orbit tends to the singular trace as `ε → 0⁺`, and the final susceptible
fraction exists for each `ε > 0` and tends to `Sf`.

Orbit convergence means Hausdorff extended distance tends to zero for the closures of the
forward traces, including the vertical fast segments and the limiting epidemic endpoint.
This avoids assigning slow-time durations to fast jumps. The entry–exit root at time zero is
excluded, and termination means an asymptotic epidemic limit, not finite-time extinction.
The source states the limit of the orbit, an equilibrium `(S_f^ε, 0, 1)`, for small `ε > 0`
only.

Source: S. Schecter, "Geometric singular perturbation theory analysis of an epidemic model
with spontaneous human behavioral change", Journal of Mathematical Biology (2021),
Sections 2–5, models (7)–(12), entry–exit integral (27), Proposition 1 and Theorem 1,
https://doi.org/10.1007/s00285-021-01605-2. -/
public theorem_wanted orbit_and_final_size_converge (p : Params) (hp : Admissible p)
    (z₀ : State) (hz₀ : Initial p z₀) (Sf : ℝ) (c : SingularChain p z₀ Sf)
    (q : ℝ → ℝ → State)
    (hq : ∀ ε, 0 < ε →
      IsIntegralCurveOn (q ε) (fun _ => fullField p ε) (Ici 0) ∧ q ε 0 = z₀) :
    Tendsto (fun ε => Metric.hausdorffEDist (closure (q ε '' Ici 0))
      (closure (singularOrbit p z₀ Sf c))) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ∃ finalS : ℝ → ℝ,
      (∀ ε, 0 < ε → Tendsto (fun t => (q ε t).1) atTop (𝓝 (finalS ε))) ∧
      Tendsto finalS (𝓝[>] (0 : ℝ)) (𝓝 Sf)

end WantedExt.Biology.EntryExitDelayWanted
