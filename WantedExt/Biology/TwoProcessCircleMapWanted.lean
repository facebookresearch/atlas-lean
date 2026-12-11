/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Bounds.Defs

/-! # Circle map of the two-process model of sleep regulation -/

@[expose] public section

namespace WantedExt.Biology.TwoProcessCircleMapWanted

/-- The threshold $H_0 + a \sin(2\pi t)$ at time `t`, with baseline `H₀`, circadian amplitude `a`
and circadian period one. -/
noncomputable def threshold (H₀ a t : ℝ) : ℝ :=
  H₀ + a * Real.sin (2 * Real.pi * t)

/-- Sleep pressure at time `t` in a sleep that starts at time `t₀` on the upper threshold
(baseline $H_0^+ =$ `H₀plus`, amplitude `a`, time constant `χs`):
$\mathrm{threshold}(H_0^+, a, t_0) \exp((t_0 - t) / \chi_s)$. For a time constant $\chi_s > 0$ it
tends to the sleep asymptote zero as `t` grows. -/
noncomputable def sleepPressure (χs a H₀plus t t₀ : ℝ) : ℝ :=
  threshold H₀plus a t₀ * Real.exp ((t₀ - t) / χs)

/-- Wake pressure at time `t` in a wake that starts at time `t₀` on the lower threshold
(baseline $H_0^- =$ `H₀minus`, amplitude `a`, time constant `χw`):
$1 - (1 - \mathrm{threshold}(H_0^-, a, t_0)) \exp((t_0 - t) / \chi_w)$. For a time constant
$\chi_w > 0$ it tends to the wake asymptote one as `t` grows. -/
noncomputable def wakePressure (χw a H₀minus t t₀ : ℝ) : ℝ :=
  1 - (1 - threshold H₀minus a t₀) * Real.exp ((t₀ - t) / χw)

/-- The next sleep onset follows the down map and then the up map. -/
def sleepMap (Td Tu : ℝ → ℝ) : ℝ → ℝ :=
  Tu ∘ Td

/-- The sleep map modulo one on the half-open interval representing $\mathbb{R} / \mathbb{Z}$. -/
noncomputable def circleMap (Td Tu : ℝ → ℝ) :
    Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1 :=
  fun t₀ => ⟨Int.fract (sleepMap Td Tu t₀),
    Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- A periodic orbit has `p` sleeps in `q` days, with no earlier natural-number displacement. -/
def IsPeriodicOrbit (Td Tu : ℝ → ℝ) (p q : ℕ) (t₀ : ℝ) : Prop :=
  0 < p ∧ 0 < q ∧
    (sleepMap Td Tu)^[p] t₀ = t₀ + (q : ℝ) ∧
    ∀ j : ℕ, 1 ≤ j → j < p →
      (sleepMap Td Tu)^[j] t₀ - t₀ ∉ Set.range (fun n : ℕ => (n : ℝ))

/-- **Down and up maps of the two-process model of sleep regulation.**
The normalized two-process model has down and up maps selecting the first threshold
hits strictly after each starting time. Time has circadian period one, and sleep and wake
pressure have asymptotes zero and one. The thresholds are $H_0^{\pm} + a \sin(2\pi t)$ at time
$t$, for baselines $H_0^- =$ `H₀minus` and $H_0^+ =$ `H₀plus` and amplitude $a$, with positive
time constants, nonnegative amplitude (including zero), and $a < H_0^- < H_0^+ < 1 - a$. No
monotonicity or continuity of the maps is assumed.

Source: M. P. Bailey, G. Derks and A. C. Skeldon, "Circle maps with gaps: Understanding
the dynamics of the two-process model for sleep–wake regulation", European Journal of
Applied Mathematics 29(5) (2018), 845–868, Sections 2.1–2.2, equations (2.1)–(2.5),
https://doi.org/10.1017/s0956792518000190. -/
public def_wanted two_process_circle_map (χs χw a H₀minus H₀plus : ℝ)
    (hχs : 0 < χs) (hχw : 0 < χw) (ha : 0 ≤ a)
    (hminus : a < H₀minus) (hgap : H₀minus < H₀plus) (hplus : H₀plus < 1 - a) :
    {maps : (ℝ → ℝ) × (ℝ → ℝ) //
      (∀ t₀ : ℝ, IsLeast
        {t : ℝ | t₀ < t ∧ sleepPressure χs a H₀plus t t₀ = threshold H₀minus a t}
        (maps.1 t₀)) ∧
      (∀ t₀ : ℝ, IsLeast
        {t : ℝ | t₀ < t ∧ wakePressure χw a H₀minus t t₀ = threshold H₀plus a t}
        (maps.2 t₀))}

end WantedExt.Biology.TwoProcessCircleMapWanted
