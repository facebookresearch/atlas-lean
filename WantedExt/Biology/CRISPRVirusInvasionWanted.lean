/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

namespace WantedExt.Biology.CRISPRVirusInvasionWanted

open Filter Topology

/-- A state `(x, y, z) ∈ ℝ³`: the densities `x` of immune hosts, `y` of sensitive hosts and `z`
of viruses, in that order. -/
abbrev State := ℝ × ℝ × ℝ

/-- The biological state space `{(x, y, z) ∈ ℝ³ : x ≥ 0, y ≥ 0, z ≥ 0}`: all three densities
are nonnegative. -/
def biologicalStates : Set State :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2}

/-- The vector field of Model (1) at `(x, y, z)`, with immune-host immunity `p` evaluated at the
virus density `z`:
`ẋ = x (1 - l - a (x + y)) - b x z (1 - p(z)) + e s y z`,
`ẏ = y + l x - a y (x + y) - b y z (1 - s) - e s y z`,
`ż = z (-d + b M (x (1 - p(z)) + y (1 - s)) - b (x p(z) + y s))`,
for crowding coefficient `a`, encounter rate `b`, virus death rate `d`, immunity acquisition rate
`e`, immunity decay rate `l`, burst size `M` and innate immunity `s`. -/
noncomputable def field (a b d e l M s : ℝ) (p : ℝ → ℝ) (q : State) : State :=
  let x := q.1
  let y := q.2.1
  let z := q.2.2
  (x * (1 - l - a * (x + y)) - b * x * z * (1 - p z) + e * s * y * z,
    y + l * x - a * y * (x + y) - b * y * z * (1 - s) - e * s * y * z,
    z * (-d + b * M * (x * (1 - p z) + y * (1 - s)) - b * (x * p z + y * s)))

/-- `q` is a solution of `q' = F(q)` on the time set `I` (an integral curve of `F` on `I`) and
`q(t)` lies in the biological state space for every `t ∈ I`. -/
def IsSolutionOn (F : State → State) (q : ℝ → State) (I : Set ℝ) : Prop :=
  IsIntegralCurveOn q (fun _ => F) I ∧ ∀ t ∈ I, q t ∈ biologicalStates

/-- Lyapunov stability of `q₀` relative to the nonnegative orthant, tested on every finite
forward solution interval: for every `ε > 0` there is `δ > 0` such that, for every `T ≥ 0` and
every solution `q` on `[0, T]` that stays in the orthant with `d(q(0), q₀) < δ`, we have
`d(q(t), q₀) < ε` for all `t ∈ [0, T]`, where `d` is the maximum of the coordinate distances. -/
def IsLyapunovStable (F : State → State) (q₀ : State) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ T : ℝ, 0 ≤ T → ∀ q : ℝ → State,
    IsSolutionOn F q (Set.Icc 0 T) → dist (q 0) q₀ < δ →
      ∀ t ∈ Set.Icc 0 T, dist (q t) q₀ < ε

/-- Asymptotic stability of `q₀` relative to the nonnegative orthant: `q₀` lies in the orthant,
`F(q₀) = 0`, `q₀` is Lyapunov stable, and there is `δ > 0` such that every initial state `u` in
the orthant with `d(u, q₀) < δ` (`d` the maximum of the coordinate distances) has at least one
solution on `[0, ∞)` staying in the orthant, and every such solution tends to `q₀` as `t → ∞`. -/
def IsAsymptoticallyStable (F : State → State) (q₀ : State) : Prop :=
  q₀ ∈ biologicalStates ∧ F q₀ = 0 ∧ IsLyapunovStable F q₀ ∧
    ∃ δ > 0, ∀ u ∈ biologicalStates, dist u q₀ < δ →
      (∃ q : ℝ → State, q 0 = u ∧ IsSolutionOn F q (Set.Ici 0)) ∧
      ∀ q : ℝ → State, q 0 = u → IsSolutionOn F q (Set.Ici 0) →
        Tendsto q atTop (𝓝 q₀)

/-- **Trivial and virus-free equilibria.** Let `a ≥ 0`. The origin is an equilibrium and is
Lyapunov unstable. For `a > 0`, the sensitive-host-only equilibrium `(0, 1 / a, 0)` exists. It is
asymptotically stable, for `l > 0`, below `M = (d * a + b * s) / (b * (1 - s))` and Lyapunov
unstable above that threshold. Both inequalities are strict; no classification is asserted at
equality.

The stability clauses make the biological rate assumptions explicit: nonnegative acquisition
and death rates, decay rate and burst size, positive encounter rate, and `0 ≤ s < 1`. Positive
`l` is required for the eigenvalue `-l < 0`; `b > 0` and `s < 1` make the displayed threshold
well-defined. The immunity is either constant with `s ≤ p ≤ 1`, or the virus-dependent immunity
`p(z) = (1 - s) * exp(-k * z) + s` with `k > 0`. Stability is relative to the closed nonnegative
orthant.

Source: F. S. Berezovskaya, Y. I. Wolf, E. V. Koonin and G. P. Karev,
"Pseudo-chaotic oscillations in CRISPR-virus coevolution predicted by bifurcation analysis",
Biological Direct 9:13 (2014), Model (1), immunity function (3), and Statement 1,
https://doi.org/10.1186/1745-6150-9-13. -/
public theorem_wanted equilibrium_classification (a b d e l M s : ℝ) (p : ℝ → ℝ)
    (ha : 0 ≤ a) :
    field a b d e l M s p 0 = 0 ∧
    ¬ IsLyapunovStable (field a b d e l M s p) 0 ∧
    ∀ (ha_pos : 0 < a),
      field a b d e l M s p (0, 1 / a, 0) = 0 ∧
      ∀ (hl : 0 ≤ l) (he : 0 ≤ e) (hd : 0 ≤ d) (hM : 0 ≤ M) (hb : 0 < b)
        (hs : 0 ≤ s) (hs_lt : s < 1)
        (hp : (∃ p₀ : ℝ, s ≤ p₀ ∧ p₀ ≤ 1 ∧ p = fun _ => p₀) ∨
          (∃ k : ℝ, 0 < k ∧ p = fun z => (1 - s) * Real.exp (-k * z) + s)),
        (∀ (hl_pos : 0 < l), M < (d * a + b * s) / (b * (1 - s)) →
          IsAsymptoticallyStable (field a b d e l M s p) (0, 1 / a, 0)) ∧
        ((d * a + b * s) / (b * (1 - s)) < M →
          ¬ IsLyapunovStable (field a b d e l M s p) (0, 1 / a, 0))

end WantedExt.Biology.CRISPRVirusInvasionWanted
