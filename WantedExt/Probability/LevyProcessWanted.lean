/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Order.Cadlag

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WantedExt.Probability

/-- **Lévy processes** on a filtered probability space `(Ω, P, F)`.

`levyProcess P F hcomplete hright` is the set of real-valued processes
`X = (X_t)_{t ≥ 0}` (time indexed by `ℝ≥0`) that are `F`-adapted and strong Markov,
have càdlàg paths, start from `0` almost surely (`P {ω | X 0 ω = 0} = 1`), and have
stationary independent increments: for `0 ≤ s ≤ t`, the increment `X_t - X_s` is
independent of `F_s` and has the same law as `X_{t - s}`. The strong Markov property
is stated in stopping-time form: for every everywhere-finite `F`-stopping time `τ`
and every lag `t ≥ 0`, the post-`τ` increment `X_{τ + t} - X_τ` is independent of the
stopped σ-algebra `F_τ` and has the same law as `X_t`.

The source requires the filtration naturally enlarged; we record this as completeness
(`F.IsComplete P`) and right continuity (`F.IsRightContinuous`). For `x ∈ ℝ`, `P_x` is
the path-space law `levyProcessLaw X P x` of `x + X` under `P`, and `E_x` is expectation
(integration) against it; `P = P_0` identifies `P` with the path law of `X` itself.

Sources: A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions
for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011,
https://arxiv.org/abs/1104.1280v1, Section 1.1; K. Bichteler, _Stochastic Integration
with Jumps_, Cambridge University Press, 2002, Definition 1.3.38. -/
public def_wanted levyProcess {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (hcomplete : F.IsComplete P) (hright : F.IsRightContinuous) :
    {D : Set (ℝ≥0 → Ω → ℝ) //
      ∀ X : ℝ≥0 → Ω → ℝ, X ∈ D ↔
        Adapted F X ∧
        (∀ ω : Ω, IsCadlag fun t : ℝ≥0 => X t ω) ∧
        P {ω | X 0 ω = 0} = 1 ∧
        (∀ s t : ℝ≥0, s ≤ t →
          Indep (MeasurableSpace.comap (fun ω : Ω => X t ω - X s ω) inferInstance)
            (F s) P) ∧
        (∀ s t : ℝ≥0, s ≤ t →
          P.map (fun ω : Ω => X t ω - X s ω) = P.map (X (t - s))) ∧
        ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ),
          (∀ ω, τ ω ≠ ⊤) →
          ∀ t : ℝ≥0,
            Indep (MeasurableSpace.comap
                (fun ω : Ω => X ((τ ω).untopA + t) ω - X (τ ω).untopA ω)
                inferInstance)
              hτ.measurableSpace P ∧
            P.map (fun ω : Ω => X ((τ ω).untopA + t) ω - X (τ ω).untopA ω) =
              P.map (X t)}

/-- The law `P_x` of the shifted process `x + X` under `P`: the pushforward of `P`
along `ω ↦ fun t => x + X t ω`, as a measure on path space `ℝ≥0 → ℝ`. Expectation
`E_x` is integration against this measure. -/
public noncomputable def levyProcessLaw {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (x : ℝ) : Measure (ℝ≥0 → ℝ) :=
  P.map fun ω t => x + X t ω

end WantedExt.Probability
