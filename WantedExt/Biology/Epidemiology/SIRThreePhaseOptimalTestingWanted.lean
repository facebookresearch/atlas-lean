/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIRThreePhaseOptimalTesting

/-! # Three-phase optimal testing up to herd immunity -/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SIRTesting

open Convexity Domains.Biology.Epidemiology.SIRTesting Set

/-- For continuous, nonnegative, non-increasing transmission `β`, positive recovery `γ`,
`sensitivity η ∈ (0,1]`, and initially positive undetected prevalence at or below the cap
`cap ≤ 1`, there exists a feasible control minimizing total testing on `[0,∞)`. It uses
no tests before `a`, with undetected prevalence strictly below the cap; on `[a,h)` it
holds prevalence at the cap by testing at `(β(t) s(t) - γ) / η`; from `h` on it stops.
The boundary interval may be empty (`a = h`), so a nonbinding cap does not imply a cap hit.
The cost is finite, and positive cost implies prevalence is at the cap at `h`.

`h` is the first nonnegative time with `β(t) s(t) ≤ γ`; equality holds there if the initial
state is at or above threshold. An initially subcritical state already satisfies the inequality
at time zero. No feasible trajectory from the same initial state reaches this region earlier.
Optimality specifies one representative of the testing rate, not pointwise uniqueness among
controls that can differ on a set of measure zero.

Source: D. Acemoglu, A. Fallah, A. Giometto, D. Huttenlocher, A. Ozdaglar, F. Parise and
S. Pattathil, *Optimal adaptive testing for epidemic control: Combining molecular and serology
tests*, Automatica 160 (2024), 111391, Theorem 1 and Appendix A, Lemmas 5–8.
https://doi.org/10.1016/j.automatica.2023.111391 -/
public theorem_wanted exists_threePhase_optimal_testing (β : ℝ → ℝ) (γ η cap : ℝ)
    (x₀ : StdSimplex ℝ (Fin 4)) :
    ContinuousOn β (Ici 0) → AntitoneOn β (Ici 0) → (∀ t, 0 ≤ t → 0 ≤ β t) →
    0 < γ → η ∈ Ioc 0 1 → x₀.weights 1 ∈ Ioc 0 cap → cap ≤ 1 →
    ∃ (θ : ℝ → ℝ) (x : ℝ → StdSimplex ℝ (Fin 4)) (a h : ℝ),
      IsFeasible β γ η cap x₀ θ x ∧ a ∈ Icc 0 h ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ β t * (x t).weights 0 ≤ γ} h ∧
      (γ ≤ β 0 * x₀.weights 0 → β h * (x h).weights 0 = γ) ∧
      (∀ t ∈ Ico 0 a, (x t).weights 1 < cap ∧ θ t = 0) ∧
      (∀ t ∈ Ico a h, (x t).weights 1 = cap ∧ θ t = (β t * (x t).weights 0 - γ) / η) ∧
      (∀ t, h ≤ t → θ t = 0) ∧ testingCost θ < ⊤ ∧
      (0 < testingCost θ → (x h).weights 1 = cap) ∧
      ∀ (θ' : ℝ → ℝ) (y : ℝ → StdSimplex ℝ (Fin 4)), IsFeasible β γ η cap x₀ θ' y →
        testingCost θ ≤ testingCost θ' ∧ ∀ t, 0 ≤ t → β t * (y t).weights 0 ≤ γ → h ≤ t

end WantedExt.Biology.Epidemiology.SIRTesting
