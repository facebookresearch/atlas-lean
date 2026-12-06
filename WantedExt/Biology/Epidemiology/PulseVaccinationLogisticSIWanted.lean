/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PulseVaccinationLogisticSI
public import Batteries.Util.ProofWanted

/-!
# Global dynamics of the pulse-vaccinated SI model with logistic susceptibles

Wanted statements of Theorem A of Maurício de Carvalho and Rodrigues (2024) for the system
`Domains.Biology.Epidemiology.PulseVaccinationLogisticSI.Params.IsSolution` (their system (8)),
for parameters `A, β₀, σ + g > 0` with `S_c < A`, a period `T > 0` and solutions that are
nonnegative on `[0, ∞)`:

* `tendsto_diseaseFree_of_p₂_lt`: for `p₂(T) < p < p₁(T)`, every such solution with `S(0) > 0`
  satisfies `S(t) - 𝒮(t) → 0` and `I(t) → 0` (Theorem A (3)).
* `permanent_of_lt_p₂`: for `0 < p < p₂(T)`, there are constants `0 < c₁`, `0 < c₂`, `C₁`, `C₂`,
  the same for all such solutions with `S(0) > 0` and `I(0) > 0`, with
  `c₁ ≤ S(t) ≤ C₁` and `c₂ ≤ I(t) ≤ C₂` for all large `t` (the permanence in Theorem A (4)).
  The time from which the bounds hold may depend on the solution.
* `tendsto_endemic_of_p_eq_zero`: for `p = 0`, every such solution with `S(0) > 0` and
  `I(0) > 0` tends to the endemic equilibrium `(S_c, (A - S_c) / β₀)` (Theorem A (5)).

The proved part of Theorem A, Lemmas 3 and 5–8 and the Floquet computations of Proposition 3 are
in `Domains.Biology.Epidemiology.PulseVaccinationLogisticSI`.

## References

* J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
  dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4 (Definition 3
  and Theorem A) and Sections 9–10.
-/

@[expose] public section

open Filter Topology
open Domains.Biology.Epidemiology.PulseVaccinationLogisticSI

namespace WantedExt.Biology.Epidemiology.PulseVaccinationLogisticSIWanted

/-- **Theorem A (3): global convergence to the disease-free periodic solution.** For
`A, β₀, σ + g, T > 0`, `S_c < A` and `p₂(T) < p < p₁(T)`, every solution `(S, I)` that is
nonnegative on `[0, ∞)` and has `S(0) > 0` satisfies `S(t) - 𝒮(t) → 0` and `I(t) → 0` as `t → ∞`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4, Theorem A (3), and
Section 9. -/
theorem_wanted tendsto_diseaseFree_of_p₂_lt (P : Params) {T p : ℝ} (hA : 0 < P.A)
    (hβ : 0 < P.β₀) (hσg : 0 < P.σ + P.g) (hc : P.criticalLevel < P.A) (hT : 0 < T)
    (hp₂ : P.p₂ T < p) (hp₁ : p < P.p₁ T) {S I : ℝ → ℝ} (h : P.IsSolution T p S I)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (hS0 : 0 < S 0) :
    Tendsto (fun t => S t - P.diseaseFree T p t) atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0)

/-- **Theorem A (4): permanence below the transcritical curve.** For `A, β₀, σ + g, T > 0`,
`S_c < A` and `0 < p < p₂(T)`, there are constants `c₁ > 0`, `c₂ > 0`, `C₁` and `C₂` such that every
solution `(S, I)` that is nonnegative on `[0, ∞)` and has `S(0) > 0` and `I(0) > 0` eventually
satisfies `c₁ ≤ S(t) ≤ C₁` and `c₂ ≤ I(t) ≤ C₂`; the time from which these bounds hold may depend on
the solution.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4, Definition 3 (2)
and Theorem A (4), and Section 10. -/
theorem_wanted permanent_of_lt_p₂ (P : Params) {T p : ℝ} (hA : 0 < P.A) (hβ : 0 < P.β₀)
    (hσg : 0 < P.σ + P.g) (hc : P.criticalLevel < P.A) (hT : 0 < T) (hp0 : 0 < p)
    (hp₂ : p < P.p₂ T) :
    ∃ c₁ c₂ C₁ C₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ S I : ℝ → ℝ, P.IsSolution T p S I →
      (∀ t, 0 ≤ t → 0 ≤ S t) → (∀ t, 0 ≤ t → 0 ≤ I t) → 0 < S 0 → 0 < I 0 →
        ∀ᶠ t in atTop, c₁ ≤ S t ∧ S t ≤ C₁ ∧ c₂ ≤ I t ∧ I t ≤ C₂

/-- **Theorem A (5): convergence to the endemic equilibrium without vaccination.** For
`A, β₀, σ + g, T > 0`, `S_c < A` and `p = 0`, every solution `(S, I)` that is nonnegative on
`[0, ∞)` and has `S(0) > 0` and `I(0) > 0` tends to the endemic equilibrium `(S_c, (A - S_c) / β₀)`
of Eq. (7).

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.3, Eq. (7), and
Section 3.4, Theorem A (5). -/
theorem_wanted tendsto_endemic_of_p_eq_zero (P : Params) {T : ℝ} (hA : 0 < P.A)
    (hβ : 0 < P.β₀) (hσg : 0 < P.σ + P.g) (hc : P.criticalLevel < P.A) (hT : 0 < T)
    {S I : ℝ → ℝ} (h : P.IsSolution T 0 S I) (hS : ∀ t, 0 ≤ t → 0 ≤ S t)
    (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (hS0 : 0 < S 0) (hI0 : 0 < I 0) :
    Tendsto S atTop (𝓝 P.criticalLevel) ∧
      Tendsto I atTop (𝓝 ((P.A - P.criticalLevel) / P.β₀))

end WantedExt.Biology.Epidemiology.PulseVaccinationLogisticSIWanted
