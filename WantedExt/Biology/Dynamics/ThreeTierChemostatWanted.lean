/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ThreeTierChemostat
public import Mathlib.Analysis.ODE.Basic

/-!
# Steady states and stability of a three-tiered microbial food web in the chemostat

Statements of Sari and Wade (2017) for the six-dimensional chemostat food-web model of
`Domains.Biology.Dynamics.ThreeTierChemostat` with growth functions that only keep the signs of
their derivatives (hypotheses H1–H7, `Kinetics`; H7 follows from H1–H6): nonnegativity and
boundedness of solutions (Proposition 1), the classification of the steady states (Lemmas 2–4 and
Remark 1) and, for the model without maintenance, their local stability (Propositions 2–4).

Source: T. Sari and M. J. Wade, "Generalised approach to modelling a three-tiered microbial
food-web", Mathematical Biosciences 291 (2017), https://doi.org/10.1016/j.mbs.2017.07.005
(PMC5552901); numbering as in that article: Sections 2–5 and 7, equations (14)–(19), (28)–(34),
(35)–(49), assumptions H1–H8, Proposition 1, Lemmas 1–4, Remark 1, Propositions 2–4 and Table 7.
-/

@[expose] public section

open Set

namespace WantedExt.Biology.Dynamics.ThreeTierChemostatWanted

open Domains.Biology.Dynamics.ThreeTierChemostat

/-- **Solutions are nonnegative and bounded** (Proposition 1; the source calls the proof standard
and omits it). For parameters `ω > 0`, `D > 0`, `aᵢ ≥ 0`, `s₀ⁱⁿ > 0` and an initial state `x₀` with
all six components nonnegative, there is a bound `C`, depending only on the model and on `x₀`, such
that every solution of the chemostat food-web system on an interval `[0, T)` that starts at `x₀`
has all six components nonnegative and at most `C` in absolute value, whatever `T` is; in
particular no solution blows up in finite time. Solutions are integral curves of `vectorField`
with derivatives within `[0, T)`. -/
theorem_wanted solution_nonneg_bounded (k : Kinetics) {ω D a₀ a₁ a₂ s₀in : ℝ}
    (hp : Operating ω D a₀ a₁ a₂ s₀in) {x₀ : Fin 6 → ℝ} (h0 : ∀ i, 0 ≤ x₀ i) :
    ∃ C : ℝ, ∀ (T : ℝ) (x : ℝ → Fin 6 → ℝ),
      IsIntegralCurveOn x (fun _ ↦ vectorField k ω D a₀ a₁ a₂ s₀in) (Ico 0 T) → x 0 = x₀ →
        ∀ t ∈ Ico 0 T, (∀ i, 0 ≤ x t i) ∧ ∀ i, |x t i| ≤ C

/-- **Lemma 2: a steady state with `x₀ = 0` or `x₁ = 0` is washout.** The only (nonnegative)
steady state of the system with `x₀ = 0` or `x₁ = 0` is the washout state `SS₁` (`washout`), for
`ω > 0`, every dilution rate `D > 0`, all maintenance rates `aᵢ ≥ 0` and `s₀ⁱⁿ > 0`. -/
theorem_wanted eq_washout_of_x₀_eq_zero_or_x₁_eq_zero (k : Kinetics) {ω D a₀ a₁ a₂ s₀in : ℝ}
    (hp : Operating ω D a₀ a₁ a₂ s₀in) {x : Fin 6 → ℝ}
    (hx : IsSteadyState k ω D a₀ a₁ a₂ s₀in x) (h : x 0 = 0 ∨ x 1 = 0) :
    x = washout s₀in

/-- **Lemma 2: the washout steady state is always locally stable.** At every dilution rate
`D > 0`, for all maintenance rates `aᵢ ≥ 0`, `ω > 0` and `s₀ⁱⁿ > 0`, every eigenvalue of the
Jacobian matrix at the washout state has negative real part (the source's Jacobian there is
diagonal with entries
`-D - a₀`, `-D - a₁`, `-D - a₂`, `-D`, `-D`, `-D`). -/
theorem_wanted isLinearlyStable_washout (k : Kinetics) {ω D a₀ a₁ a₂ s₀in : ℝ}
    (hp : Operating ω D a₀ a₁ a₂ s₀in) :
    IsLinearlyStable (vectorField k ω D a₀ a₁ a₂ s₀in) (washout s₀in)

/-- **Lemma 3: no `SS₂` steady state if `ω ≥ 1`.** Parameters are those of `Operating`: `ω > 0`,
`D > 0`, `aᵢ ≥ 0`, `s₀ⁱⁿ > 0`. -/
theorem_wanted not_exists_isSS2_of_one_le (k : Kinetics) {ω D a₀ a₁ a₂ s₀in : ℝ}
    (hp : Operating ω D a₀ a₁ a₂ s₀in) (hω : 1 ≤ ω) :
    ¬ ∃ x, IsSS2 k ω D a₀ a₁ a₂ s₀in x

/-- **Lemma 3: existence of `SS₂`.** If `ω < 1`, an `SS₂` steady state (`x₀, x₁ > 0`, `x₂ = 0`)
exists if and only if `D ∈ I₁` (the window of admissible hydrogen concentrations is nonempty)
and `s₀ⁱⁿ ≥ F₁(D)`, the infimum of `ψ(·, D)` on the window. Parameters are those of `Operating`:
`ω > 0`, `D > 0`, `aᵢ ≥ 0`, `s₀ⁱⁿ > 0`. -/
theorem_wanted exists_isSS2_iff (k : Kinetics) {ω D a₀ a₁ a₂ s₀in : ℝ}
    (hp : Operating ω D a₀ a₁ a₂ s₀in) (hω : ω < 1) :
    (∃ x, IsSS2 k ω D a₀ a₁ a₂ s₀in x) ↔ D ∈ I₁ k a₀ a₁ ∧ F₁ k ω a₀ a₁ D ≤ s₀in

/-- **Lemma 3: each solution of `ψ(s₂) = s₀ⁱⁿ` gives an `SS₂` steady state.** If `ω < 1` and
`s₂` lies in the window with `ψ(s₂, D) = s₀ⁱⁿ` (equation (41)), then the point `ss2Point` of
equation (42) is an `SS₂` steady state. Parameters are those of `Operating`: `ω > 0`, `D > 0`,
`aᵢ ≥ 0`, `s₀ⁱⁿ > 0`. -/
theorem_wanted isSS2_ss2Point (k : Kinetics) {ω D a₀ a₁ a₂ s₀in s₂ : ℝ}
    (hp : Operating ω D a₀ a₁ a₂ s₀in) (hω : ω < 1) (hs₂ : s₂ ∈ window k a₀ a₁ D)
    (hψ : psi k ω a₀ a₁ D s₂ = s₀in) :
    IsSS2 k ω D a₀ a₁ a₂ s₀in (ss2Point k D a₀ a₁ s₀in s₂)

/-- **Lemma 3: every `SS₂` steady state arises this way.** Its hydrogen concentration `s₂ = x 5`
lies in the window and solves `ψ(s₂, D) = s₀ⁱⁿ`, and it is the point `ss2Point` of
equation (42). Parameters are those of `Operating`: `ω > 0`, `D > 0`, `aᵢ ≥ 0`, `s₀ⁱⁿ > 0`. -/
theorem_wanted eq_ss2Point_of_isSS2 (k : Kinetics) {ω D a₀ a₁ a₂ s₀in : ℝ}
    (hp : Operating ω D a₀ a₁ a₂ s₀in) {x : Fin 6 → ℝ}
    (hx : IsSS2 k ω D a₀ a₁ a₂ s₀in x) :
    x 5 ∈ window k a₀ a₁ D ∧ psi k ω a₀ a₁ D (x 5) = s₀in ∧
      x = ss2Point k D a₀ a₁ s₀in (x 5)

/-- **Lemma 4: no `SS₃` steady state if `ω ≥ 1`.** Parameters are those of `Operating`: `ω > 0`,
`D > 0`, `aᵢ ≥ 0`, `s₀ⁱⁿ > 0`. -/
theorem_wanted not_exists_isSS3_of_one_le (k : Kinetics) {ω D a₀ a₁ a₂ s₀in : ℝ}
    (hp : Operating ω D a₀ a₁ a₂ s₀in) (hω : 1 ≤ ω) :
    ¬ ∃ x, IsSS3 k ω D a₀ a₁ a₂ s₀in x

/-- **Lemma 4: existence of `SS₃`.** If `ω < 1`, an `SS₃` steady state (`x₀, x₁, x₂ > 0`) exists if
and only if `D ∈ I₂` (the break-even concentration `M₂(D + a₂)` exists and lies in the window) and
`s₀ⁱⁿ > F₂(D) = ψ(M₂(D + a₂), D)`. Parameters are those of `Operating`: `ω > 0`, `D > 0`, `aᵢ ≥ 0`,
`s₀ⁱⁿ > 0`. -/
theorem_wanted exists_isSS3_iff (k : Kinetics) {ω D a₀ a₁ a₂ s₀in : ℝ}
    (hp : Operating ω D a₀ a₁ a₂ s₀in) (hω : ω < 1) :
    (∃ x, IsSS3 k ω D a₀ a₁ a₂ s₀in x) ↔
      D ∈ I₂ k a₀ a₁ a₂ ∧ F₂ k ω a₀ a₁ a₂ D < s₀in

/-- **Lemma 4: the `SS₃` steady state is unique and explicit.** If `ω < 1`, `D ∈ I₂` and
`s₀ⁱⁿ > F₂(D)`, then `ss3Point` (equations (43)–(44), with the break-even concentrations
`s₂ = M₂(D + a₂)`) is an `SS₃` steady state, and it is the only `SS₃` steady state. Parameters are
those of `Operating`: `ω > 0`, `D > 0`, `aᵢ ≥ 0`, `s₀ⁱⁿ > 0`. -/
theorem_wanted isSS3_ss3Point_unique (k : Kinetics) {ω D a₀ a₁ a₂ s₀in : ℝ}
    (hp : Operating ω D a₀ a₁ a₂ s₀in) (hω : ω < 1) (hD : D ∈ I₂ k a₀ a₁ a₂)
    (hF : F₂ k ω a₀ a₁ a₂ D < s₀in) :
    IsSS3 k ω D a₀ a₁ a₂ s₀in (ss3Point k ω D a₀ a₁ a₂ s₀in) ∧
      ∀ x, IsSS3 k ω D a₀ a₁ a₂ s₀in x → x = ss3Point k ω D a₀ a₁ a₂ s₀in

/-- **Remark 1: two solutions of `ψ(s₂) = s₀ⁱⁿ`.** If `0 < ω < 1`, `D > 0`, `a₀, a₁ ≥ 0`, `s̄₂` is
the minimiser of `ψ(·, D)` on the window (hypothesis H8) and `s₀ⁱⁿ > F₁(D)`, then
`ψ(s₂, D) = s₀ⁱⁿ` has exactly two solutions `s₂♭ < s̄₂ < s₂♯` in the window; they give the steady
states `SS₂♭` and `SS₂♯`. -/
theorem_wanted psi_eq_two_solutions (k : Kinetics) {ω D a₀ a₁ s₀in sbar : ℝ} (hω₀ : 0 < ω)
    (hω : ω < 1) (hD : 0 < D) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hmin : IsMinimiser k ω a₀ a₁ D sbar) (hF : F₁ k ω a₀ a₁ D < s₀in) :
    ∃ sFlat sSharp : ℝ, sFlat < sbar ∧ sbar < sSharp ∧
      {s₂ ∈ window k a₀ a₁ D | psi k ω a₀ a₁ D s₂ = s₀in} = {sFlat, sSharp}

/-- **Remark 1: one solution when `s₀ⁱⁿ = F₁(D)`.** Under the same hypotheses
(`0 < ω < 1`, `D > 0`, `a₀, a₁ ≥ 0`, `s̄₂` the minimiser of `ψ(·, D)`), if `s₀ⁱⁿ = F₁(D)` the only
solution of `ψ(s₂, D) = s₀ⁱⁿ` in the window is `s̄₂`: `SS₂♭` and `SS₂♯` coalesce. -/
theorem_wanted psi_eq_unique_solution (k : Kinetics) {ω D a₀ a₁ s₀in sbar : ℝ} (hω₀ : 0 < ω)
    (hω : ω < 1) (hD : 0 < D) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hmin : IsMinimiser k ω a₀ a₁ D sbar) (hF : F₁ k ω a₀ a₁ D = s₀in) :
    {s₂ ∈ window k a₀ a₁ D | psi k ω a₀ a₁ D s₂ = s₀in} = {sbar}

/-- **Proposition 2: stability of `SS₂` without maintenance.** For `a₀ = a₁ = a₂ = 0`, an `SS₂`
steady state `x` is locally stable if and only if `μ₂(s₂) < D` and `∂ψ/∂s₂ (s₂, D) > 0`, where
`s₂ = x 5`. Parameters are those of `Operating` with `a₀ = a₁ = a₂ = 0`: `ω > 0`, `D > 0`,
`s₀ⁱⁿ > 0`. -/
theorem_wanted isLinearlyStable_isSS2_iff (k : Kinetics) {ω D s₀in : ℝ}
    (hp : Operating ω D 0 0 0 s₀in) {x : Fin 6 → ℝ} (hx : IsSS2 k ω D 0 0 0 s₀in x) :
    IsLinearlyStable (vectorField k ω D 0 0 0 s₀in) x ↔
      k.μ₂ (x 5) < D ∧ 0 < deriv (psi k ω 0 0 D) (x 5)

/-- **Proposition 2: `SS₂♭` is always unstable.** For `a₀ = a₁ = a₂ = 0`, `s̄₂` the minimiser of
`ψ(·, D)` (H8) and an `SS₂` steady state with `s₂ < s̄₂`, some eigenvalue of the Jacobian has
positive real part. Parameters are those of `Operating` with `a₀ = a₁ = a₂ = 0`: `ω > 0`, `D > 0`,
`s₀ⁱⁿ > 0`. -/
theorem_wanted isLinearlyUnstable_isSS2_of_lt (k : Kinetics) {ω D s₀in sbar : ℝ}
    (hp : Operating ω D 0 0 0 s₀in) (hmin : IsMinimiser k ω 0 0 D sbar) {x : Fin 6 → ℝ}
    (hx : IsSS2 k ω D 0 0 0 s₀in x) (hlt : x 5 < sbar) :
    IsLinearlyUnstable (vectorField k ω D 0 0 0 s₀in) x

/-- **Proposition 2: stability of `SS₂♯`.** For `a₀ = a₁ = a₂ = 0`, `s̄₂` the minimiser of
`ψ(·, D)` (H8) and an `SS₂` steady state with `s̄₂ < s₂`, the steady state is locally stable if
and only if `μ₂(s₂) < D`. Parameters are those of `Operating` with `a₀ = a₁ = a₂ = 0`: `ω > 0`,
`D > 0`, `s₀ⁱⁿ > 0`. -/
theorem_wanted isLinearlyStable_isSS2_iff_of_gt (k : Kinetics) {ω D s₀in sbar : ℝ}
    (hp : Operating ω D 0 0 0 s₀in) (hmin : IsMinimiser k ω 0 0 D sbar) {x : Fin 6 → ℝ}
    (hx : IsSS2 k ω D 0 0 0 s₀in x) (hgt : sbar < x 5) :
    IsLinearlyStable (vectorField k ω D 0 0 0 s₀in) x ↔ k.μ₂ (x 5) < D

/-- **Proposition 2: `SS₂♯` is unstable when `SS₃` exists.** For `a₀ = a₁ = a₂ = 0`, `s̄₂` the
minimiser of `ψ(·, D)` (H8), an `SS₂` steady state with `s̄₂ < s₂` and an `SS₃` steady state, some
eigenvalue of the Jacobian at the `SS₂` steady state has positive real part.
Parameters are those of `Operating` with `a₀ = a₁ = a₂ = 0`: `ω > 0`, `D > 0`, `s₀ⁱⁿ > 0`. -/
theorem_wanted isLinearlyUnstable_isSS2_of_exists_isSS3 (k : Kinetics) {ω D s₀in sbar : ℝ}
    (hp : Operating ω D 0 0 0 s₀in) (hmin : IsMinimiser k ω 0 0 D sbar) {x : Fin 6 → ℝ}
    (hx : IsSS2 k ω D 0 0 0 s₀in x) (hgt : sbar < x 5)
    (hSS3 : ∃ y, IsSS3 k ω D 0 0 0 s₀in y) :
    IsLinearlyUnstable (vectorField k ω D 0 0 0 s₀in) x

/-- **Proposition 2 and Table 7: stability of `SS₂♯` in terms of `F₂` and `F₃`.** For
`a₀ = a₁ = a₂ = 0`, `D ∈ I₂` (so `F₂(D)` and `F₃(D)` are defined), `s̄₂` the minimiser of `ψ(·, D)`
(H8) and an `SS₂` steady state with `s̄₂ < s₂`, the steady state is locally stable if and only if
`F₃(D) > 0` and `s₀ⁱⁿ < F₂(D)`. (The source's prose states the condition as "`F₃(D) > 0` and
`SS₃` does not exist"; at `s₀ⁱⁿ = F₂(D)` `SS₃` does not exist but `μ₂(s₂) = D` gives a zero
eigenvalue, so this statement follows Table 7 with the strict inequality.) Parameters are those of
`Operating` with `a₀ = a₁ = a₂ = 0`: `ω > 0`, `D > 0`, `s₀ⁱⁿ > 0`. -/
theorem_wanted isLinearlyStable_isSS2_iff_F (k : Kinetics) {ω D s₀in sbar : ℝ}
    (hp : Operating ω D 0 0 0 s₀in) (hD : D ∈ I₂ k 0 0 0) (hmin : IsMinimiser k ω 0 0 D sbar)
    {x : Fin 6 → ℝ} (hx : IsSS2 k ω D 0 0 0 s₀in x) (hgt : sbar < x 5) :
    IsLinearlyStable (vectorField k ω D 0 0 0 s₀in) x ↔
      0 < F₃ k ω 0 0 0 D ∧ s₀in < F₂ k ω 0 0 0 D

/-- **Proposition 3: `SS₃` is stable when `F₃(D) ≥ 0`.** For `a₀ = a₁ = a₂ = 0`, every `SS₃`
steady state at a dilution rate with `F₃(D) ≥ 0` is locally stable. Parameters are those of
`Operating` with `a₀ = a₁ = a₂ = 0`: `ω > 0`, `D > 0`, `s₀ⁱⁿ > 0`. -/
theorem_wanted isLinearlyStable_isSS3_of_nonneg (k : Kinetics) {ω D s₀in : ℝ}
    (hp : Operating ω D 0 0 0 s₀in) {x : Fin 6 → ℝ} (hx : IsSS3 k ω D 0 0 0 s₀in x)
    (hF : 0 ≤ F₃ k ω 0 0 0 D) :
    IsLinearlyStable (vectorField k ω D 0 0 0 s₀in) x

/-- **Proposition 4: stability of `SS₃` when `F₃(D) < 0`.** For `a₀ = a₁ = a₂ = 0`, an `SS₃`
steady state at a dilution rate with `F₃(D) < 0` is locally stable if and only if
`F₄(D, s₀ⁱⁿ) > 0`. Parameters are those of `Operating` with `a₀ = a₁ = a₂ = 0`: `ω > 0`, `D > 0`,
`s₀ⁱⁿ > 0`. -/
theorem_wanted isLinearlyStable_isSS3_iff_F₄ (k : Kinetics) {ω D s₀in : ℝ}
    (hp : Operating ω D 0 0 0 s₀in) {x : Fin 6 → ℝ} (hx : IsSS3 k ω D 0 0 0 s₀in x)
    (hF : F₃ k ω 0 0 0 D < 0) :
    IsLinearlyStable (vectorField k ω D 0 0 0 s₀in) x ↔ 0 < F₄ k ω D s₀in

/-- **Proposition 3: `SS₃` can be unstable near `SS₂♭`.** For `a₀ = a₁ = a₂ = 0`, `0 < ω < 1` and a
dilution rate `D ∈ I₃` (so `D ∈ I₂` and `F₃(D) < 0`), there is `ε > 0` such that for every
`s₀ⁱⁿ` in `(F₂(D), F₂(D) + ε)`, where `SS₃` exists and lies close to `SS₂♭`, every `SS₃` steady
state has an eigenvalue with positive real part. -/
theorem_wanted exists_isLinearlyUnstable_isSS3_near_flat (k : Kinetics) {ω D : ℝ}
    (hω₀ : 0 < ω) (hω : ω < 1) (hD₀ : 0 < D) (hD : D ∈ I₃ k ω 0 0 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s₀in : ℝ, 0 < s₀in → F₂ k ω 0 0 0 D < s₀in →
      s₀in < F₂ k ω 0 0 0 D + ε → ∀ x : Fin 6 → ℝ, IsSS3 k ω D 0 0 0 s₀in x →
        IsLinearlyUnstable (vectorField k ω D 0 0 0 s₀in) x

/-- **Bistability between washout and `SS₂♯`.** For `a₀ = a₁ = a₂ = 0`, `ω < 1`, a dilution rate
`D ∈ I₂` at which `ψ(·, D)` has a minimiser (H8) and `F₃(D) > 0`, and an inflow concentration with
`F₁(D) < s₀ⁱⁿ < F₂(D)`, there is an `SS₂` steady state that is locally stable, and the washout
steady state is locally stable too (Lemma 2, Proposition 2 and Table 7). This is the case
`D ∈ I₂` of Table 7. Parameters are those of `Operating` with `a₀ = a₁ = a₂ = 0`: `ω > 0`,
`D > 0`, `s₀ⁱⁿ > 0`. -/
theorem_wanted exists_isLinearlyStable_isSS2_and_washout (k : Kinetics) {ω D s₀in : ℝ}
    (hp : Operating ω D 0 0 0 s₀in) (hω : ω < 1) (hD : D ∈ I₂ k 0 0 0)
    (hmin : ∃ sbar, IsMinimiser k ω 0 0 D sbar) (hF₃ : 0 < F₃ k ω 0 0 0 D)
    (hF₁ : F₁ k ω 0 0 D < s₀in) (hF₂ : s₀in < F₂ k ω 0 0 0 D) :
    (∃ x : Fin 6 → ℝ, IsSS2 k ω D 0 0 0 s₀in x ∧
        IsLinearlyStable (vectorField k ω D 0 0 0 s₀in) x) ∧
      IsLinearlyStable (vectorField k ω D 0 0 0 s₀in) (washout s₀in)

/-- **Bistability between washout and `SS₃`.** For `a₀ = a₁ = a₂ = 0`, `ω < 1`, a dilution rate
`D ∈ I₂` and an inflow concentration `s₀ⁱⁿ > F₂(D)` with `F₃(D) ≥ 0` or `F₄(D, s₀ⁱⁿ) > 0`, there is
an `SS₃` steady state that is locally stable, and the washout steady state is locally stable too
(Lemma 2, Lemma 4 and Propositions 3 and 4). Parameters are those of `Operating` with
`a₀ = a₁ = a₂ = 0`: `ω > 0`, `D > 0`, `s₀ⁱⁿ > 0`. -/
theorem_wanted exists_isLinearlyStable_isSS3_and_washout (k : Kinetics) {ω D s₀in : ℝ}
    (hp : Operating ω D 0 0 0 s₀in) (hω : ω < 1) (hD : D ∈ I₂ k 0 0 0)
    (hstab : 0 ≤ F₃ k ω 0 0 0 D ∨ 0 < F₄ k ω D s₀in) (hF₂ : F₂ k ω 0 0 0 D < s₀in) :
    (∃ x : Fin 6 → ℝ, IsSS3 k ω D 0 0 0 s₀in x ∧
        IsLinearlyStable (vectorField k ω D 0 0 0 s₀in) x) ∧
      IsLinearlyStable (vectorField k ω D 0 0 0 s₀in) (washout s₀in)

/-- **`F₁(D) ≤ F₂(D)`** (the source, after equation (34)). For `ω < 1`, `D > 0`, `a₀, a₁, a₂ ≥ 0`
and `D ∈ I₂`, the break-even value `F₂(D) = ψ(M₂(D + a₂), D)` is at least the infimum `F₁(D)` of
`ψ(·, D)` on the window. -/
theorem_wanted F₁_le_F₂ (k : Kinetics) {ω D a₀ a₁ a₂ : ℝ} (hω : ω < 1) (hD₀ : 0 < D)
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hD : D ∈ I₂ k a₀ a₁ a₂) :
    F₁ k ω a₀ a₁ D ≤ F₂ k ω a₀ a₁ a₂ D

/-- **When `F₁(D) = F₂(D)`** (the source, after equation (34)). Under the same hypotheses, if
`s̄₂` is the minimiser of `ψ(·, D)` (hypothesis H8), then `F₁(D) = F₂(D)` if and only if
`F₃(D) = 0`, that is, if and only if `M₂(D + a₂) = s̄₂`. -/
theorem_wanted F₁_eq_F₂_iff (k : Kinetics) {ω D a₀ a₁ a₂ sbar : ℝ} (hω : ω < 1) (hD₀ : 0 < D)
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hD : D ∈ I₂ k a₀ a₁ a₂)
    (hmin : IsMinimiser k ω a₀ a₁ D sbar) :
    F₁ k ω a₀ a₁ D = F₂ k ω a₀ a₁ a₂ D ↔ F₃ k ω a₀ a₁ a₂ D = 0

/-- **If `SS₃` exists, so do two `SS₂` steady states** (Remark 1). If `ω < 1`, `s̄₂` is the
minimiser of `ψ(·, D)` (hypothesis H8) and an `SS₃` steady state exists, then there are two
distinct `SS₂` steady states, `SS₂♭` and `SS₂♯`, with `s₂♭ < s̄₂ < s₂♯`. Parameters are those of
`Operating`: `ω > 0`, `D > 0`, `aᵢ ≥ 0`, `s₀ⁱⁿ > 0`. -/
theorem_wanted exists_two_isSS2_of_exists_isSS3 (k : Kinetics) {ω D a₀ a₁ a₂ s₀in sbar : ℝ}
    (hp : Operating ω D a₀ a₁ a₂ s₀in) (hω : ω < 1) (hmin : IsMinimiser k ω a₀ a₁ D sbar)
    (hSS3 : ∃ y, IsSS3 k ω D a₀ a₁ a₂ s₀in y) :
    ∃ sFlat sSharp : ℝ, sFlat < sbar ∧ sbar < sSharp ∧
      IsSS2 k ω D a₀ a₁ a₂ s₀in (ss2Point k D a₀ a₁ s₀in sFlat) ∧
      IsSS2 k ω D a₀ a₁ a₂ s₀in (ss2Point k D a₀ a₁ s₀in sSharp)

/-- **`SS₃` coalesces with `SS₂♭` or `SS₂♯` at `s₀ⁱⁿ = F₂(D)`** (Remark 1). If `ω < 1`,
`D ∈ I₂`, `s̄₂` is the minimiser of `ψ(·, D)` (hypothesis H8) and `s₀ⁱⁿ = F₂(D)`, then the point
`ss3Point` is the `SS₂` point `ss2Point` at `s₂ = M₂(D + a₂)` (its `x₂` vanishes), and `M₂(D + a₂)`
lies left of `s̄₂` (the `SS₂♭` branch) if `F₃(D) < 0` and right of it (the `SS₂♯` branch) if
`F₃(D) > 0`. Parameters are those of `Operating`: `ω > 0`, `D > 0`, `aᵢ ≥ 0`, `s₀ⁱⁿ > 0`. -/
theorem_wanted ss3Point_eq_ss2Point_of_eq_F₂ (k : Kinetics) {ω D a₀ a₁ a₂ s₀in sbar : ℝ}
    (hp : Operating ω D a₀ a₁ a₂ s₀in) (hω : ω < 1) (hD : D ∈ I₂ k a₀ a₁ a₂)
    (hmin : IsMinimiser k ω a₀ a₁ D sbar) (hF : s₀in = F₂ k ω a₀ a₁ a₂ D) :
    ss3Point k ω D a₀ a₁ a₂ s₀in = ss2Point k D a₀ a₁ s₀in (M₂ k (D + a₂)) ∧
      (F₃ k ω a₀ a₁ a₂ D < 0 → M₂ k (D + a₂) < sbar) ∧
      (0 < F₃ k ω a₀ a₁ a₂ D → sbar < M₂ k (D + a₂))

/-- **Bistability between washout and `SS₂♯` for any `D`.** For `a₀ = a₁ = a₂ = 0`, `ω < 1`, a
minimiser `s̄₂` of `ψ(·, D)` (hypothesis H8), `s₀ⁱⁿ > F₁(D)`, and if `μ₂(s₂) < D` at the
`SS₂♯` solution of `ψ(s₂, D) = s₀ⁱⁿ`, there is an `SS₂` steady state that is locally stable, and the
washout steady state is locally stable too (Lemma 2, Remark 1 and Proposition 2). Unlike the
statement for `D ∈ I₂`, this needs no `F₂`, `F₃`. Parameters are those of `Operating` with
`a₀ = a₁ = a₂ = 0`: `ω > 0`, `D > 0`, `s₀ⁱⁿ > 0`. -/
theorem_wanted exists_isLinearlyStable_isSS2_and_washout_of_μ₂_lt (k : Kinetics)
    {ω D s₀in sbar : ℝ} (hp : Operating ω D 0 0 0 s₀in) (hω : ω < 1)
    (hmin : IsMinimiser k ω 0 0 D sbar) (hF₁ : F₁ k ω 0 0 D < s₀in)
    (hμ : ∀ s ∈ window k 0 0 D, sbar < s → psi k ω 0 0 D s = s₀in → k.μ₂ s < D) :
    (∃ x : Fin 6 → ℝ, IsSS2 k ω D 0 0 0 s₀in x ∧
        IsLinearlyStable (vectorField k ω D 0 0 0 s₀in) x) ∧
      IsLinearlyStable (vectorField k ω D 0 0 0 s₀in) (washout s₀in)

/-- **`ψ` is strictly convex for Monod kinetics** (the page's remark that `ψ` is convex for Monod
kinetics, the justification of hypothesis H8). For `Monod.monodKinetics` with positive constants,
`ω < 1`, `D > 0`, `a₀, a₁ ≥ 0` and `D ∈ I₁`, `ψ(·, D)` is strictly convex on the window. -/
theorem_wanted monod_psi_strictConvexOn {m₀ K₀ L₀ m₁ K₁ Kᵢ m₂ K₂ : ℝ} (hm₀ : 0 < m₀)
    (hK₀ : 0 < K₀) (hL₀ : 0 < L₀) (hm₁ : 0 < m₁) (hK₁ : 0 < K₁) (hKᵢ : 0 < Kᵢ) (hm₂ : 0 < m₂)
    (hK₂ : 0 < K₂) {ω D a₀ a₁ : ℝ} (hω : ω < 1) (hD₀ : 0 < D) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hD : D ∈ I₁ (Monod.monodKinetics m₀ K₀ L₀ m₁ K₁ Kᵢ m₂ K₂ hm₀ hK₀ hL₀ hm₁ hK₁ hKᵢ hm₂ hK₂)
      a₀ a₁) :
    StrictConvexOn ℝ
      (window (Monod.monodKinetics m₀ K₀ L₀ m₁ K₁ Kᵢ m₂ K₂ hm₀ hK₀ hL₀ hm₁ hK₁ hKᵢ hm₂ hK₂)
        a₀ a₁ D)
      (psi (Monod.monodKinetics m₀ K₀ L₀ m₁ K₁ Kᵢ m₂ K₂ hm₀ hK₀ hL₀ hm₁ hK₁ hKᵢ hm₂ hK₂)
        ω a₀ a₁ D)

/-- **Monod kinetics satisfy hypothesis H8.** Under the hypotheses of `monod_psi_strictConvexOn`,
`ψ(·, D)` has a minimiser `s̄₂` on the window in the sense of `IsMinimiser`. -/
theorem_wanted monod_exists_isMinimiser {m₀ K₀ L₀ m₁ K₁ Kᵢ m₂ K₂ : ℝ} (hm₀ : 0 < m₀)
    (hK₀ : 0 < K₀) (hL₀ : 0 < L₀) (hm₁ : 0 < m₁) (hK₁ : 0 < K₁) (hKᵢ : 0 < Kᵢ) (hm₂ : 0 < m₂)
    (hK₂ : 0 < K₂) {ω D a₀ a₁ : ℝ} (hω : ω < 1) (hD₀ : 0 < D) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hD : D ∈ I₁ (Monod.monodKinetics m₀ K₀ L₀ m₁ K₁ Kᵢ m₂ K₂ hm₀ hK₀ hL₀ hm₁ hK₁ hKᵢ hm₂ hK₂)
      a₀ a₁) :
    ∃ sbar : ℝ,
      IsMinimiser (Monod.monodKinetics m₀ K₀ L₀ m₁ K₁ Kᵢ m₂ K₂ hm₀ hK₀ hL₀ hm₁ hK₁ hKᵢ hm₂ hK₂)
        ω a₀ a₁ D sbar

end WantedExt.Biology.Dynamics.ThreeTierChemostatWanted
