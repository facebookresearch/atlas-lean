/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.StructuredSweepFixation
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Fixation time of a strongly beneficial allele across colonies

Greven, Pfaffelhuber, Pokalyuk and Wakolbinger study the frequencies `X ∈ [0, 1]^d` of a
beneficial allele in `d` colonies, solving the interacting Wright–Fisher diffusions (2.1) with
selection coefficient `α > 0`, migration coefficient `μ > 0`, an irreducible matrix `b` of
backward migration rates and equilibrium weights `ρ`. The model, its generator, the fixation
probability, the conditioned drift (2.5), the ancestral selection graph and the two epidemic
processes are set up, and their algebraic parts proved, in
`Domains.Biology.PopulationGenetics.StructuredSweepFixation`. This file states the analytic
results of Sections 2 and 3 of the paper:

* the fixation probability (2.4) and the identification of the system conditioned on fixation
  with (2.5);
* Theorem 1: well-posedness of (2.5) away from `0`, existence of the solutions with founder in
  colony `ι`, their extremality, and the decomposition of every entrance law from `0`;
* the moment duality (3.2) with the ancestral selection graph;
* Proposition 3.1: the fixation time of the solution with founder in colony `ι` has the same
  limit law on the time scale `log α / α` as the time at which every particle of the marked
  ancestral selection graph is marked;
* Theorem 2: on that time scale the fixation time converges to `2` when `μ ∈ Θ(α)`, to
  `2 + S_{𝓘^{ι,γ}} = 2 + (1 - γ) Δ_ι` when `μ ∈ Θ(α^γ)` with `γ ∈ [0, 1]`, and in distribution
  to `1 + S_{𝓙^ι}` when `μ = 1 / log α`.

Diffusions are encoded by their martingale problems (`IsDiffusionSolution`), the graph processes
by the martingale problems of their jump rates (`IsASGCountingProcess`, `IsMarkedASGProcess`),
and laws through the expectations of bounded continuous functions of finitely many coordinates.

Source: A. Greven, P. Pfaffelhuber, C. Pokalyuk, A. Wakolbinger, *The fixation time of a
strongly beneficial allele in a structured population*, Electron. J. Probab. 21 (2016),
doi:10.1214/16-EJP3355; arXiv:1402.1769, whose numbering is used (Section 2: equations
(2.1)–(2.5), Definition 2.2, Theorem 1, Definition 2.5, Theorem 2; Section 3: equations
(3.1)–(3.4) and Proposition 3.1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics
open scoped NNReal ENNReal

namespace WantedExt.Biology.PopulationGenetics.StructuredSweepFixationWanted

open Domains.Biology.PopulationGenetics.StructuredSweep

/-- **Fixation probability of the interacting Wright–Fisher diffusions** (equation (2.4)). Let
`b` and `ρ` form a migration model (nonnegative off-diagonal backward rates, irreducible, with
positive equilibrium weights summing to `1`), let `α > 0` and `μ > 0`, and let `x ∈ [0, 1]^d`.
If `X` solves the martingale problem of (2.1) under the probability measure `P` with filtration
`ℱ` and starts at `x` almost surely, then the probability that `X(t) = 1` for some `t > 0` is
`(1 - e^{-2α ∑_i x_i ρ_i}) / (1 - e^{-2α})`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, eq. (2.4)
and Corollary 3.10; T. Nagylaki, *Geographical invariance in population genetics*, J. Theor.
Biol. 99 (1982) 159–172. -/
theorem_wanted fixation_probability {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ} (hm : IsMigrationModel b ρ) {α μ : ℝ} (hα : 0 < α)
    (hμ : 0 < μ) {x : Fin d → ℝ} (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : IsDiffusionSolution (drift α μ b) ρ ℱ P X) (hX0 : ∀ᵐ ω ∂P, X 0 ω = x) :
    P.real {ω | ∃ t, 0 < t ∧ X t ω = 1} = fixationProbability α ρ x

/-- **Law of the diffusion conditioned on fixation.** Let `b` and `ρ` form a migration
model, let `α > 0` and `μ > 0`, and let `x ∈ [0, 1]^d` with `x ≠ 0`. Let `X` solve the
martingale problem of (2.1) under the probability measure `P` with filtration `ℱ`, starting at
`x` almost surely, and let `Y` solve the martingale problem of (2.5) under the probability
measure `P'` with filtration `ℱ'`, starting at `x` almost surely. Then for all times
`t_1, …, t_n` and every bounded continuous `g`, `E[g(Y(t_1), …, Y(t_n))]` equals the expectation
of `g(X(t_1), …, X(t_n))` on the event that `X(t) = 1` for some `t > 0`, divided by the
probability of that event.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, Section 2,
eqs. (2.4) and (2.5). -/
theorem_wanted conditioned_eq_condition_on_fixation {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {d : ℕ} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
    (hm : IsMigrationModel b ρ) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (hx0 : x ≠ 0) {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : IsDiffusionSolution (drift α μ b) ρ ℱ P X) (hX0 : ∀ᵐ ω ∂P, X 0 ω = x)
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ℱ' : Filtration ℝ≥0 mΩ'}
    {Y : ℝ≥0 → Ω' → Fin d → ℝ} (hY : IsDiffusionSolution (conditionedDrift α μ b ρ) ρ ℱ' P' Y)
    (hY0 : ∀ᵐ ω ∂P', Y 0 ω = x) (n : ℕ) (τ : Fin n → ℝ≥0)
    (g : BoundedContinuousFunction (Fin n → Fin d → ℝ) ℝ) :
    ∫ ω, g (fun k => Y (τ k) ω) ∂P' =
      (∫ ω in {ω | ∃ t, 0 < t ∧ X t ω = 1}, g (fun k => X (τ k) ω) ∂P) /
        P.real {ω | ∃ t, 0 < t ∧ X t ω = 1}

/-- **Weak existence for the conditioned system away from `0`** (Theorem 1 a)). Let `b` and `ρ`
form a migration model, let `α > 0` and `μ > 0`, and let `x ∈ [0, 1]^d` with `x ≠ 0`. Then there
are a probability space, a filtration and a solution of the martingale problem of (2.5) on it
that starts at `x` almost surely.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Theorem 1 a). -/
theorem_wanted exists_conditionedSolution {d : ℕ} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
    (hm : IsMigrationModel b ρ) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (hx0 : x ≠ 0) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 m)
      (X : ℝ≥0 → Ω → Fin d → ℝ), IsProbabilityMeasure P ∧
      IsDiffusionSolution (conditionedDrift α μ b ρ) ρ ℱ P X ∧ ∀ᵐ ω ∂P, X 0 ω = x

/-- **Uniqueness in law for the conditioned system away from `0`** (Theorem 1 a)). Let `b` and
`ρ` form a migration model, let `α > 0` and `μ > 0`, and let `x ∈ [0, 1]^d` with `x ≠ 0`. If
`X₁` and `X₂` solve the martingale problem of (2.5) under probability measures `P₁` and `P₂`
(with filtrations `ℱ₁` and `ℱ₂`) and both start at `x` almost surely, then for all times
`t_1, …, t_n` and every bounded continuous `g`,
`E₁[g(X₁(t_1), …, X₁(t_n))] = E₂[g(X₂(t_1), …, X₂(t_n))]`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Theorem 1 a). -/
theorem_wanted conditionedSolution_unique {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {d : ℕ} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
    (hm : IsMigrationModel b ρ) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (hx0 : x ≠ 0) {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {ℱ₁ : Filtration ℝ≥0 m₁} {X₁ : ℝ≥0 → Ω₁ → Fin d → ℝ}
    (h₁ : IsDiffusionSolution (conditionedDrift α μ b ρ) ρ ℱ₁ P₁ X₁)
    (h₁0 : ∀ᵐ ω ∂P₁, X₁ 0 ω = x) {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {ℱ₂ : Filtration ℝ≥0 m₂} {X₂ : ℝ≥0 → Ω₂ → Fin d → ℝ}
    (h₂ : IsDiffusionSolution (conditionedDrift α μ b ρ) ρ ℱ₂ P₂ X₂)
    (h₂0 : ∀ᵐ ω ∂P₂, X₂ 0 ω = x) (n : ℕ) (τ : Fin n → ℝ≥0)
    (g : BoundedContinuousFunction (Fin n → Fin d → ℝ) ℝ) :
    ∫ ω, g (fun k => X₁ (τ k) ω) ∂P₁ = ∫ ω, g (fun k => X₂ (τ k) ω) ∂P₂

/-- **Existence of the solution with founder in colony `ι`** (Theorem 1 b)). Let `b` and `ρ`
form a migration model, let `α > 0` and `μ > 0`, and let `ι` be a colony. Then there are a
probability space, a filtration and a process on it that is an entrance law from `0` for (2.5)
and the limit, in finite-dimensional distributions, of solutions of (2.5) started at `ε e_ι` for
`0 < ε ≤ 1` as `ε → 0⁺` (`IsFounderSolution`).

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Theorem 1 b) and Remark 2.3. -/
theorem_wanted exists_founderSolution {d : ℕ} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
    (hm : IsMigrationModel b ρ) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) (ι : Fin d) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 m)
      (X : ℝ≥0 → Ω → Fin d → ℝ), IsProbabilityMeasure P ∧ IsFounderSolution α μ b ρ ι ℱ P X

/-- **Entrance laws from `0` are mixtures of founder solutions** (Theorem 1 b)). Let `b` and
`ρ` form a migration model, let `α > 0` and `μ > 0`, and let `X` be an entrance law from `0` for
(2.5) under the probability measure `P` with filtration `ℱ`. Then there are weights `c_i ≥ 0`
summing to `1` such that, for every family of solutions `Y i` with founder in colony `i` under
probability measures `P' i` on one measurable space, all times `t_1, …, t_n` and every bounded
continuous `g`, `E[g(X(t_1), …, X(t_n))] = ∑_i c_i E'_i[g(Y i (t_1), …, Y i (t_n))]`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Definition 2.2 and Theorem 1 b). -/
theorem_wanted entranceLaw_eq_mixture {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ} (hm : IsMigrationModel b ρ) {α μ : ℝ} (hα : 0 < α)
    (hμ : 0 < μ) {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → Fin d → ℝ} (hX : IsEntranceLaw (conditionedDrift α μ b ρ) ρ ℱ P X) :
    ∃ c : Fin d → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      ∀ (Ω' : Type) (m' : MeasurableSpace Ω') (P' : Fin d → Measure Ω')
        (ℱ' : Fin d → Filtration ℝ≥0 m') (Y : Fin d → ℝ≥0 → Ω' → Fin d → ℝ),
        (∀ i, IsProbabilityMeasure (P' i) ∧ IsFounderSolution α μ b ρ i (ℱ' i) (P' i) (Y i)) →
        ∀ (n : ℕ) (τ : Fin n → ℝ≥0) (g : BoundedContinuousFunction (Fin n → Fin d → ℝ) ℝ),
          ∫ ω, g (fun k => X (τ k) ω) ∂P = ∑ i, c i * ∫ ω, g (fun k => Y i (τ k) ω) ∂(P' i)

/-- **Founder solutions are extremal entrance laws** (Theorem 1 b)). Let `b` and `ρ` form a
migration model, let `α > 0` and `μ > 0`, and let `Y` be a solution with founder in colony `ι`
under the probability measure `P`. Let `X₁` and `X₂` be entrance laws from `0` for (2.5) under
probability measures `P₁` and `P₂`, and let `0 < c < 1`. If for all times `t_1, …, t_n` and
every bounded continuous `g` the expectation of `g(Y(t_1), …, Y(t_n))` is `c` times that for
`X₁` plus `1 - c` times that for `X₂`, then these expectations for `X₁` equal those for `Y`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Theorem 1 b). -/
theorem_wanted founderSolution_extremal {Ω Ω₁ Ω₂ : Type*} {mΩ : MeasurableSpace Ω}
    {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂} {d : ℕ} {b : Fin d → Fin d → ℝ}
    {ρ : Fin d → ℝ} (hm : IsMigrationModel b ρ) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) {ι : Fin d}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {Y : ℝ≥0 → Ω → Fin d → ℝ} (hY : IsFounderSolution α μ b ρ ι ℱ P Y)
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {ℱ₁ : Filtration ℝ≥0 m₁}
    {X₁ : ℝ≥0 → Ω₁ → Fin d → ℝ} (h₁ : IsEntranceLaw (conditionedDrift α μ b ρ) ρ ℱ₁ P₁ X₁)
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {ℱ₂ : Filtration ℝ≥0 m₂}
    {X₂ : ℝ≥0 → Ω₂ → Fin d → ℝ} (h₂ : IsEntranceLaw (conditionedDrift α μ b ρ) ρ ℱ₂ P₂ X₂)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hmix : ∀ (n : ℕ) (τ : Fin n → ℝ≥0) (g : BoundedContinuousFunction (Fin n → Fin d → ℝ) ℝ),
      ∫ ω, g (fun k => Y (τ k) ω) ∂P = c * ∫ ω, g (fun k => X₁ (τ k) ω) ∂P₁ +
        (1 - c) * ∫ ω, g (fun k => X₂ (τ k) ω) ∂P₂)
    (n : ℕ) (τ : Fin n → ℝ≥0) (g : BoundedContinuousFunction (Fin n → Fin d → ℝ) ℝ) :
    ∫ ω, g (fun k => X₁ (τ k) ω) ∂P₁ = ∫ ω, g (fun k => Y (τ k) ω) ∂P

/-- **Moment duality with the ancestral selection graph** (equation (3.2)). Let `b` and `ρ`
form a migration model, let `α > 0` and `μ > 0`, let `x ∈ [0, 1]^d` and `k ∈ ℕ^d`. If `X` solves
the martingale problem of (2.1) under the probability measure `P` with filtration `ℱ` and starts
at `x` almost surely, and `K` is a counting process of the ancestral selection graph with rates
(3.7) under the probability measure `P'` with filtration `ℱ'` and starts at `k` almost surely,
then `E[∏_i (1 - X_i(t))^{k_i}] = E'[∏_i (1 - x_i)^{K_i(t)}]` for every `t ≥ 0`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
eqs. (3.1), (3.2) and (3.7), Lemma 3.7. -/
theorem_wanted moment_duality {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {d : ℕ} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ} (hm : IsMigrationModel b ρ) {α μ : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) {x : Fin d → ℝ} (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1)
    {k : Fin d → ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → Fin d → ℝ} (hX : IsDiffusionSolution (drift α μ b) ρ ℱ P X)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = x) {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ' : Filtration ℝ≥0 mΩ'} {K : ℝ≥0 → Ω' → Fin d → ℕ}
    (hK : IsASGCountingProcess α μ b ρ ℱ' P' K) (hK0 : ∀ᵐ ω ∂P', K 0 ω = k) (t : ℝ≥0) :
    ∫ ω, dualityFunction (X t ω) k ∂P = ∫ ω, dualityFunction x (K t ω) ∂P'

/-- **The fixation time and the marked ancestral selection graph** (Proposition 3.1). Let `b`
and `ρ` form a migration model, let `ι` be a colony and let `μ(α) > 0` for large `α`. For large
`α`, let `X α` be a solution of (2.5) with selection `α`, migration `μ(α)` and founder in colony
`ι` under the probability measure `P α`, and let `Z α = (L, M)` be the marked ancestral selection
graph with selection `α`, migration `μ(α)` and the forward rates `a(i, j) = ρ_j b(j, i) / ρ_i`
under the probability measure `Q α`, started at `(N + e_ι, e_ι)` almost surely for a random
vector `N` with independent Poisson coordinates of means `2 α ρ_i`. Let `ν` be a probability
measure on `ℝ` such that `(α / log α) T` converges in distribution to `ν` as `α → ∞`, where
`T = inf {t ≥ 0 | M_t = L_t}`. Then at every `t` with `ν {t} = 0`, both
`P α ((α / log α) T_fix ≤ t)` and `Q α ((α / log α) T ≤ t)` converge to `ν (-∞, t]`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Proposition 3.1, eqs. (3.3) and (3.4). -/
theorem_wanted fixationTime_tendsto_markedHitTime {Ω Ω₂ : Type*} {mΩ : MeasurableSpace Ω}
    {m₂ : MeasurableSpace Ω₂} {d : ℕ} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
    (hm : IsMigrationModel b ρ) {ι : Fin d} {μ : ℝ → ℝ} (hμ : ∀ᶠ α in atTop, 0 < μ α)
    {P : ℝ → Measure Ω} {ℱ : ℝ → Filtration ℝ≥0 mΩ} {X : ℝ → ℝ≥0 → Ω → Fin d → ℝ}
    (hX : ∀ᶠ α in atTop, IsProbabilityMeasure (P α) ∧
      IsFounderSolution α (μ α) b ρ ι (ℱ α) (P α) (X α))
    {Q : ℝ → Measure Ω₂} {𝒢 : ℝ → Filtration ℝ≥0 m₂}
    {Z : ℝ → ℝ≥0 → Ω₂ → (Fin d → ℕ) × (Fin d → ℕ)}
    (hZ : ∀ᶠ α in atTop, IsProbabilityMeasure (Q α) ∧
      IsMarkedASGProcess α (μ α) (forwardRate b ρ) ρ (𝒢 α) (Q α) (Z α) ∧
      ∃ N : Ω₂ → Fin d → ℕ, Measurable N ∧
        (Q α).map N = Measure.pi (fun i => poissonMeasure (2 * α * ρ i).toNNReal) ∧
        ∀ᵐ ω ∂(Q α), Z α 0 ω = (N ω + Pi.single ι 1, Pi.single ι 1))
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hT : ∀ g : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun α => ∫ ω, g (α / Real.log α * markedHitTime (Z α) ω) ∂(Q α)) atTop
        (𝓝 (∫ y, g y ∂ν)))
    {t : ℝ} (ht : ν {t} = 0) :
    Tendsto (fun α => (P α).real {ω | α / Real.log α * fixationTime (X α) ω ≤ t}) atTop
        (𝓝 (ν.real (Iic t))) ∧
      Tendsto (fun α => (Q α).real {ω | α / Real.log α * markedHitTime (Z α) ω ≤ t}) atTop
        (𝓝 (ν.real (Iic t)))

/-- **Fixation time of a strongly beneficial allele across colonies** (Theorem 2). Let `b` and
`ρ` form a migration model, let `ι` be a colony and let `μ(α) > 0` for large `α`. For large `α`,
let `X α` be a solution of (2.5) with selection `α`, migration `μ(α)` and founder in colony `ι`
under the probability measure `P α`, with fixation time `T_fix`. Write `a` for the forward rates
`a(i, j) = ρ_j b(j, i) / ρ_i`. As `α → ∞`:

1. if `μ ∈ Θ(α)`, then `(α / log α) T_fix → 2` in probability;
2. if `μ ∈ Θ(α^γ)` with `γ ∈ [0, 1]`, then `(α / log α) T_fix → 2 + S_{𝓘^{ι,γ}}` in probability,
   where `S_{𝓘^{ι,γ}}` is the fixation time of the deterministic epidemic on the graph of `a`
   (equal to `(1 - γ) Δ_ι` by `deterministicEpidemicTime_eq`);
3. if `μ(α) = 1 / log α` for large `α`, then for every probability measure `P'` and independent
   exponential variables `E_j` of rate `1` under `P'`, `(α / log α) T_fix` converges in
   distribution to `1 + S_{𝓙^ι}`, where `S_{𝓙^ι}` is the fixation time of the random epidemic on
   the graph of `a` driven by the clocks `E_j`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Definition 2.5 and Theorem 2. -/
theorem_wanted fixationTime_asymptotics {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ} (hm : IsMigrationModel b ρ) {ι : Fin d}
    {μ : ℝ → ℝ} (hμ : ∀ᶠ α in atTop, 0 < μ α) {P : ℝ → Measure Ω}
    {ℱ : ℝ → Filtration ℝ≥0 mΩ} {X : ℝ → ℝ≥0 → Ω → Fin d → ℝ}
    (hX : ∀ᶠ α in atTop, IsProbabilityMeasure (P α) ∧
      IsFounderSolution α (μ α) b ρ ι (ℱ α) (P α) (X α)) :
    ((μ =Θ[atTop] fun α => α) → ∀ ε > 0,
      Tendsto (fun α => P α {ω | ε ≤ |α / Real.log α * fixationTime (X α) ω - 2|}) atTop
        (𝓝 0)) ∧
    (∀ γ ∈ Set.Icc (0 : ℝ) 1, (μ =Θ[atTop] fun α => α ^ γ) → ∀ ε > 0,
      Tendsto (fun α => P α {ω | ε ≤ |α / Real.log α * fixationTime (X α) ω -
        (2 + deterministicEpidemicTime (forwardRate b ρ) ι γ)|}) atTop (𝓝 0)) ∧
    ((μ =ᶠ[atTop] fun α => 1 / Real.log α) →
      ∀ (Ω' : Type) (m' : MeasurableSpace Ω') (P' : Measure Ω') (E : Fin d → Ω' → ℝ),
        IsProbabilityMeasure P' → iIndepFun E P' → (∀ j, P'.map (E j) = expMeasure 1) →
        ∀ g : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun α => ∫ ω, g (α / Real.log α * fixationTime (X α) ω) ∂(P α)) atTop
            (𝓝 (∫ ω, g (1 + (randomEpidemicTime (forwardRate b ρ) ρ ι
              (fun j => ENNReal.ofReal (E j ω))).toReal) ∂P')))

end WantedExt.Biology.PopulationGenetics.StructuredSweepFixationWanted
