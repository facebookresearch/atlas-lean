/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.BigOperators
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import MathlibExt.InformationTheory.FiniteEntropy

/-!
# KL-regularized reward maximization

Let `X` and `Y` be finite types of prompts and responses, `ρ` a probability mass function on
`X`, `r : X × Y → ℝ` a reward, `π_ref` a reference policy and `β` a real coefficient. A policy
is a map `π : X → PMF Y`, giving each prompt `x` a distribution `π(· | x)` on responses. The
KL-regularized reward objective of `π` (`objective`) is the extended real number

`J_β(π) = ∑ x, ρ(x) (∑ y, π(y | x) r(x, y) - β KL(π(· | x) ‖ π_ref(· | x)))`,

where `KL` is Mathlib's Kullback–Leibler divergence `klDiv` of the laws of the two
distributions, a value in `[0, ∞]`. Maximizing `J_β` over all policies is the KL-constrained
(KL-regularized) reward maximization problem.

## Main results

* `objective`: the KL-regularized reward objective `J_β`.
* `objective_lt_top`: for `β ≥ 0`, `J_β(π) < ∞`, so `J_β(π) ∈ [-∞, ∞)`.
* `bot_lt_objective_iff`: for `β > 0`, `J_β(π) > -∞` exactly when `π(· | x)` is absolutely
  continuous with respect to `π_ref(· | x)` at every prompt `x` with `ρ(x) > 0`.
* `objective_eq_coe_sum`: under that condition, and for every real `β`, `J_β(π)` is the real
  number `∑ x, ρ(x) (∑ y, π(y | x) r(x, y) - β ∑ y, π(y | x) log (π(y | x) / π_ref(y | x)))`,
  by the finite form of the divergence, `InformationTheory.toReal_klDiv_eq_sum`.

The per-prompt objective `promptObjective` and its lemmas are stated for an arbitrary response
distribution `δ`, not only for the values of a policy.

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023,
Section 3, equation (3); M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello,
M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human
Preferences*, AISTATS 2024, Sections 2 and 3.1.2, equation (3).
-/

@[expose] public section

namespace Cslib.MachineLearning.KLRegularizedReward

open MeasureTheory InformationTheory
open scoped ENNReal

variable {X Y : Type*} [Fintype Y] [MeasurableSpace Y]

/-! ### The divergence of two distributions on a finite type -/

-- The divergence of the laws of two probability mass functions on a finite type is infinite
-- exactly when the first law is not absolutely continuous with respect to the second.
omit [Fintype Y] in
private theorem klDiv_toMeasure_eq_top_iff_not_ac [Finite Y] [MeasurableSingletonClass Y]
    {p q : PMF Y} :
    klDiv p.toMeasure q.toMeasure = ∞ ↔ ¬ p.toMeasure ≪ q.toMeasure := by
  rw [klDiv_eq_top_iff]
  exact ⟨fun h hpq => h hpq Integrable.of_finite, fun h hpq _ => h hpq⟩

-- When it is finite, the divergence is the sum `∑ y, p(y) log (p(y) / q(y))`, by the finite
-- form `toReal_klDiv_eq_sum` of the divergence.
private theorem coe_klDiv_toMeasure [MeasurableSingletonClass Y] {p q : PMF Y}
    (hpq : p.toMeasure ≪ q.toMeasure) :
    (klDiv p.toMeasure q.toMeasure : EReal) =
      ((∑ y, (p y).toReal * Real.log ((p y).toReal / (q y).toReal) : ℝ) : EReal) := by
  have hne : klDiv p.toMeasure q.toMeasure ≠ ∞ := by
    rw [Ne, klDiv_toMeasure_eq_top_iff_not_ac, not_not]
    exact hpq
  rw [← EReal.coe_ennreal_toReal hne, toReal_klDiv_eq_sum hpq (by simp)]
  simp only [toMeasure_real_singleton]

/-! ### The objective at one prompt -/

-- The objective at a prompt `x` of a response distribution `δ`:
-- `∑ y, δ(y) r(x, y) - β KL(δ ‖ π_ref(· | x))`, computed in `EReal`.
noncomputable def promptObjective [MeasurableSingletonClass Y] (r : X × Y → ℝ)
    (πref : X → PMF Y) (β : ℝ) (x : X) (δ : PMF Y) : EReal :=
  ((∑ y, (δ y).toReal * r (x, y) : ℝ) : EReal) -
    (β : EReal) * (klDiv δ.toMeasure (πref x).toMeasure : EReal)

variable [MeasurableSingletonClass Y]

-- For `β ≥ 0`, the objective at a prompt is less than `∞`.
theorem promptObjective_lt_top (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : 0 ≤ β)
    (x : X) (δ : PMF Y) : promptObjective r πref β x δ < ⊤ := by
  have hpen : 0 ≤ (β : EReal) * (klDiv δ.toMeasure (πref x).toMeasure : EReal) :=
    EReal.mul_nonneg (EReal.coe_nonneg.2 hβ) (EReal.coe_ennreal_nonneg _)
  calc promptObjective r πref β x δ
      ≤ ((∑ y, (δ y).toReal * r (x, y) : ℝ) : EReal) :=
        EReal.sub_le_of_le_add (le_add_of_nonneg_right hpen)
    _ < ⊤ := EReal.coe_lt_top _

-- For `β > 0`, the objective at a prompt is `-∞` exactly when `δ` is not absolutely continuous
-- with respect to `π_ref(· | x)`.
theorem promptObjective_eq_bot_iff (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β)
    (x : X) (δ : PMF Y) :
    promptObjective r πref β x δ = ⊥ ↔ ¬ δ.toMeasure ≪ (πref x).toMeasure := by
  rw [← klDiv_toMeasure_eq_top_iff_not_ac]
  constructor
  · intro h
    by_contra hne
    rw [promptObjective, ← EReal.coe_ennreal_toReal hne, ← EReal.coe_mul, ← EReal.coe_sub]
      at h
    exact EReal.coe_ne_bot _ h
  · intro h
    rw [promptObjective, h, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hβ, EReal.sub_top]

-- When `δ` is absolutely continuous with respect to `π_ref(· | x)`, the objective at `x` is the
-- real number `∑ y, δ(y) r(x, y) - β ∑ y, δ(y) log (δ(y) / π_ref(y | x))`.
theorem promptObjective_eq_coe (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X)
    {δ : PMF Y} (hδ : δ.toMeasure ≪ (πref x).toMeasure) :
    promptObjective r πref β x δ =
      ((∑ y, (δ y).toReal * r (x, y) -
        β * ∑ y, (δ y).toReal * Real.log ((δ y).toReal / (πref x y).toReal) : ℝ) : EReal) := by
  rw [promptObjective, coe_klDiv_toMeasure hδ, ← EReal.coe_mul, ← EReal.coe_sub]

/-! ### The objective of a policy -/

-- A finite sum in `EReal` is `-∞` exactly when one of its terms is.
private theorem sum_eq_bot_iff {ι : Type*} (s : Finset ι) (f : ι → EReal) :
    ∑ i ∈ s, f i = ⊥ ↔ ∃ i ∈ s, f i = ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, EReal.add_eq_bot_iff, ih]

variable [Fintype X]

/-- **KL-regularized reward objective.** Let $X$ and $Y$ be finite types of prompts and responses,
$Y$ with a σ-algebra in which every singleton is measurable, $\rho$ a probability mass function on
$X$, $r : X \times Y \to \mathbb{R}$ a reward, $\pi_{\mathrm{ref}}$ and $\pi$ policies, that is,
maps assigning to each prompt $x$ a probability mass function $\pi(\cdot \mid x)$ on $Y$, and
$\beta$ a real number. The KL-regularized reward objective of $\pi$ is the extended real number

$$J_\beta(\pi) = \sum_{x \in X} \rho(x) \Bigl(\sum_{y \in Y} \pi(y \mid x)\, r(x, y)
  - \beta\, \mathrm{KL}\bigl(\pi(\cdot \mid x) \,\|\,
  \pi_{\mathrm{ref}}(\cdot \mid x)\bigr)\Bigr),$$

where $\mathrm{KL}(p \,\|\, q) \in [0, \infty]$ is the Kullback–Leibler divergence
(`InformationTheory.klDiv`) of the laws of $p$ and $q$ on $Y$, and the arithmetic is that of the
extended real line $[-\infty, \infty]$ (`EReal`), in which $0 \cdot (\pm\infty) = 0$ and
$-\infty + \infty = -\infty$.

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 3
(RL fine-tuning phase), equation (3); M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo,
D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning
from Human Preferences*, AISTATS 2024, Section 2 (finite prompts and responses) and
Section 3.1.2, equation (3), which writes $\tau$ for $\beta$. -/
noncomputable def objective (ρ : PMF X) (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ)
    (π : X → PMF Y) : EReal :=
  ∑ x, ((ρ x).toReal : EReal) * promptObjective r πref β x (π x)

/-- **The KL-regularized reward objective is less than infinity.** Let $X$ and $Y$ be finite types,
$Y$ with a σ-algebra in which every singleton is measurable, $\rho$ a probability mass function on
$X$, $r : X \times Y \to \mathbb{R}$ a reward, and $\pi_{\mathrm{ref}}$ and $\pi$ policies, maps
assigning to each prompt $x$ a probability mass function $\pi(\cdot \mid x)$ on $Y$. Then for
every real $\beta \ge 0$ the KL-regularized reward objective $J_\beta(\pi)$ (`objective`) satisfies
$J_\beta(\pi) < \infty$, that is, $J_\beta(\pi) \in [-\infty, \infty)$.

Source: the objective is that of R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and
C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*,
NeurIPS 2023, Section 3, equation (3), and of M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo,
D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning
from Human Preferences*, AISTATS 2024, Section 3.1.2, equation (3). These sections do not state
the bound, which follows from the nonnegativity of the divergence. -/
theorem objective_lt_top (ρ : PMF X) (r : X × Y → ℝ) (πref π : X → PMF Y) {β : ℝ}
    (hβ : 0 ≤ β) : objective ρ r πref β π < ⊤ := by
  have hterm : ∀ x, ((ρ x).toReal : EReal) * promptObjective r πref β x (π x) ≠ ⊤ := by
    intro x h
    rw [EReal.mul_eq_top] at h
    have hlt := promptObjective_lt_top r πref hβ x (π x)
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · exact EReal.coe_ne_bot _ h
    · exact absurd h (not_lt.2 (EReal.coe_nonneg.2 ENNReal.toReal_nonneg))
    · exact EReal.coe_ne_top _ h
    · exact hlt.ne h
  refine lt_top_iff_ne_top.2 ?_
  exact Finset.sum_induction _ (· ≠ ⊤) (fun _ _ ha hb => EReal.add_ne_top ha hb)
    EReal.zero_ne_top fun x _ => hterm x

/-- **Absolute continuity criterion for the KL-regularized reward objective.** Let $X$ and $Y$ be
finite types, $Y$ with a σ-algebra in which every singleton is measurable, $\rho$ a probability
mass function on $X$, $r : X \times Y \to \mathbb{R}$ a reward, and $\pi_{\mathrm{ref}}$ and $\pi$
policies, maps assigning to each prompt $x$ a probability mass function $\pi(\cdot \mid x)$ on $Y$.
Then for every real $\beta > 0$ the KL-regularized reward objective $J_\beta(\pi)$ (`objective`)
satisfies $J_\beta(\pi) > -\infty$ exactly when $\pi(\cdot \mid x)$ is absolutely continuous with
respect to $\pi_{\mathrm{ref}}(\cdot \mid x)$, as laws on $Y$, for every prompt $x$ with
$\rho(x) > 0$.

Source: the objective is that of R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and
C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*,
NeurIPS 2023, Section 3, equation (3), and of M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo,
D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning
from Human Preferences*, AISTATS 2024, Section 3.1.2, equation (3). These sections do not state
the criterion, which follows from the divergence being infinite exactly when absolute continuity
fails. -/
theorem bot_lt_objective_iff (ρ : PMF X) (r : X × Y → ℝ) (πref π : X → PMF Y) {β : ℝ}
    (hβ : 0 < β) :
    ⊥ < objective ρ r πref β π ↔ ∀ x, 0 < ρ x → (π x).toMeasure ≪ (πref x).toMeasure := by
  rw [bot_lt_iff_ne_bot, Ne, objective, sum_eq_bot_iff]
  simp only [Finset.mem_univ, true_and, not_exists]
  refine forall_congr' fun x => ?_
  rw [EReal.mul_eq_bot, promptObjective_eq_bot_iff r πref hβ x (π x)]
  have hpos : (0 : EReal) < ((ρ x).toReal : EReal) ↔ 0 < ρ x := by
    rw [EReal.coe_pos, ENNReal.toReal_pos_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, ρ.apply_lt_top x⟩⟩
  have hnonneg : (0 : EReal) ≤ ((ρ x).toReal : EReal) := EReal.coe_nonneg.2 ENNReal.toReal_nonneg
  rw [hpos]
  constructor
  · intro h hρ
    by_contra hac
    exact h (Or.inr (Or.inl ⟨hρ, hac⟩))
  · rintro h (⟨h1, -⟩ | ⟨hρ, hac⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
    · exact EReal.coe_ne_bot _ h1
    · exact hac (h hρ)
    · exact EReal.coe_ne_top _ h1
    · exact absurd h1 (not_lt.2 hnonneg)

/-- **The KL-regularized reward objective of an absolutely continuous policy.** Let $X$ and $Y$
be finite types, $Y$ with a σ-algebra in which every singleton is measurable, $\rho$ a probability
mass function on $X$, $r : X \times Y \to \mathbb{R}$ a reward, $\pi_{\mathrm{ref}}$ and $\pi$
policies, maps assigning to each prompt $x$ a probability mass function $\pi(\cdot \mid x)$ on $Y$,
and $\beta$ a real number. Suppose that $\pi(\cdot \mid x)$ is absolutely continuous with respect
to $\pi_{\mathrm{ref}}(\cdot \mid x)$, as laws on $Y$, for every prompt $x$ with $\rho(x) > 0$.
Then the KL-regularized reward objective $J_\beta(\pi)$ (`objective`) is the real number

$$J_\beta(\pi) = \sum_{x \in X} \rho(x) \Bigl(\sum_{y \in Y} \pi(y \mid x)\, r(x, y)
  - \beta \sum_{y \in Y} \pi(y \mid x)
  \log \frac{\pi(y \mid x)}{\pi_{\mathrm{ref}}(y \mid x)}\Bigr),$$

where $\log$ is the natural logarithm, a term with $\pi(y \mid x) = 0$ is $0$ and a prompt with
$\rho(x) = 0$ contributes $0$.

Source: M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos,
*A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024,
Section 2 and Section 3.1.2, equation (3), which define the objective through these sums,
writing $\tau$ for $\beta$. -/
theorem objective_eq_coe_sum (ρ : PMF X) (r : X × Y → ℝ) (πref π : X → PMF Y) (β : ℝ)
    (hπ : ∀ x, 0 < ρ x → (π x).toMeasure ≪ (πref x).toMeasure) :
    objective ρ r πref β π =
      ((∑ x, (ρ x).toReal * (∑ y, (π x y).toReal * r (x, y) -
        β * ∑ y, (π x y).toReal * Real.log ((π x y).toReal / (πref x y).toReal)) : ℝ) :
          EReal) := by
  rw [objective, EReal.coe_finsetSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [EReal.coe_mul]
  rcases eq_or_ne (ρ x) 0 with h0 | h0
  · simp [h0]
  · rw [promptObjective_eq_coe r πref β x (hπ x (pos_iff_ne_zero.2 h0))]

end Cslib.MachineLearning.KLRegularizedReward
