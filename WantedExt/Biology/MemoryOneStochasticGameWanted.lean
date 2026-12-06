/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Economics.InputOutput.LeontiefNeumann
public import MathlibExt.Probability.FiniteMarkovChainConvergence
public import MathlibExt.Probability.KolmogorovCycleNecessity
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace WantedExt.Biology.MemoryOneStochasticGameWanted

open Matrix Filter Topology
open scoped BigOperators

/-- Outcomes are ordered `s₁CC, s₁CD, s₁DC, s₁DD, s₂CC, s₂CD, s₂DC, s₂DD`.
Environmental states are `0 = s₁`, `1 = s₂`; actions are `0 = C`, `1 = D`. -/
def outcome (s a b : Fin 2) : Fin 8 :=
  ⟨4 * s.val + 2 * a.val + b.val, by omega⟩

def environment (ω : Fin 8) : Fin 2 := ⟨ω.val / 4, by omega⟩

def firstAction (ω : Fin 8) : Fin 2 := ⟨ω.val % 4 / 2, by omega⟩

def secondAction (ω : Fin 8) : Fin 2 := ⟨ω.val % 2, by omega⟩

/-- The three symmetric environmental-transition coordinates are `CC, CD = DC, DD`. -/
def profile (a b : Fin 2) : Fin 3 :=
  if a = b then (if a = 0 then 0 else 2) else 1

/-- A strategy has one cooperation probability for each new state and previous action pair. -/
abbrev Strategy := Fin 2 → Fin 2 → Fin 2 → ℝ

/-- No-information strategies ignore the environmental state. -/
def NoInformation (p : Strategy) : Prop := ∀ a b, p 0 a b = p 1 a b

/-- Independent action implementation errors flip the prescribed action with probability `ε`. -/
noncomputable def withErrors (ε : ℝ) (p : Strategy) : Strategy :=
  fun s a b => (1 - ε) * p s a b + ε * (1 - p s a b)

noncomputable def actionProbability (r : ℝ) (a : Fin 2) : ℝ :=
  if a = 0 then r else 1 - r

/-- The next environment is sampled first; both players then act independently, with the
second player's previous action pair expressed from that player's perspective. -/
noncomputable def transition (q : Fin 2 → Fin 3 → ℝ) (p p' : Strategy) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  fun ω ω' =>
    actionProbability (q (environment ω) (profile (firstAction ω) (secondAction ω)))
      (environment ω') *
    actionProbability (p (environment ω') (firstAction ω) (secondAction ω))
      (firstAction ω') *
    actionProbability (p' (environment ω') (secondAction ω) (firstAction ω))
      (secondAction ω')

def matrix (M : StochasticMatrix 7) : Matrix (Fin 8) (Fin 8) ℝ := M.prob

/-- The donation-game reward to player 1 is the received benefit minus the cost of cooperating. -/
noncomputable def stagePayoff (b₁ b₂ c : ℝ) (ω : Fin 8) : ℝ :=
  (if secondAction ω = 0 then (if environment ω = 0 then b₁ else b₂) else 0) -
    (if firstAction ω = 0 then c else 0)

/-- The fraction of the two players who cooperate in one round. -/
noncomputable def stageCooperation (ω : Fin 8) : ℝ :=
  ((if firstAction ω = 0 then (1 : ℝ) else 0) +
    (if secondAction ω = 0 then (1 : ℝ) else 0)) / 2

noncomputable def payoffFormula (b₁ b₂ c : ℝ) (v : Fin 8 → ℝ) : ℝ :=
  b₁ * (v (outcome 0 0 0) + v (outcome 0 1 0)) +
    b₂ * (v (outcome 1 0 0) + v (outcome 1 1 0)) -
    c * (v (outcome 0 0 0) + v (outcome 0 0 1) +
      v (outcome 1 0 0) + v (outcome 1 0 1))

noncomputable def cooperationFormula (v : Fin 8 → ℝ) : ℝ :=
  ∑ s : Fin 2, (v (outcome s 0 0) +
    (v (outcome s 0 1) + v (outcome s 1 0)) / 2)

/-- The expected reward after `t` transitions from the first-round distribution. -/
noncomputable def expectedReward (M : StochasticMatrix 7)
    (v₀ : StochasticMatrix.Distribution 7) (r : Fin 8 → ℝ) (t : ℕ) : ℝ :=
  (v₀.val ᵥ* matrix M ^ t) ⬝ᵥ r

/-- Expected empirical occupation during the first `n` rounds. -/
noncomputable def meanOccupation (M : StochasticMatrix 7)
    (v₀ : StochasticMatrix.Distribution 7) (n : ℕ) : Fin 8 → ℝ :=
  (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, v₀.val ᵥ* matrix M ^ t

noncomputable def meanReward (M : StochasticMatrix 7)
    (v₀ : StochasticMatrix.Distribution 7) (r : Fin 8 → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, expectedReward M v₀ r t

/-- The existing finite-chain existence theorem applies to the bundled transition matrix. -/
theorem exists_stationary_distribution (M : StochasticMatrix 7) :
    ∃ v : StochasticMatrix.Distribution 7, M.IsStationary v := by
  have hM : M.prob ∈ rowStochastic ℝ (Fin 8) :=
    mem_rowStochastic_iff_sum.mpr ⟨M.nonneg, M.row_sum⟩
  obtain ⟨v, hv₀, hv₁, hvM⟩ :=
    MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary hM
  refine ⟨⟨v, hv₀, hv₁⟩, ?_⟩
  intro j
  exact congrFun hvM j

/-- The discounted matrix satisfies the existing row-sum Neumann-series criterion. -/
theorem discounted_neumann_series (M : StochasticMatrix 7) (δ : ℝ)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    HasSum (fun t : ℕ => (δ • matrix M) ^ t) (1 - δ • matrix M)⁻¹ := by
  apply MathlibExt.Economics.InputOutput.hasSum_pow_of_rowSum_lt_one
  · intro i j
    exact mul_nonneg hδ₀ (M.nonneg i j)
  · intro i
    change (∑ j, δ * M.prob i j) < 1
    rw [← Finset.mul_sum, M.row_sum, mul_one]
    exact hδ₁

/-- **Payoffs of memory-one strategies in two-state stochastic games.** Six symmetric
transition probabilities and two full-information memory-one strategies determine the
factorised eight-outcome Markov matrix. Interior played strategy entries, together with
exclusion of two absorbing environmental states, give a unique stationary distribution.
From every first-round distribution, expected empirical occupation, donation payoff and
cooperation converge to the stationary values displayed in the page. Cesàro averages allow
periodic environmental transitions and transient environmental states.

For a continuation probability `0 ≤ δ < 1`, normalized discounted expected visits form a
probability distribution given by both the matrix power series and the inverse of
`I - δ M`; discounted expected payoff and cooperation obey the same formulas. The discounted
part does not require interior strategies or exclusion of absorbing environmental states.
No-information strategies are the exact specialization `NoInformation p`; the result
quantifies over all eight-entry strategies, including these. Implementation errors are
`withErrors ε p`; the explicit probability condition `0 < ε < 1` ensures interior entries,
while the stationary assertion assumes interior played entries directly.

Source: M. Kleshnina, C. Hilbe, Š. Šimsa, K. Chatterjee and M. A. Nowak,
"The effect of environmental information on evolution of cooperation in stochastic games",
Nature Communications 14 (2023), 4153, https://doi.org/10.1038/s41467-023-39625-9,
Results, Equation 1, and Methods, "Calculation of payoffs in stochastic games", Equations 5–12. -/
theorem_wanted memoryOne_stochastic_game_payoffs
    (b₁ b₂ c : ℝ) (hb : b₂ ≤ b₁) (hc : c < b₂)
    (q : Fin 2 → Fin 3 → ℝ) (hq : ∀ s k, q s k ∈ Set.Icc 0 1)
    (p p' : Strategy) (hp : ∀ s a b, p s a b ∈ Set.Icc 0 1)
    (hp' : ∀ s a b, p' s a b ∈ Set.Icc 0 1) :
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      (∀ s a b, withErrors ε p s a b ∈ Set.Ioo 0 1) ∧
      (∀ s a b, withErrors ε p' s a b ∈ Set.Ioo 0 1)) ∧
    ∃ M : StochasticMatrix 7, M.prob = transition q p p' ∧
      (((∀ s a b, p s a b ∈ Set.Ioo 0 1) ∧
        (∀ s a b, p' s a b ∈ Set.Ioo 0 1) ∧
        q ≠ (fun s _ => if s = 0 then 1 else 0)) →
        ∃ v : StochasticMatrix.Distribution 7,
          M.IsStationary v ∧
          (∀ w : StochasticMatrix.Distribution 7, M.IsStationary w → w = v) ∧
          v.val ⬝ᵥ stagePayoff b₁ b₂ c = payoffFormula b₁ b₂ c v.val ∧
          v.val ⬝ᵥ stageCooperation = cooperationFormula v.val ∧
          (∀ v₀ : StochasticMatrix.Distribution 7,
            Tendsto (meanOccupation M v₀) atTop (𝓝 v.val) ∧
            Tendsto (meanReward M v₀ (stagePayoff b₁ b₂ c)) atTop
              (𝓝 (payoffFormula b₁ b₂ c v.val)) ∧
            Tendsto (meanReward M v₀ stageCooperation) atTop
              (𝓝 (cooperationFormula v.val)))) ∧
      (∀ (δ : ℝ), 0 ≤ δ → δ < 1 →
        ∀ v₀ : StochasticMatrix.Distribution 7,
          HasSum (fun t : ℕ => (δ • matrix M) ^ t) (1 - δ • matrix M)⁻¹ ∧
          ∃ v : StochasticMatrix.Distribution 7,
            HasSum (fun t : ℕ => ((1 - δ) * δ ^ t) • (v₀.val ᵥ* matrix M ^ t)) v.val ∧
            v.val = (1 - δ) • (v₀.val ᵥ* ∑' t : ℕ, (δ • matrix M) ^ t) ∧
            v.val = (1 - δ) • (v₀.val ᵥ* (1 - δ • matrix M)⁻¹) ∧
            v.val ⬝ᵥ stagePayoff b₁ b₂ c = payoffFormula b₁ b₂ c v.val ∧
            v.val ⬝ᵥ stageCooperation = cooperationFormula v.val ∧
            HasSum (fun t : ℕ => (1 - δ) * δ ^ t *
              expectedReward M v₀ (stagePayoff b₁ b₂ c) t)
              (payoffFormula b₁ b₂ c v.val) ∧
            HasSum (fun t : ℕ => (1 - δ) * δ ^ t *
              expectedReward M v₀ stageCooperation t) (cooperationFormula v.val))

end WantedExt.Biology.MemoryOneStochasticGameWanted
