/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval

/-!
# Stationary law and convergence of the discrete bursting master equation

The master equation is an abstract Cauchy problem in the real sequence space ℓ¹.
-/

@[expose] public section

namespace WantedExt.Biology.BurstingMasterEquationWanted

open Filter Topology
open scoped BigOperators

/-- Absolutely summable real sequences, with their ℓ¹ norm. -/
abbrev State := lp (fun _ : ℕ => ℝ) 1

/-- A nonnegative sequence whose series sums to one. -/
def IsProbabilityVector (p : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ p n) ∧ HasSum p 1

/-- The sequence `p` has finite rate moment: the series Σₙ (λₙ + γₙ)|pₙ| converges. This is the
weighted domain on which the generator is first defined. -/
def HasFiniteRateMoment (γ lam p : ℕ → ℝ) : Prop :=
  Summable (fun n => (lam n + γ n) * |p n|)

/-- The probability that a positive burst exceeds `l`. -/
noncomputable def burstTail (h : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑' j : ℕ, h (l + j + 1)

/-- The `n`-th coordinate of the degradation and bursting generator applied to `p`:
γ_{n+1} p_{n+1} − γ_n p_n + Σ_{k=1}^{n} h_k λ_{n−k} p_{n−k} − λ_n p_n. -/
noncomputable def masterRHS (γ lam h p : ℕ → ℝ) (n : ℕ) : ℝ :=
  γ (n + 1) * p (n + 1) - γ n * p n +
    (∑ k ∈ Finset.Icc 1 n, h k * lam (n - k) * p (n - k)) - lam n * p n

/-- For every `n`, p_{n+1} = γ_{n+1}⁻¹ Σ_{k=0}^{n} burstTail h (n − k) · λ_k p_k, the recursion
obtained by summing the balance equations through state `n`. -/
def IsStationaryRecursion (γ lam h p : ℕ → ℝ) : Prop :=
  ∀ n, p (n + 1) = (γ (n + 1))⁻¹ *
    ∑ k ∈ Finset.range (n + 1), burstTail h (n - k) * lam k * p k

/-- The graph of the closure of the generator initially defined on the weighted domain.
The closure is taken in ℓ¹ × ℓ¹, as in the source's abstract Cauchy problem. -/
noncomputable def closedGeneratorGraph (γ lam h : ℕ → ℝ) : Set (State × State) :=
  closure {z | HasFiniteRateMoment γ lam z.1 ∧
    ∀ n, z.2 n = masterRHS γ lam h z.1 n}

/-- A classical ℓ¹ solution on nonnegative time for the closed generator, with initial value `v`.
Continuity and the derivative are in the ℓ¹ norm. Values at negative times are immaterial. -/
def IsMasterSolution (γ lam h : ℕ → ℝ) (v : State) (P : ℝ → State) : Prop :=
  P 0 = v ∧ ContinuousOn P (Set.Ici 0) ∧
    ∀ t, 0 < t → ∃ w : State,
      (P t, w) ∈ closedGeneratorGraph γ lam h ∧ HasDerivAt P w t

/-- **Stationary law and convergence of the discrete bursting master equation.**
Under the degradation, production and burst-probability assumptions, steady states
obey the tail recursion and are determined by their zeroth coordinate. A strictly
positive normalized recursive stationary law with finite rate moment gives, for
every initial probability vector with finite rate moment, a unique classical ℓ¹
solution on nonnegative time, preservation of probabilities, and ℓ¹ convergence.

For geometric bursts with parameter `0 < b < 1`, the tail is `b ^ l` and the
stationary law has the stated product formula. An eventual upper bound on
`lam n / γ n` strictly below `1 - b`, together with an eventual positive lower
bound on `γ n`, ensures a strictly positive normalized stationary law with finite
rate moment. These eventual bounds express the strict gaps in the source's
asymptotic limsup and liminf conditions.

The solution class uses the closure of the weighted-domain generator in ℓ¹,
as specified in Section 3.1, rather than only coordinatewise differentiability.
Uniqueness compares solutions on nonnegative time.

Source: M. C. Mackey, M. Tyran-Kamińska and R. Yvinec,
"Dynamic behavior of stochastic gene expression models in the presence of bursting",
SIAM Journal on Applied Mathematics 73 (2013), Section 3.1, equations (3.1)–(3.7)
and Theorem 2; Section 3.2, equations (3.8)–(3.11) and Corollary 3.
https://doi.org/10.48550/arXiv.1301.1797. -/
theorem_wanted stationary_law_and_convergence (γ lam h : ℕ → ℝ)
    (hlam₀ : 0 < lam 0) (hγ₀ : γ 0 = 0)
    (hγ : ∀ n, 0 < n → 0 < γ n)
    (hlam : ∀ n, 0 < n → 0 ≤ lam n)
    (hh : ∀ n, 0 < n → 0 ≤ h n)
    (hsum : HasSum (fun n : ℕ => h (n + 1)) 1) :
    (∀ p : ℕ → ℝ,
      (∀ n, masterRHS γ lam h p n = 0) ↔ IsStationaryRecursion γ lam h p) ∧
    (∀ a : ℝ, ∃! p : ℕ → ℝ, p 0 = a ∧ IsStationaryRecursion γ lam h p) ∧
    (∀ pStar : State, IsStationaryRecursion γ lam h pStar →
      (∀ n, 0 < pStar n) → IsProbabilityVector pStar →
      HasFiniteRateMoment γ lam pStar →
      ∀ v : State, IsProbabilityVector v → HasFiniteRateMoment γ lam v →
        ∃ P : ℝ → State, IsMasterSolution γ lam h v P ∧
          (∀ Q : ℝ → State, IsMasterSolution γ lam h v Q →
            Set.EqOn Q P (Set.Ici 0)) ∧
          (∀ t, 0 < t → IsProbabilityVector (P t)) ∧
          Tendsto (fun t => ‖P t - pStar‖) atTop (𝓝 0)) ∧
    (∀ b : ℝ, 0 < b → b < 1 →
      (∀ k : ℕ, 0 < k → h k = (1 - b) * b ^ (k - 1)) →
      (∀ l, burstTail h l = b ^ l) ∧
      (∀ p : ℕ → ℝ, IsStationaryRecursion γ lam h p →
        ∀ n : ℕ, 0 < n → p n = p 0 *
          ∏ k ∈ Finset.Icc 1 n, (lam (k - 1) + b * γ (k - 1)) / γ k) ∧
      ((∃ r : ℝ, r < 1 - b ∧ ∀ᶠ n : ℕ in atTop, lam n / γ n ≤ r) →
        (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ γ n) →
        ∃ pStar : State, IsStationaryRecursion γ lam h pStar ∧
          (∀ n, 0 < pStar n) ∧ IsProbabilityVector pStar ∧
          HasFiniteRateMoment γ lam pStar))

end WantedExt.Biology.BurstingMasterEquationWanted
