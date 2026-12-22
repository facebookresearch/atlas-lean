/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.LocalSurrogate
public import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecificLimits.Normed
import MathlibExt.InformationTheory.MeasurePinsker
import MathlibExt.Probability.PoincareMixing

/-!
# Trust-region policy improvement bound

The expected return of a new stochastic policy is at least the local surrogate around the old
policy minus a penalty quadratic in the largest per-state total variation distance between the
two policies. In the form with the maximal Kullback–Leibler divergence, maximizing the penalized
surrogate with exact advantages gives policies whose returns never decrease.

## Main results

* `policyObjective_ge_localSurrogate_sub`: for an initial probability vector, the return of a
  stochastic policy $\tilde\pi$ is at least $L_\pi(\tilde\pi) - C_\pi \alpha^2$, with $\alpha$
  the maximal total variation distance between $\pi$ and $\tilde\pi$, $\varepsilon_\pi$ the
  largest absolute advantage of $\pi$ and $C_\pi = 4 \varepsilon_\pi \gamma / (1 - \gamma)^2$; it
  is at least $L_\pi(\tilde\pi) - C_\pi D^{\max}_{\mathrm{KL}}(\pi, \tilde\pi)$ in the extended
  reals; and, for a sequence of policies with the penalized surrogates $M_i$ around them,
  $\eta(\pi_{i+1}) - \eta(\pi_i) \ge M_i(\pi_{i+1}) - M_i(\pi_i)$, the returns being nondecreasing
  when each $\pi_{i+1}$ maximizes $M_i$.
* `policyObjective_ge_localSurrogate_sub_maxTVDist`,
  `policyObjective_ge_localSurrogate_sub_maxKLDiv` and `policyObjective_sub_policyObjective_ge`:
  the three parts separately; `penalizedSurrogate` is $M_i$.

## Implementation notes

* The rewards $r(s, a)$ of the Markov decision process may depend on the action; a reward of the
  state alone is the case $r(s, a) = r(s)$. The discount is any $0 \le \gamma < 1$.
* The proof follows the perturbation argument: the performance difference lemma writes
  $\eta(\tilde\pi) - L_\pi(\tilde\pi)$ as
  $\sum_s (\rho_{\tilde\pi}(s) - \rho_\pi(s)) \bar A(s)$ with
  $\bar A(s) = \sum_a \tilde\pi(a \mid s) A_\pi(s, a)$; $|\bar A(s)| \le 2 \alpha \varepsilon_\pi$,
  as the advantage of $\pi$ averages to zero under $\pi$; and the laws of the state at time $t$
  under the two policies are at total variation $t \alpha$ at most, so that
  $\sum_s |\rho_{\tilde\pi}(s) - \rho_\pi(s)| \le 2 \alpha \gamma / (1 - \gamma)^2$.
* The extended reals give $C_\pi D^{\max}_{\mathrm{KL}}$ the value $0$ when $C_\pi = 0$ and
  $D^{\max}_{\mathrm{KL}} = \infty$.
* The Kullback–Leibler divergence is that of the laws of the action distributions, for a
  σ-algebra on the actions in which every singleton is measurable.

## References

* J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy
  Optimization*, arXiv:1502.05477v5: Section 3, Theorem 1 and equations (8) to (10), Algorithm 1,
  and Appendix B (the perturbation proof).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset Matrix Filter Topology MeasureTheory InformationTheory StochasticPolicy
open Cslib.MachineLearning.GraphicalModels (stdSimplexMeasure)
open scoped ENNReal

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] {M : MDP S A ℝ} {γ : ℝ}

/-! ### Distances along the chain -/

section Chain

omit [DecidableEq S] in
-- A row vector times a matrix, in absolute values, is bounded by the row sums of the matrix.
private theorem sum_abs_vecMul_le_mul {Q : Matrix S S ℝ} {c : ℝ}
    (hQ : ∀ s, ∑ s', |Q s s'| ≤ c) (x : S → ℝ) :
    ∑ s', |(x ᵥ* Q) s'| ≤ (∑ s, |x s|) * c := by
  calc ∑ s', |(x ᵥ* Q) s'| ≤ ∑ s', ∑ s, |x s| * |Q s s'| := by
        refine Finset.sum_le_sum fun s' _ => ?_
        simp only [vecMul, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun s _ => abs_mul _ _
    _ = ∑ s, |x s| * ∑ s', |Q s s'| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
    _ ≤ ∑ s, |x s| * c :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hQ s) (abs_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

omit [DecidableEq S] in
-- The transition matrices of two stochastic policies differ, row by row, by at most twice the
-- total variation distance of their action distributions.
private theorem sum_abs_policyKernel_sub_le (hM : M.Stochastic) (π π' : StochasticPolicy S A)
    (s : S) :
    ∑ s', |policyKernel M π' s s' - policyKernel M π s s'| ≤
      2 * MathlibExt.Probability.MarkovMixing.tvDist (π.prob s) (π'.prob s) := by
  calc ∑ s', |policyKernel M π' s s' - policyKernel M π s s'|
      ≤ ∑ s', ∑ a, |π'.prob s a - π.prob s a| * M.prob s a s' := by
        refine Finset.sum_le_sum fun s' _ => ?_
        simp only [policyKernel, ← Finset.sum_sub_distrib, ← sub_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (hM.1 s a s')]
    _ = ∑ a, |π'.prob s a - π.prob s a| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum, hM.2 s a, mul_one]
    _ = 2 * MathlibExt.Probability.MarkovMixing.tvDist (π.prob s) (π'.prob s) := by
        simp only [MathlibExt.Probability.MarkovMixing.tvDist]
        rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
        exact Finset.sum_congr rfl fun a _ => abs_sub_comm _ _

-- The laws of the state at time `t` from a probability vector `μ` in two row-stochastic chains
-- whose rows differ by at most `c` are at distance `t c` at most.
private theorem sum_abs_vecMul_pow_sub_le {P P' : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    (hP' : P' ∈ rowStochastic ℝ S) {c : ℝ} (hc : ∀ s, ∑ s', |P' s s' - P s s'| ≤ c)
    {μ : S → ℝ} (hμ0 : ∀ s, 0 ≤ μ s) (hμ1 : ∑ s, μ s = 1) (t : ℕ) :
    ∑ s, |(μ ᵥ* P' ^ t) s - (μ ᵥ* P ^ t) s| ≤ t * c := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hPt := mem_rowStochastic_iff_sum.1 (pow_mem hP t)
    have hν0 : ∀ s, 0 ≤ (μ ᵥ* P ^ t) s := fun s =>
      Finset.sum_nonneg fun s₀ _ => mul_nonneg (hμ0 s₀) (hPt.1 s₀ s)
    have hν1 : ∑ s, (μ ᵥ* P ^ t) s = 1 := by
      simp only [vecMul, dotProduct]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hPt.2, mul_one, hμ1]
    have e : ∀ s, (μ ᵥ* P' ^ (t + 1)) s - (μ ᵥ* P ^ (t + 1)) s =
        ((μ ᵥ* P' ^ t - μ ᵥ* P ^ t) ᵥ* P') s + ((μ ᵥ* P ^ t) ᵥ* (P' - P)) s := fun s => by
      rw [pow_succ, pow_succ, ← vecMul_vecMul, ← vecMul_vecMul, sub_vecMul, vecMul_sub]
      simp only [Pi.sub_apply]
      ring
    have hc' : ∀ s, ∑ s', |(P' - P) s s'| ≤ c := fun s => by simpa using hc s
    calc ∑ s, |(μ ᵥ* P' ^ (t + 1)) s - (μ ᵥ* P ^ (t + 1)) s|
        ≤ ∑ s, |((μ ᵥ* P' ^ t - μ ᵥ* P ^ t) ᵥ* P') s| +
            ∑ s, |((μ ᵥ* P ^ t) ᵥ* (P' - P)) s| := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun s _ => (e s).symm ▸ abs_add_le _ _
      _ ≤ ∑ s, |(μ ᵥ* P' ^ t - μ ᵥ* P ^ t) s| + (∑ s, |(μ ᵥ* P ^ t) s|) * c := by
          refine add_le_add ?_ (sum_abs_vecMul_le_mul hc' _)
          have h := MathlibExt.Probability.PoincareMixing.tvDist_vecMul_le hP'
            (μ ᵥ* P' ^ t) (μ ᵥ* P ^ t)
          simp only [MathlibExt.Probability.MarkovMixing.tvDist] at h
          rw [sub_vecMul]
          simp only [Pi.sub_apply]
          linarith
      _ = ∑ s, |(μ ᵥ* P' ^ t) s - (μ ᵥ* P ^ t) s| + c := by
          simp only [Pi.sub_apply, abs_of_nonneg (hν0 _), hν1, one_mul]
      _ ≤ t * c + c := by linarith
      _ = ((t + 1 : ℕ) : ℝ) * c := by push_cast; ring

end Chain

/-! ### The bound -/

section Bound

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

include hM hγ0 hγ1

-- The visitation frequencies of two policies from a probability vector differ, in total, by at
-- most `2 α γ / (1 - γ)²`, with `α` the maximal total variation distance of the policies.
private theorem sum_abs_visitationFrequency_sub_le {μ : S → ℝ} (hμ0 : ∀ s, 0 ≤ μ s)
    (hμ1 : ∑ s, μ s = 1) (π π' : StochasticPolicy S A) :
    ∑ s, |visitationFrequency hM hγ0 hγ1 μ π' s - visitationFrequency hM hγ0 hγ1 μ π s| ≤
      2 * maxTVDist π π' * (γ / (1 - γ) ^ 2) := by
  have hc : ∀ s, ∑ s', |policyKernel M π' s s' - policyKernel M π s s'| ≤ 2 * maxTVDist π π' :=
    fun s => (sum_abs_policyKernel_sub_le hM π π' s).trans
      (by linarith [tvDist_le_maxTVDist π π' s])
  have hd := sum_abs_vecMul_pow_sub_le (policyKernel_mem hM π) (policyKernel_mem hM π') hc hμ0 hμ1
  -- Each difference is the series of the differences of the laws of the state at time `t`.
  have hs : ∀ s, HasSum (fun t => γ ^ t *
      ((μ ᵥ* policyKernel M π' ^ t) s - (μ ᵥ* policyKernel M π ^ t) s))
      (visitationFrequency hM hγ0 hγ1 μ π' s - visitationFrequency hM hγ0 hγ1 μ π s) :=
    fun s => by
      have h := (hasSum_visitationFrequency hM hγ0 hγ1 μ π' s).sub
        (hasSum_visitationFrequency hM hγ0 hγ1 μ π s)
      refine h.congr_fun fun t => ?_
      simp only [vecMul, dotProduct, mul_sub]
  -- The signs of the differences.
  have hsign : ∀ y : ℝ, ∃ e : ℝ, e * y = |y| ∧ ∀ z : ℝ, e * z ≤ |z| := fun y => by
    rcases le_or_gt 0 y with h | h
    · exact ⟨1, by rw [one_mul, abs_of_nonneg h], fun z => by rw [one_mul]; exact le_abs_self z⟩
    · exact ⟨-1, by rw [neg_one_mul, abs_of_neg h], fun z => by
        rw [neg_one_mul]
        exact neg_le_abs z⟩
  choose e he he1 using fun s =>
    hsign (visitationFrequency hM hγ0 hγ1 μ π' s - visitationFrequency hM hγ0 hγ1 μ π s)
  have hsum : HasSum (fun t => ∑ s, e s * (γ ^ t *
      ((μ ᵥ* policyKernel M π' ^ t) s - (μ ᵥ* policyKernel M π ^ t) s)))
      (∑ s, |visitationFrequency hM hγ0 hγ1 μ π' s - visitationFrequency hM hγ0 hγ1 μ π s|) := by
    rw [← Finset.sum_congr rfl fun s _ => he s]
    exact hasSum_sum fun s _ => (hs s).mul_left (e s)
  have hγn : ‖γ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hγ0]; exact hγ1
  have hgeom : HasSum (fun t : ℕ => 2 * maxTVDist π π' * ((t : ℝ) * γ ^ t))
      (2 * maxTVDist π π' * (γ / (1 - γ) ^ 2)) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) hγn).mul_left (2 * maxTVDist π π')
  refine hasSum_le (fun t => ?_) hsum hgeom
  calc ∑ s, e s * (γ ^ t * ((μ ᵥ* policyKernel M π' ^ t) s - (μ ᵥ* policyKernel M π ^ t) s))
      ≤ ∑ s, γ ^ t * |(μ ᵥ* policyKernel M π' ^ t) s - (μ ᵥ* policyKernel M π ^ t) s| := by
        refine Finset.sum_le_sum fun s _ => (he1 s _).trans (le_of_eq ?_)
        rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
    _ = γ ^ t * ∑ s, |(μ ᵥ* policyKernel M π' ^ t) s - (μ ᵥ* policyKernel M π ^ t) s| := by
        rw [Finset.mul_sum]
    _ ≤ γ ^ t * (t * (2 * maxTVDist π π')) :=
        mul_le_mul_of_nonneg_left (hd t) (pow_nonneg hγ0 t)
    _ = 2 * maxTVDist π π' * ((t : ℝ) * γ ^ t) := by ring

omit hγ0 hγ1 in
-- The averaged advantage of `π'` over `π` is at most `2 D_TV ε` in absolute value, for an upper
-- bound `ε` on the absolute advantages of `π`.
private theorem abs_sum_prob_mul_advantage_le (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π π' : StochasticPolicy S A) {ε : ℝ}
    (hε : ∀ s a, |advantage hM hγ0 hγ1 π s a| ≤ ε) (s : S) :
    |∑ a, π'.prob s a * advantage hM hγ0 hγ1 π s a| ≤
      2 * MathlibExt.Probability.MarkovMixing.tvDist (π.prob s) (π'.prob s) * ε := by
  have h0 := sum_prob_mul_advantage hM hγ0 hγ1 π s
  calc |∑ a, π'.prob s a * advantage hM hγ0 hγ1 π s a|
      = |∑ a, (π'.prob s a - π.prob s a) * advantage hM hγ0 hγ1 π s a| := by
        simp only [sub_mul, Finset.sum_sub_distrib, h0, sub_zero]
    _ ≤ ∑ a, |π'.prob s a - π.prob s a| * ε := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hε s a) (abs_nonneg _)
    _ = 2 * MathlibExt.Probability.MarkovMixing.tvDist (π.prob s) (π'.prob s) * ε := by
        rw [← Finset.sum_mul]
        simp only [MathlibExt.Probability.MarkovMixing.tvDist]
        rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
        congr 1
        exact Finset.sum_congr rfl fun a _ => abs_sub_comm _ _

-- The largest absolute advantage bounds every absolute advantage and is nonnegative.
private theorem abs_advantage_le_iSup (π : StochasticPolicy S A) (s : S) (a : A) :
    |advantage hM hγ0 hγ1 π s a| ≤ ⨆ s', ⨆ a', |advantage hM hγ0 hγ1 π s' a'| := by
  have hb : ∀ s', BddAbove (Set.range fun a' => |advantage hM hγ0 hγ1 π s' a'|) := fun s' =>
    (Set.finite_range _).bddAbove
  exact le_ciSup_of_le ((Set.finite_range _).bddAbove) s (le_ciSup (hb s) a)

omit hM hγ0 hγ1 in
private theorem iSup_abs_advantage_nonneg (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : StochasticPolicy S A) : 0 ≤ ⨆ s, ⨆ a, |advantage hM hγ0 hγ1 π s a| :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _

omit [Fintype S] [DecidableEq S] hM hγ0 hγ1 in
private theorem maxTVDist_nonneg (π π' : StochasticPolicy S A) : 0 ≤ maxTVDist π π' :=
  Real.iSup_nonneg fun s => by
    simp only [MathlibExt.Probability.MarkovMixing.tvDist]
    positivity

-- The total variation bound.
theorem policyObjective_ge_localSurrogate_sub_maxTVDist {μ : S → ℝ} (hμ0 : ∀ s, 0 ≤ μ s)
    (hμ1 : ∑ s, μ s = 1) (π π' : StochasticPolicy S A) :
    localSurrogate hM hγ0 hγ1 μ π π' -
        4 * (⨆ s, ⨆ a, |advantage hM hγ0 hγ1 π s a|) * γ / (1 - γ) ^ 2 * maxTVDist π π' ^ 2 ≤
      policyObjective hM hγ0 hγ1 μ π' := by
  set ε := ⨆ s, ⨆ a, |advantage hM hγ0 hγ1 π s a|
  set α := maxTVDist π π'
  set ρ := visitationFrequency hM hγ0 hγ1 μ π
  set ρ' := visitationFrequency hM hγ0 hγ1 μ π'
  set Ā := fun s => ∑ a, π'.prob s a * advantage hM hγ0 hγ1 π s a
  have hε0 : 0 ≤ ε := iSup_abs_advantage_nonneg hM hγ0 hγ1 π
  have hα0 : 0 ≤ α := maxTVDist_nonneg π π'
  have hĀ : ∀ s, |Ā s| ≤ 2 * α * ε := fun s =>
    (abs_sum_prob_mul_advantage_le hM hγ0 hγ1 π π' (abs_advantage_le_iSup hM hγ0 hγ1 π) s).trans
      (mul_le_mul_of_nonneg_right (by linarith [tvDist_le_maxTVDist π π' s]) hε0)
  have hρ := sum_abs_visitationFrequency_sub_le hM hγ0 hγ1 hμ0 hμ1 π π'
  have hη := policyObjective_eq_add_sum_visitationFrequency hM hγ0 hγ1 μ π π'
  have hdiff : policyObjective hM hγ0 hγ1 μ π' - localSurrogate hM hγ0 hγ1 μ π π' =
      ∑ s, (ρ' s - ρ s) * Ā s := by
    rw [hη, localSurrogate]
    simp only [sub_mul, Finset.sum_sub_distrib, ρ, ρ', Ā]
    ring
  have hlow : -(∑ s, |ρ' s - ρ s|) * (2 * α * ε) ≤ ∑ s, (ρ' s - ρ s) * Ā s := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have h1 := abs_mul (ρ' s - ρ s) (Ā s)
    have h2 := neg_abs_le ((ρ' s - ρ s) * Ā s)
    have h3 : |ρ' s - ρ s| * |Ā s| ≤ |ρ' s - ρ s| * (2 * α * ε) :=
      mul_le_mul_of_nonneg_left (hĀ s) (abs_nonneg _)
    linarith
  have hfinal : (∑ s, |ρ' s - ρ s|) * (2 * α * ε) ≤ 2 * α * (γ / (1 - γ) ^ 2) * (2 * α * ε) :=
    mul_le_mul_of_nonneg_right hρ (by positivity)
  have h1γ : (0 : ℝ) < (1 - γ) ^ 2 := pow_pos (by linarith) 2
  have hkey : 2 * α * (γ / (1 - γ) ^ 2) * (2 * α * ε) = 4 * ε * γ / (1 - γ) ^ 2 * α ^ 2 := by
    field_simp
    ring
  linarith

/-! ### The Kullback–Leibler form and the policy iteration -/

section Divergence

variable [MeasurableSpace A] [MeasurableSingletonClass A]

omit [Fintype S] [DecidableEq S] hM hγ0 hγ1 in
-- The maximal divergence of a policy from itself is `0`.
private theorem maxKLDiv_self (π : StochasticPolicy S A) : maxKLDiv π π = 0 := by
  simp [maxKLDiv, klDiv_self]

omit [Fintype S] [DecidableEq S] hM hγ0 hγ1 in
-- The square of the maximal total variation distance is at most the maximal divergence.
private theorem ofReal_maxTVDist_sq_le_maxKLDiv [Finite S] (π π' : StochasticPolicy S A) :
    ENNReal.ofReal (maxTVDist π π' ^ 2) ≤ maxKLDiv π π' := by
  rcases isEmpty_or_nonempty S with hS | hS
  · simp [maxTVDist]
  · obtain ⟨s, hs⟩ := exists_maxTVDist_eq π π'
    rw [← hs]
    have hp :=
      MathlibExt.InformationTheory.MeasurePinsker.ofReal_two_mul_totalVariationDist_sq_le_klDiv
        (stdSimplexMeasure (π s)) (stdSimplexMeasure (π' s))
    have ht := tvDist_eq_totalVariationDist (π s) (π' s)
    have ht' : MathlibExt.Probability.MarkovMixing.tvDist (π.prob s) (π'.prob s) =
        MathlibExt.Probability.MarkovMixing.tvDist (π s).weights (π' s).weights := rfl
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      ((hp.trans_eq rfl).trans (klDiv_le_maxKLDiv π π' s))
    rw [ht', ht]
    nlinarith [sq_nonneg (MathlibExt.Probability.TotalVariationDistance.totalVariationDist
      (stdSimplexMeasure (π s)) (stdSimplexMeasure (π' s)))]

-- The Kullback–Leibler form of the bound, in the extended reals.
theorem policyObjective_ge_localSurrogate_sub_maxKLDiv {μ : S → ℝ} (hμ0 : ∀ s, 0 ≤ μ s)
    (hμ1 : ∑ s, μ s = 1) (π π' : StochasticPolicy S A) :
    ((localSurrogate hM hγ0 hγ1 μ π π' : ℝ) : EReal) -
        ((4 * (⨆ s, ⨆ a, |advantage hM hγ0 hγ1 π s a|) * γ / (1 - γ) ^ 2 : ℝ) : EReal) *
          ((maxKLDiv π π' : ℝ≥0∞) : EReal) ≤
      ((policyObjective hM hγ0 hγ1 μ π' : ℝ) : EReal) := by
  set C := 4 * (⨆ s, ⨆ a, |advantage hM hγ0 hγ1 π s a|) * γ / (1 - γ) ^ 2 with hCdef
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (iSup_abs_advantage_nonneg hM hγ0 hγ1 π)) hγ0) (sq_nonneg _)
  have hTV := policyObjective_ge_localSurrogate_sub_maxTVDist hM hγ0 hγ1 hμ0 hμ1 π π'
  rw [← hCdef] at hTV
  have hD := ofReal_maxTVDist_sq_le_maxKLDiv π π'
  by_cases htop : maxKLDiv π π' = ⊤
  · rw [htop, EReal.coe_ennreal_top]
    rcases hC.eq_or_lt with h0 | hpos
    · rw [← h0, EReal.coe_zero, zero_mul, sub_zero, EReal.coe_le_coe_iff]
      rw [← h0, zero_mul, sub_zero] at hTV
      exact hTV
    · rw [EReal.coe_mul_top_of_pos hpos, EReal.sub_top]
      exact bot_le
  · rw [← EReal.coe_ennreal_toReal htop, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hα : maxTVDist π π' ^ 2 ≤ (maxKLDiv π π').toReal :=
      (ENNReal.ofReal_le_iff_le_toReal htop).1 hD
    nlinarith [mul_le_mul_of_nonneg_left hα hC]

-- The penalized surrogate `M(π, π') = L_π(π') - C_π D^max_KL(π, π')` around `π`, with
-- `C_π = 4 ε_π γ / (1 - γ)²` and `ε_π` the largest absolute advantage of `π`, in the extended
-- reals.
@[nolint docBlame]
noncomputable def penalizedSurrogate (μ : S → ℝ) (π π' : StochasticPolicy S A) : EReal :=
  ((localSurrogate hM hγ0 hγ1 μ π π' : ℝ) : EReal) -
    ((4 * (⨆ s, ⨆ a, |advantage hM hγ0 hγ1 π s a|) * γ / (1 - γ) ^ 2 : ℝ) : EReal) *
      ((maxKLDiv π π' : ℝ≥0∞) : EReal)

-- The policy iteration on the penalized surrogate.
theorem policyObjective_sub_policyObjective_ge {μ : S → ℝ} (hμ0 : ∀ s, 0 ≤ μ s)
    (hμ1 : ∑ s, μ s = 1) (π : ℕ → StochasticPolicy S A) :
    (∀ i, penalizedSurrogate hM hγ0 hγ1 μ (π i) (π (i + 1)) -
          penalizedSurrogate hM hγ0 hγ1 μ (π i) (π i) ≤
        ((policyObjective hM hγ0 hγ1 μ (π (i + 1)) : ℝ) : EReal) -
          ((policyObjective hM hγ0 hγ1 μ (π i) : ℝ) : EReal)) ∧
      ((∀ i π', penalizedSurrogate hM hγ0 hγ1 μ (π i) π' ≤
          penalizedSurrogate hM hγ0 hγ1 μ (π i) (π (i + 1))) →
        Monotone fun i => policyObjective hM hγ0 hγ1 μ (π i)) := by
  have hself : ∀ π₀, penalizedSurrogate hM hγ0 hγ1 μ π₀ π₀ =
      ((policyObjective hM hγ0 hγ1 μ π₀ : ℝ) : EReal) := fun π₀ => by
    rw [penalizedSurrogate, maxKLDiv_self, localSurrogate_self, EReal.coe_ennreal_zero, mul_zero,
      sub_zero]
  have hle : ∀ π₀ π₁, penalizedSurrogate hM hγ0 hγ1 μ π₀ π₁ ≤
      ((policyObjective hM hγ0 hγ1 μ π₁ : ℝ) : EReal) := fun π₀ π₁ =>
    policyObjective_ge_localSurrogate_sub_maxKLDiv hM hγ0 hγ1 hμ0 hμ1 π₀ π₁
  refine ⟨fun i => ?_, fun hmax => monotone_nat_of_le_succ fun i => ?_⟩
  · rw [hself]
    exact EReal.sub_le_sub (hle _ _) le_rfl
  · exact EReal.coe_le_coe_iff.1
      ((hself (π i)).symm.le.trans ((hmax i (π i)).trans (hle (π i) (π (i + 1)))))

/-- **Trust-region policy improvement bound.** Let $S$ and $A$ be finite sets of states and
actions, and let a Markov decision process on them have real rewards $r(s, a)$ and transition
probabilities $P(s' \mid s, a)$, nonnegative and summing to $1$ over $s'$. Let $0 \le \gamma < 1$
be a discount and $\rho_0$ a probability distribution on $S$. For stochastic policies $\pi$,
which give each state $s$ a probability vector $\pi(\cdot \mid s)$ on $A$, let $V_\pi$, $Q_\pi$
and $A_\pi = Q_\pi - V_\pi$ be the value, the action value and the advantage of $\pi$ with
discount $\gamma$, let $\eta(\pi) = \sum_s \rho_0(s) V_\pi(s)$ be its expected return, let
$\rho_\pi(s) = \sum_{t \ge 0} \gamma^t \Pr(s_t = s)$ be its unnormalized discounted visitation
frequency, where $s_0 \sim \rho_0$, $a_t \sim \pi(\cdot \mid s_t)$ and
$s_{t+1} \sim P(\cdot \mid s_t, a_t)$, and let

$$L_\pi(\tilde\pi) = \eta(\pi) + \sum_{s \in S} \rho_\pi(s) \sum_{a \in A}
\tilde\pi(a \mid s)\, A_\pi(s, a)$$

be the local surrogate of the return of a policy $\tilde\pi$ around $\pi$. Write
$D_{\mathrm{TV}}(p \,\|\, q) = \frac12 \sum_{a \in A} |p(a) - q(a)|$ and let
$D^{\max}_{\mathrm{TV}}(\pi, \tilde\pi)$ and
$D^{\max}_{\mathrm{KL}}(\pi, \tilde\pi) \in [0, \infty]$ be the maxima over the states $s$ of
$D_{\mathrm{TV}}(\pi(\cdot \mid s) \,\|\, \tilde\pi(\cdot \mid s))$ and of the Kullback–Leibler
divergence $\mathrm{KL}(\pi(\cdot \mid s) \,\|\, \tilde\pi(\cdot \mid s))$ of their laws, for a
σ-algebra on $A$ in which every singleton is measurable, with the natural logarithm; it is
$\infty$ unless $\pi(\cdot \mid s)$ is absolutely continuous with respect to
$\tilde\pi(\cdot \mid s)$. Let $\varepsilon_\pi = \max_{s, a} |A_\pi(s, a)|$ and
$C_\pi = 4 \varepsilon_\pi \gamma / (1 - \gamma)^2$. Then:

* for all stochastic policies $\pi$ and $\tilde\pi$, with
  $\alpha = D^{\max}_{\mathrm{TV}}(\pi, \tilde\pi)$,
  $\eta(\tilde\pi) \ge L_\pi(\tilde\pi) - C_\pi \alpha^2$;
* for all stochastic policies $\pi$ and $\tilde\pi$,
  $\eta(\tilde\pi) \ge L_\pi(\tilde\pi) - C_\pi D^{\max}_{\mathrm{KL}}(\pi, \tilde\pi)$, in the
  extended reals, with $0 \cdot \infty = 0$;
* for every sequence of stochastic policies $\pi_0, \pi_1, \ldots$, with
  $M_i(\pi) = L_{\pi_i}(\pi) - C_{\pi_i} D^{\max}_{\mathrm{KL}}(\pi_i, \pi)$ in the extended reals,
  $\eta(\pi_{i+1}) - \eta(\pi_i) \ge M_i(\pi_{i+1}) - M_i(\pi_i)$ for every $i$;
* if moreover each $\pi_{i+1}$ maximizes $M_i$ over all stochastic policies, then
  $\eta(\pi_0) \le \eta(\pi_1) \le \eta(\pi_2) \le \cdots$.

Source: J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, "Trust Region Policy
Optimization", arXiv:1502.05477v5, https://arxiv.org/abs/1502.05477v5, Section 3, Theorem 1,
equations (8) to (10) and Algorithm 1, which are stated there for a reward $r(s)$ of the state,
a discount $\gamma \in (0, 1)$ and an initial distribution $\rho_0$; here the reward may depend on
the action and $\gamma = 0$ is allowed, and the proof is derived here, by a perturbation argument
as in Appendix B. -/
theorem policyObjective_ge_localSurrogate_sub {μ : S → ℝ} (hμ0 : ∀ s, 0 ≤ μ s)
    (hμ1 : ∑ s, μ s = 1) :
    (∀ π π' : StochasticPolicy S A, localSurrogate hM hγ0 hγ1 μ π π' -
        4 * (⨆ s, ⨆ a, |advantage hM hγ0 hγ1 π s a|) * γ / (1 - γ) ^ 2 * maxTVDist π π' ^ 2 ≤
      policyObjective hM hγ0 hγ1 μ π') ∧
    (∀ π π' : StochasticPolicy S A, ((localSurrogate hM hγ0 hγ1 μ π π' : ℝ) : EReal) -
        ((4 * (⨆ s, ⨆ a, |advantage hM hγ0 hγ1 π s a|) * γ / (1 - γ) ^ 2 : ℝ) : EReal) *
          ((maxKLDiv π π' : ℝ≥0∞) : EReal) ≤
      ((policyObjective hM hγ0 hγ1 μ π' : ℝ) : EReal)) ∧
    ∀ π : ℕ → StochasticPolicy S A,
      (∀ i, penalizedSurrogate hM hγ0 hγ1 μ (π i) (π (i + 1)) -
            penalizedSurrogate hM hγ0 hγ1 μ (π i) (π i) ≤
          ((policyObjective hM hγ0 hγ1 μ (π (i + 1)) : ℝ) : EReal) -
            ((policyObjective hM hγ0 hγ1 μ (π i) : ℝ) : EReal)) ∧
        ((∀ i π', penalizedSurrogate hM hγ0 hγ1 μ (π i) π' ≤
            penalizedSurrogate hM hγ0 hγ1 μ (π i) (π (i + 1))) →
          Monotone fun i => policyObjective hM hγ0 hγ1 μ (π i)) :=
  ⟨policyObjective_ge_localSurrogate_sub_maxTVDist hM hγ0 hγ1 hμ0 hμ1,
    policyObjective_ge_localSurrogate_sub_maxKLDiv hM hγ0 hγ1 hμ0 hμ1,
    policyObjective_sub_policyObjective_ge hM hγ0 hγ1 hμ0 hμ1⟩

end Divergence

end Bound

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
