/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.Contraction
public import CSLibExt.Algorithms.Lean.MDP.QBellman

/-!
# Convergence of tabular Q-learning and TD(0)

Watkins and Dayan (1992), the Theorem of Section 2 (p. 282), in the asynchronous form of
Tsitsiklis (1994), Section 7 and Theorem 4(a): for a Markov decision process with finitely many
states and actions, stochastic transition rows and discount `0 ≤ γ < 1`, tabular Q-learning is
the asynchronous iteration with the Q-form Bellman operator `qBellman M γ`, and under the
hypotheses of Tsitsiklis's Theorem 3 (`ae_tendsto_of_contraction`) its iterates converge almost
surely to the optimal action values `optimalQ` (`ae_tendsto_optimalQ`). The filtration, the
noise moments and the update rule are hypotheses: the noise is the sampled update target minus
its conditional mean, with the contract `IsCenteredNoise` and the envelope `A + B * M₁(t) ^ 2`.

Every state-action pair is updated infinitely often. Divergent step sums imply it
(`frequently_pos_of_tendsto_sum`), and `ae_tendsto_optimalQ_of_updateTimes` assumes it
explicitly: `n i k ω` is the time of the `k`-th update of the pair `i`, strictly increasing in
`k`, the steps vanish at every other time, and condition (3) of Watkins and Dayan is stated
along the updates.

For a deterministic stationary policy `π`, tabular TD(0) policy evaluation is the same
iteration with the Bellman operator `policyBellman M γ π` of `π`, which contracts toward the
policy value in the unit-weight maximum norm
(`weightedMaxNorm_policyBellman_sub_policyValue_le`), so its iterates converge almost surely to
`policyValue` (`ae_tendsto_policyValue`, `ae_tendsto_policyValue_of_updateTimes`). This is an
instance of Tsitsiklis's Theorem 3; neither source states it as a theorem.

## References

* C. J. C. H. Watkins and P. Dayan, *Technical Note: Q-Learning*, Machine Learning 8 (1992),
  279-292.
* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16
  (1994), 185-202.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration

open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging

open Cslib.MachineLearning.StochasticApproximation.ScaledIterate

open Cslib.MachineLearning.StochasticApproximation.Contraction

namespace Cslib.Algorithms.Lean.MarkovDecision

/-! ## The Bellman operator of a policy in the unit-weight norm -/

/-- **Lipschitz form in the unit-weight norm.** For a Markov decision process with finitely
many states, real rewards and stochastic transition rows, `γ ≥ 0` and a deterministic
stationary policy `π`, the Bellman operator `T_π` of `π` is `γ`-Lipschitz in the weighted
maximum norm with unit weights: `‖T_π V - T_π W‖ ≤ γ ‖V - W‖` for all `V` and `W`. -/
theorem weightedMaxNorm_policyBellman_sub_le {S A : Type*} [Fintype S] {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (π : S → A) (V W : S → ℝ) :
    weightedMaxNorm (fun _ => 1) (policyBellman M γ π V - policyBellman M γ π W) ≤
      γ * weightedMaxNorm (fun _ => 1) (V - W) := by
  refine weightedMaxNorm_le (fun _ => zero_lt_one) ?_ ?_
  · exact mul_nonneg hγ0 (weightedMaxNorm_nonneg (fun _ => zero_lt_one) _)
  · intro s
    have hpt : ∀ q, |V q - W q| ≤ weightedMaxNorm (fun _ => 1) (V - W) := by
      intro q
      simpa only [Pi.sub_apply, one_mul] using
        abs_le_mul_weightedMaxNorm (fun _ => zero_lt_one) (V - W) q
    simpa only [Pi.sub_apply, one_mul] using abs_policyBellman_sub_le hM hγ0 π hpt s

/-- **Contraction toward the policy value in the unit-weight norm.** For a Markov decision
process with finitely many states, real rewards and stochastic transition rows, `0 ≤ γ < 1` and
a deterministic stationary policy `π` with value `V^π = policyValue M γ hM hγ0 hγ1 π`,
`‖T_π V - V^π‖ ≤ γ ‖V - V^π‖` in the weighted maximum norm with unit weights, for every `V`:
Assumption 5 of Tsitsiklis (1994) for `T_π`, with unit weights and `β = γ`. -/
theorem weightedMaxNorm_policyBellman_sub_policyValue_le {S A : Type*} [Fintype S]
    {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A)
    (V : S → ℝ) :
    weightedMaxNorm (fun _ => 1) (policyBellman M γ π V - policyValue M γ hM hγ0 hγ1 π) ≤
      γ * weightedMaxNorm (fun _ => 1) (V - policyValue M γ hM hγ0 hγ1 π) := by
  have hfix := policyBellman_policyValue hM hγ0 hγ1 π
  have hle := weightedMaxNorm_policyBellman_sub_le hM hγ0 π V (policyValue M γ hM hγ0 hγ1 π)
  rwa [hfix] at hle

/-- **Continuity.** For a Markov decision process with finitely many states and real rewards
and transition values, every real `γ` and every deterministic stationary policy `π`, the
Bellman operator of `π` on real-valued functions of the states is continuous. -/
theorem continuous_policyBellman {S A : Type*} [Fintype S] (M : MDP S A ℝ) (γ : ℝ)
    (π : S → A) : Continuous (policyBellman M γ π) := by
  rw [continuous_pi_iff]
  intro s
  change Continuous fun V : S → ℝ => M.reward s (π s) + γ * ∑ s', M.prob s (π s) s' * V s'
  exact continuous_const.add (continuous_const.mul
    (continuous_finsetSum Finset.univ fun s' _ => continuous_const.mul (continuous_apply s')))

end Cslib.Algorithms.Lean.MarkovDecision

open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.StochasticApproximation.QLearning

/-! ## Updates infinitely often -/

/-- **Divergent sums have infinitely many positive terms.** If the partial sums of a real
sequence `a` tend to infinity, then `0 < a t` for infinitely many `t`. For the steps of an
asynchronous iteration in the unified form, where the step of a component is `0` at the times
it is not updated, this says that divergent step sums update every component infinitely often:
the condition that Watkins and Dayan (1992, Section 2, p. 281) call implicit in their theorem
and that Tsitsiklis (1994, Section 7, p. 199) notes his Assumption 3 requires. -/
theorem frequently_pos_of_tendsto_sum {a : ℕ → ℝ}
    (ha : Tendsto (fun n => ∑ t ∈ Finset.range n, a t) atTop atTop) :
    ∃ᶠ t in atTop, 0 < a t := by
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hcon
  have hle : ∀ t, N ≤ t → a t ≤ 0 := fun t ht => not_lt.mp (hN t ht)
  have hbound : ∀ m, N ≤ m → ∑ t ∈ Finset.range m, a t ≤ ∑ t ∈ Finset.range N, a t := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
        rw [Finset.sum_range_succ]
        exact add_le_of_le_of_nonpos ih (hle m hm)
  obtain ⟨M, hM⟩ :=
    Filter.eventually_atTop.mp (ha.eventually_gt_atTop (∑ t ∈ Finset.range N, a t))
  have h1 := hM (max N M) (le_max_right N M)
  have h2 := hbound (max N M) (le_max_left N M)
  exact absurd h2 (not_le_of_gt h1)

/-! ## Q-learning -/

/-- **Q-learning converges** (Tsitsiklis 1994, Theorem 4(a), in reward form; Watkins and Dayan
1992, the Theorem of Section 2). On a probability space with a filtration `ℱ` indexed by `ℕ`,
let `M` be a Markov decision process with finitely many states, finitely many actions (at least
one), real rewards and stochastic transition rows, and let `0 ≤ γ < 1`. Let `x` follow the
asynchronous update with the Q-form Bellman operator `qBellman M γ` on state-action pairs and
nonfuture reads, with every delayed index `τ i j t` tending to infinity almost surely, with
`x 0`, the steps `α`, the delays `τ` and the noise `w` measurable as in Tsitsiklis's
Assumption 2(a)-(c), noise satisfying `IsCenteredNoise` with the envelope
`Ae + Be * M₁(t) ^ 2`, steps in `[0, 1]`, divergent step sums, and every squared-step partial
sum at most the deterministic `Ce`. Then almost surely `x(t)` converges to the optimal action
values `optimalQ M γ hM hγ0 hγ1`. The divergent step sums update every pair infinitely often
(`frequently_pos_of_tendsto_sum`). -/
theorem ae_tendsto_optimalQ {Ω S A : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} [Fintype S] [Fintype A] [Nonempty A]
    {M : MDP S A ℝ} {γ : ℝ} {α w : S × A → ℕ → Ω → ℝ} {τ : S × A → S × A → ℕ → Ω → ℕ}
    {x : ℕ → Ω → S × A → ℝ} {Ae Be Ce : ℝ}
    (hx : IsAsyncIteration (qBellman M γ : (S × A → ℝ) → S × A → ℝ) α w τ x)
    (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hτ_lim : ∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hτ_meas : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => Ae + Be * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ Ce) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 (optimalQ M γ hM hγ0 hγ1)) := by
  exact ae_tendsto_of_contraction hx hτ_le hτ_lim hx0 hw_meas hα_adapted hτ_meas
    (measurable_qBellman M γ) hw hα01 hα_div hα_sq (fun _ => one_pos) hγ0 hγ1
    (weightedMaxNorm_qBellman_sub_optimalQ_le hM hγ0 hγ1)

private theorem ql_a_sum_range_update {n : ℕ → ℕ} {a : ℕ → ℝ}
    (hn : StrictMono n) (ha0 : ∀ t, t ∉ Set.range n → a t = 0) (K : ℕ) :
    ∑ t ∈ Finset.range (n K + 1), a t = ∑ k ∈ Finset.range (K + 1), a (n k) := by
  have hinj : Set.InjOn n ↑(Finset.range (K + 1)) := fun k _ k' _ h => hn.injective h
  have hsub : Finset.image n (Finset.range (K + 1)) ⊆ Finset.range (n K + 1) := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨k, hk, rfl⟩ := ht
    rw [Finset.mem_range] at hk ⊢
    exact Nat.lt_succ_of_le (hn.monotone (Nat.le_of_lt_succ hk))
  have hvan : ∀ t ∈ Finset.range (n K + 1),
      t ∉ Finset.image n (Finset.range (K + 1)) → a t = 0 := by
    intro t ht hti
    apply ha0
    rintro ⟨k, rfl⟩
    apply hti
    rw [Finset.mem_image]
    refine ⟨k, ?_, rfl⟩
    rw [Finset.mem_range] at ht ⊢
    exact Nat.lt_succ_of_le (hn.le_iff_le.mp (by omega))
  calc ∑ t ∈ Finset.range (n K + 1), a t
      = ∑ x ∈ Finset.image n (Finset.range (K + 1)), a x :=
        (Finset.sum_subset hsub hvan).symm
    _ = ∑ k ∈ Finset.range (K + 1), a (n k) := Finset.sum_image hinj

private theorem ql_a_div_sq_of_update {ι Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {α : ι → ℕ → Ω → ℝ} {n : ι → ℕ → Ω → ℕ} {Ce : ℝ}
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hupd : ∀ᵐ ω ∂μ, ∀ i, StrictMono fun k => n i k ω)
    (hα_off : ∀ᵐ ω ∂μ, ∀ i t, t ∉ Set.range (fun k => n i k ω) → α i t ω = 0)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i,
      Tendsto (fun K => ∑ k ∈ Finset.range K, α i (n i k ω) ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i K, ∑ k ∈ Finset.range K, α i (n i k ω) ω ^ 2 ≤ Ce) :
    (∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n_ => ∑ t ∈ Finset.range n_, α i t ω) atTop atTop) ∧
      (∀ᵐ ω ∂μ, ∀ i n_, ∑ t ∈ Finset.range n_, α i t ω ^ 2 ≤ Ce) := by
  rw [← Filter.eventually_and]
  filter_upwards [hα01, hupd, hα_off, hα_div, hα_sq] with ω h01 hupd h_off hdiv hsq
  constructor
  · intro i
    have hmono : Monotone (fun N => ∑ t ∈ Finset.range N, α i t ω) := by
      apply monotone_nat_of_le_succ
      intro N
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (h01 i N).1
    refine Filter.tendsto_atTop_atTop_of_monotone hmono ?_
    intro b
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((hdiv i).eventually_ge_atTop b)
    have hident := ql_a_sum_range_update (hupd i) (h_off i) K
    refine ⟨n i K ω + 1, ?_⟩
    calc b ≤ ∑ k ∈ Finset.range (K + 1), α i (n i k ω) ω := hK (K + 1) (Nat.le_succ K)
      _ = ∑ t ∈ Finset.range (n i K ω + 1), α i t ω := hident.symm
  · intro i N
    have hleN : N ≤ n i N ω := (hupd i).id_le N
    have hsub : Finset.range N ⊆ Finset.range (n i N ω + 1) := by
      intro t ht
      rw [Finset.mem_range] at ht ⊢
      exact lt_of_lt_of_le ht (le_trans hleN (Nat.le_succ _))
    have h0 : ∀ t ∈ Finset.range (n i N ω + 1),
        t ∉ Finset.range N → 0 ≤ α i t ω ^ 2 := fun t _ _ => sq_nonneg _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub h0
    have hsq0 : ∀ t, t ∉ Set.range (fun k => n i k ω) → α i t ω ^ 2 = 0 := by
      intro t ht
      rw [h_off i t ht]
      norm_num
    have hident := ql_a_sum_range_update (hupd i) hsq0 N
    calc ∑ t ∈ Finset.range N, α i t ω ^ 2
        ≤ ∑ t ∈ Finset.range (n i N ω + 1), α i t ω ^ 2 := hle
      _ = ∑ k ∈ Finset.range (N + 1), α i (n i k ω) ω ^ 2 := hident
      _ ≤ Ce := hsq i (N + 1)

/-- **Q-learning converges when every pair is updated infinitely often** (Watkins and Dayan
1992, the Theorem of Section 2 with condition (3), in the asynchronous form of Tsitsiklis 1994,
Section 7). On a probability space with a filtration `ℱ` indexed by `ℕ`, let `M` be a Markov
decision process with finitely many states, finitely many actions (at least one), real rewards
and stochastic transition rows, and let `0 ≤ γ < 1`. Let `x` follow the asynchronous update
with the Q-form Bellman operator `qBellman M γ` on state-action pairs and nonfuture reads, with
every delayed index `τ i j t` tending to infinity almost surely, with `x 0`, the steps `α`, the
delays `τ` and the noise `w` measurable as in Tsitsiklis's Assumption 2(a)-(c), noise
satisfying `IsCenteredNoise` with the envelope `Ae + Be * M₁(t) ^ 2`, and steps in `[0, 1]`.
Let `n i k ω` be the time of the `k`-th update of the pair `i`, counting from `k = 0` (Watkins
and Dayan's `n^{k+1}(x, a)`). Suppose that almost surely `k ↦ n i k ω` is strictly increasing
for every pair, so that every pair is updated infinitely often; the step of each pair is `0` at
every time that is not one of its updates; and along the updates of each pair the steps sum to
infinity and every squared-step partial sum is at most the deterministic `Ce`. Then almost
surely `x(t)` converges to the optimal action values `optimalQ M γ hM hγ0 hγ1`. -/
theorem ae_tendsto_optimalQ_of_updateTimes {Ω S A : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} [Fintype S] [Fintype A]
    [Nonempty A] {M : MDP S A ℝ} {γ : ℝ} {α w : S × A → ℕ → Ω → ℝ}
    {τ : S × A → S × A → ℕ → Ω → ℕ} {x : ℕ → Ω → S × A → ℝ} {n : S × A → ℕ → Ω → ℕ}
    {Ae Be Ce : ℝ}
    (hx : IsAsyncIteration (qBellman M γ : (S × A → ℝ) → S × A → ℝ) α w τ x)
    (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hτ_lim : ∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hτ_meas : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => Ae + Be * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hupd : ∀ᵐ ω ∂μ, ∀ i, StrictMono fun k => n i k ω)
    (hα_off : ∀ᵐ ω ∂μ, ∀ i t, t ∉ Set.range (fun k => n i k ω) → α i t ω = 0)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i,
      Tendsto (fun K => ∑ k ∈ Finset.range K, α i (n i k ω) ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i K, ∑ k ∈ Finset.range K, α i (n i k ω) ω ^ 2 ≤ Ce) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 (optimalQ M γ hM hγ0 hγ1)) := by
  obtain ⟨hdivU, hsqU⟩ := ql_a_div_sq_of_update hα01 hupd hα_off hα_div hα_sq
  exact ae_tendsto_optimalQ hx hτ_le hτ_lim hx0 hw_meas hα_adapted hτ_meas hM hγ0 hγ1 hw
    hα01 hdivU hsqU

/-! ## TD(0) policy evaluation -/

/-- **TD(0) policy evaluation converges** (an instance of Tsitsiklis 1994, Theorem 3; neither
source states it as a theorem). On a probability space with a filtration `ℱ` indexed by `ℕ`,
let `M` be a Markov decision process with finitely many states, real rewards and stochastic
transition rows, let `0 ≤ γ < 1`, and let `π` be a deterministic stationary policy. Let `x`
follow the asynchronous update with the Bellman operator `policyBellman M γ π` of `π` on states
and nonfuture reads, with every delayed index `τ i j t` tending to infinity almost surely, with
`x 0`, the steps `α`, the delays `τ` and the noise `w` measurable as in Tsitsiklis's
Assumption 2(a)-(c), noise satisfying `IsCenteredNoise` with the envelope
`Ae + Be * M₁(t) ^ 2`, steps in `[0, 1]`, divergent step sums, and every squared-step partial
sum at most the deterministic `Ce`. Then almost surely `x(t)` converges to the value
`policyValue M γ hM hγ0 hγ1 π` of `π`. The divergent step sums update every state infinitely
often (`frequently_pos_of_tendsto_sum`). -/
theorem ae_tendsto_policyValue {Ω S A : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} [Fintype S] {M : MDP S A ℝ} {γ : ℝ}
    {π : S → A} {α w : S → ℕ → Ω → ℝ} {τ : S → S → ℕ → Ω → ℕ} {x : ℕ → Ω → S → ℝ}
    {Ae Be Ce : ℝ}
    (hx : IsAsyncIteration (policyBellman M γ π) α w τ x) (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hτ_lim : ∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hτ_meas : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => Ae + Be * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ Ce) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 (policyValue M γ hM hγ0 hγ1 π)) := by
  exact ae_tendsto_of_contraction hx hτ_le hτ_lim hx0 hw_meas hα_adapted hτ_meas
    (continuous_policyBellman M γ π).measurable hw hα01 hα_div hα_sq (fun _ => one_pos)
    hγ0 hγ1 (weightedMaxNorm_policyBellman_sub_policyValue_le hM hγ0 hγ1 π)

/-- **TD(0) policy evaluation converges when every state is updated infinitely often** (an
instance of Tsitsiklis 1994, Theorem 3, with the step conditions of Watkins and Dayan 1992,
condition (3), stated along the updates; neither source states it as a theorem). On a
probability space with a filtration `ℱ` indexed by `ℕ`, let `M` be a Markov decision process
with finitely many states, real rewards and stochastic transition rows, let `0 ≤ γ < 1`, and
let `π` be a deterministic stationary policy. Let `x` follow the asynchronous update with the
Bellman operator `policyBellman M γ π` of `π` on states and nonfuture reads, with every delayed
index `τ i j t` tending to infinity almost surely, with `x 0`, the steps `α`, the delays `τ`
and the noise `w` measurable as in Tsitsiklis's Assumption 2(a)-(c), noise satisfying
`IsCenteredNoise` with the envelope `Ae + Be * M₁(t) ^ 2`, and steps in `[0, 1]`. Let
`n i k ω` be the time of the `k`-th update of the state `i`, counting from `k = 0`. Suppose
that almost surely `k ↦ n i k ω` is strictly increasing for every state, so that every state
is updated infinitely often; the step of each state is `0` at every time that is not one of its
updates; and along the updates of each state the steps sum to infinity and every squared-step
partial sum is at most the deterministic `Ce`. Then almost surely `x(t)` converges to the value
`policyValue M γ hM hγ0 hγ1 π` of `π`. -/
theorem ae_tendsto_policyValue_of_updateTimes {Ω S A : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} [Fintype S]
    {M : MDP S A ℝ} {γ : ℝ} {π : S → A} {α w : S → ℕ → Ω → ℝ} {τ : S → S → ℕ → Ω → ℕ}
    {x : ℕ → Ω → S → ℝ} {n : S → ℕ → Ω → ℕ} {Ae Be Ce : ℝ}
    (hx : IsAsyncIteration (policyBellman M γ π) α w τ x) (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hτ_lim : ∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hτ_meas : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => Ae + Be * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hupd : ∀ᵐ ω ∂μ, ∀ i, StrictMono fun k => n i k ω)
    (hα_off : ∀ᵐ ω ∂μ, ∀ i t, t ∉ Set.range (fun k => n i k ω) → α i t ω = 0)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i,
      Tendsto (fun K => ∑ k ∈ Finset.range K, α i (n i k ω) ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i K, ∑ k ∈ Finset.range K, α i (n i k ω) ω ^ 2 ≤ Ce) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 (policyValue M γ hM hγ0 hγ1 π)) := by
  obtain ⟨hdivU, hsqU⟩ := ql_a_div_sq_of_update hα01 hupd hα_off hα_div hα_sq
  exact ae_tendsto_policyValue hx hτ_le hτ_lim hx0 hw_meas hα_adapted hτ_meas hM hγ0 hγ1 hw
    hα01 hdivU hsqU

end Cslib.MachineLearning.StochasticApproximation.QLearning
