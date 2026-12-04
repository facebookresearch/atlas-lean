/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ErgodicMarkovChain
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Order.Lattice

/-!
# Mean absorption times of a finite Markov chain with absorbing endpoints

Let `P` be a stochastic matrix on the states `{0, 1, …, M}`, `M ≥ 1`, whose endpoints `0` and `M`
absorb, and let `τ` be the first time at which the chain is at `0` or at `M`. Read the `t`-step
transition probability `P^t(i, j)` (`StochasticMatrix.matPow`) as the probability that the chain
started at `i` is at `j` at time `t` (`MathlibExt.Probability.FiniteMarkovChain.IsFiniteMarkovChain`
describes the law of the chain on paths). Since the endpoints absorb, the chain has been absorbed
by time `t` exactly when it is at an endpoint at time `t`, and it has been absorbed at the endpoint
`k` by time `t` exactly when it is at `k` at time `t`. So:

* `P_i(τ ≤ t) = P^t(i, 0) + P^t(i, M)`, and the tail-sum formula `E[X] = ∑_{t ≥ 0} P(X > t)` for
  an integer-valued random variable `X ≥ 0` (Durrett, Lemma 2.2.13 with `p = 1`, and
  Exercise 2.2.6) gives `E_i[τ] = ∑_{t ≥ 0} (1 - P^t(i, 0) - P^t(i, M))` when absorption is certain
  (`StochasticMatrix.meanAbsorptionTime`);
* for `k ∈ {0, M}`, the probability `π` that the chain is absorbed at `k`, written
  `P_i(X_τ = k)`, is `lim_t P^t(i, k)` (`StochasticMatrix.absorptionProb`), and when `π > 0`,
  `P_i(τ ≤ t ∣ X_τ = k) = P^t(i, k) / π`, so the same formula for the conditional law gives
  `E_i[τ ∣ X_τ = k] = ∑_{t ≥ 0} (1 - P^t(i, k) / π)` (`StochasticMatrix.condMeanAbsorptionTime`).

The main results identify these series with solutions of the first-step (Poisson) equations, as
in a first-step analysis: if `u` vanishes at the endpoints and solves `u i = 1 + ∑_k P(i, k) u k`
at the other states, and absorption is certain, then `E_i[τ] = u i`
(`StochasticMatrix.meanAbsorptionTime_eq`); if `θ` vanishes at the endpoints and solves
`θ i = π i + ∑_k P(i, k) θ k` there, where `π i = P_i(X_τ = k)`, then
`E_i[τ ∣ X_τ = k] = θ i / π i` when `π i ≠ 0` (`StochasticMatrix.condMeanAbsorptionTime_eq`).
Relabelling the states by `i ↦ M - i` exchanges the two endpoints and preserves all these
quantities (`StochasticMatrix.meanAbsorptionTime_rev`,
`StochasticMatrix.condMeanAbsorptionTime_rev`).

## Main results

* `StochasticMatrix.hasSum_matPow_mul_of_poisson`: for a nonnegative reward `f`, a solution `u` of
  `u = f + P u` with `P^t u → 0` is the sum `∑_t P^t f`.
* `StochasticMatrix.hasSum_absorptionTail`, `StochasticMatrix.meanAbsorptionTime_eq`: the tail
  sum of the absorption time is the solution of `u = 1 + P u` off the endpoints.
* `StochasticMatrix.hasSum_condAbsorptionTail`, `StochasticMatrix.condMeanAbsorptionTime_eq`:
  the same for the absorption time conditioned on the absorbing endpoint.
* `StochasticMatrix.matPow_rev`, `StochasticMatrix.meanAbsorptionTime_rev`,
  `StochasticMatrix.condMeanAbsorptionTime_rev`: reversing the order of the states.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press (2019),
  Lemma 2.2.13 and Exercise 2.2.6.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace StochasticMatrix

variable {M : ℕ} (P : StochasticMatrix M)

/-- **Absorbing state.** A state `k` of a stochastic matrix `P` on `{0, …, M}` is absorbing when
`P(k, j) = 1` for `j = k` and `P(k, j) = 0` for every other state `j`: the chain never leaves
`k`. -/
def IsAbsorbing (k : Fin (M + 1)) : Prop :=
  ∀ j, P.prob k j = if j = k then 1 else 0

/-- **Absorption probability.** For a stochastic matrix `P` on `{0, …, M}` and states `i`, `k`,
the limit `lim_{t → ∞} P^t(i, k)` of the `t`-step transition probabilities (Lean's `limUnder`, a
junk value when the limit does not exist). For an absorbing state `k`, `P^t(i, k)` is read as the
probability that the chain started at `i` has been absorbed at `k` by time `t`, and its limit as
the probability that the chain is eventually absorbed at `k`. -/
noncomputable def absorptionProb (i k : Fin (M + 1)) : ℝ :=
  limUnder atTop fun t => P.matPow t i k

/-- **Mean absorption time.** For a stochastic matrix `P` on `{0, …, M}` and a state `i`, the
series `∑_{t ≥ 0} (1 - P^t(i, 0) - P^t(i, M))` (Lean's `tsum`, `0` when the series does not
converge). When `M ≥ 1`, the endpoints `0` and `M` are absorbing and `τ` is the first time at
which the chain is at an endpoint, the term of index `t` is read as `P_i(τ > t)`, so that the series
is the tail-sum formula for the mean `E_i[τ]` of the absorption time of the chain started at `i`. -/
noncomputable def meanAbsorptionTime (i : Fin (M + 1)) : ℝ :=
  ∑' t, (1 - P.matPow t i 0 - P.matPow t i (Fin.last M))

/-- **Mean conditional absorption time.** For a stochastic matrix `P` on `{0, …, M}` and states
`i`, `k`, the series `∑_{t ≥ 0} (1 - P^t(i, k) / π)`, where `π = absorptionProb P i k` is the
limit of `P^t(i, k)` (Lean's `tsum`, `0` when the series does not converge). When the endpoints
`0` and `M` are absorbing, `k` is one of them, `π > 0` and `τ` is the first time at which the
chain is at an endpoint, `P^t(i, k) / π` is read as `P_i(τ ≤ t ∣ X_τ = k)`, so that the series is
the tail-sum formula for the mean `E_i[τ ∣ X_τ = k]` of the absorption time conditioned on
absorption at `k`. -/
noncomputable def condMeanAbsorptionTime (i k : Fin (M + 1)) : ℝ :=
  ∑' t, (1 - P.matPow t i k / P.absorptionProb i k)

-- **One step from an absorbing state.** If `k` is an absorbing state of `P`, then
-- `∑_j P(k, j) u j = u k` for every function `u` on the states.
theorem IsAbsorbing.sum_prob_mul {P : StochasticMatrix M} {k : Fin (M + 1)} (hk : P.IsAbsorbing k)
    (u : Fin (M + 1) → ℝ) : ∑ j, P.prob k j * u j = u k := by
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [hk b, hb]) (by simp), hk k]
  simp

-- **The `t`-step probabilities from an absorbing state.** If `k` is an absorbing state of `P`,
-- then `P^t(k, j) = 1` for `j = k` and `0` otherwise, for every `t`.
theorem matPow_of_isAbsorbing {k : Fin (M + 1)} (hk : P.IsAbsorbing k) (t : ℕ)
    (j : Fin (M + 1)) : P.matPow t k j = if k = j then 1 else 0 := by
  classical
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [matPow]
    rw [hk.sum_prob_mul (fun l => P.matPow t l j), ih]

-- **Iterating the first-step equation.** Let `P` be a stochastic matrix on `{0, …, M}` and
-- `f, u` functions on the states with `u i = f i + ∑_k P(i, k) u k` for every state `i`. Then for
-- every `t` and every state `i`, `u i = ∑_{s < t} ∑_j P^s(i, j) f j + ∑_j P^t(i, j) u j`.
theorem eq_sum_range_matPow_add {f u : Fin (M + 1) → ℝ}
    (hu : ∀ i, u i = f i + ∑ k, P.prob i k * u k) (t : ℕ) (i : Fin (M + 1)) :
    u i = ∑ s ∈ range t, ∑ j, P.matPow s i j * f j + ∑ j, P.matPow t i j * u j := by
  induction t generalizing i with
  | zero => simp [matPow]
  | succ t ih =>
    have h1 : ∀ s, ∑ j, P.matPow (s + 1) i j * f j =
        ∑ k, P.prob i k * ∑ j, P.matPow s k j * f j := fun s => by
      simp only [matPow, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    have h2 : ∑ j, P.matPow (t + 1) i j * u j =
        ∑ k, P.prob i k * ∑ j, P.matPow t k j * u j := by
      simp only [matPow, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [Finset.sum_range_succ', h2]
    simp only [h1]
    have h0 : ∑ j, P.matPow 0 i j * f j = f i := by simp [matPow]
    rw [h0, hu i]
    have h3 : ∑ k, P.prob i k * u k = ∑ k, P.prob i k *
        (∑ s ∈ range t, ∑ j, P.matPow s k j * f j + ∑ j, P.matPow t k j * u j) :=
      Finset.sum_congr rfl fun k _ => by rw [← ih k]
    rw [h3]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := univ) (t := range t)]
    ring

-- **Accumulated reward before absorption.** Let `P` be a stochastic matrix on `{0, …, M}`, `f`
-- a nonnegative function on the states, and `u` a function with `u i = f i + ∑_k P(i, k) u k` for
-- every state `i` and `∑_j P^t(i, j) u j → 0` as `t → ∞`. Then the series `∑_t ∑_j P^t(i, j) f j`
-- of nonnegative terms has sum `u i`.
theorem hasSum_matPow_mul_of_poisson {f u : Fin (M + 1) → ℝ} (hf : ∀ j, 0 ≤ f j)
    (hu : ∀ i, u i = f i + ∑ k, P.prob i k * u k)
    (hlim : ∀ i, Tendsto (fun t => ∑ j, P.matPow t i j * u j) atTop (𝓝 0))
    (i : Fin (M + 1)) : HasSum (fun s => ∑ j, P.matPow s i j * f j) (u i) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun s => Finset.sum_nonneg fun j _ => mul_nonneg (P.matPow_nonneg s i j) (hf j))]
  have h := (tendsto_const_nhds (x := u i)).sub (hlim i)
  rw [sub_zero] at h
  refine h.congr fun t => ?_
  rw [eq_sum_range_matPow_add P hu t i]
  ring

-- **Vanishing of `P^t u` under certain absorption.** Let `P` be a stochastic matrix on
-- `{0, …, M}` with `M ≠ 0`, `i` a state with `P^t(i, 0) + P^t(i, M) → 1` as `t → ∞`, and `u` a
-- function on the states with `u 0 = u M = 0`. Then `∑_j P^t(i, j) u j → 0`.
theorem tendsto_sum_matPow_mul_zero (hM : M ≠ 0) {u : Fin (M + 1) → ℝ} (hu0 : u 0 = 0)
    (huM : u (Fin.last M) = 0) {i : Fin (M + 1)}
    (habs : Tendsto (fun t => P.matPow t i 0 + P.matPow t i (Fin.last M)) atTop (𝓝 1)) :
    Tendsto (fun t => ∑ j, P.matPow t i j * u j) atTop (𝓝 0) := by
  have h0M : (0 : Fin (M + 1)) ≠ Fin.last M := by
    intro h
    exact hM (by simpa using (congrArg Fin.val h).symm)
  rw [show (0 : ℝ) = ∑ _j : Fin (M + 1), (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun j _ => ?_
  by_cases hj0 : j = 0
  · subst hj0; simp [hu0]
  by_cases hjM : j = Fin.last M
  · subst hjM; simp [huM]
  have hrest : Tendsto (fun t => 1 - (P.matPow t i 0 + P.matPow t i (Fin.last M))) atTop
      (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub habs
  have hle : ∀ t, P.matPow t i j ≤ 1 - (P.matPow t i 0 + P.matPow t i (Fin.last M)) := by
    intro t
    have hs := P.matPow_row_sum t i
    have hsub : ({j, 0, Fin.last M} : Finset (Fin (M + 1))) ⊆ univ := subset_univ _
    have hle' := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => P.matPow_nonneg t i k)
    rw [hs, Finset.sum_insert (by simp [hj0, hjM]),
      Finset.sum_pair h0M] at hle'
    linarith
  have hp : Tendsto (fun t => P.matPow t i j) atTop (𝓝 0) :=
    squeeze_zero (fun t => P.matPow_nonneg t i j) hle hrest
  simpa using hp.mul_const (u j)

-- **Absorption-time tail sums.** Let `P` be a stochastic matrix on `{0, …, M}`, `M ≠ 0`, whose
-- endpoints `0` and `M` are absorbing, with absorption certain: `P^t(i, 0) + P^t(i, M) → 1` for
-- every state `i`. Let `u` be a function on the states with `u 0 = u M = 0` and `u i = 1 + ∑_k P(i,
-- k) u k` for every other state `i`. Then the series `∑_t (1 - P^t(i, 0) - P^t(i, M))` has sum `u
-- i` for every state `i`.
theorem hasSum_absorptionTail (hM : M ≠ 0) (h0 : P.IsAbsorbing 0)
    (hlast : P.IsAbsorbing (Fin.last M))
    (habs : ∀ i, Tendsto (fun t => P.matPow t i 0 + P.matPow t i (Fin.last M)) atTop (𝓝 1))
    {u : Fin (M + 1) → ℝ} (hu0 : u 0 = 0) (huM : u (Fin.last M) = 0)
    (hu : ∀ i, i ≠ 0 → i ≠ Fin.last M → u i = 1 + ∑ k, P.prob i k * u k) (i : Fin (M + 1)) :
    HasSum (fun t => 1 - P.matPow t i 0 - P.matPow t i (Fin.last M)) (u i) := by
  classical
  have h0M : (0 : Fin (M + 1)) ≠ Fin.last M := by
    intro h
    exact hM (by simpa using (congrArg Fin.val h).symm)
  let f : Fin (M + 1) → ℝ := fun j => if j = 0 ∨ j = Fin.last M then 0 else 1
  have hf : ∀ j, 0 ≤ f j := fun j => by dsimp only [f]; split_ifs <;> norm_num
  have hpois : ∀ i, u i = f i + ∑ k, P.prob i k * u k := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      simp [f, h0.sum_prob_mul, hu0]
    by_cases hiM : i = Fin.last M
    · subst hiM
      simp [f, hlast.sum_prob_mul, huM]
    simpa [f, hi0, hiM] using hu i hi0 hiM
  have hsum := P.hasSum_matPow_mul_of_poisson hf hpois
    (fun i => P.tendsto_sum_matPow_mul_zero hM hu0 huM (habs i)) i
  refine hsum.congr_fun fun t => ?_
  have hs := P.matPow_row_sum t i
  have hsplit : ∑ j, P.matPow t i j * f j =
      ∑ j, P.matPow t i j - P.matPow t i 0 - P.matPow t i (Fin.last M) := by
    have hf' : ∀ j, P.matPow t i j * f j = P.matPow t i j -
        (if j = 0 then P.matPow t i j else 0) - (if j = Fin.last M then P.matPow t i j else 0) := by
      intro j
      by_cases hj0 : j = 0
      · subst hj0; simp [f, h0M]
      by_cases hjM : j = Fin.last M
      · subst hjM; simp [f, Ne.symm h0M]
      simp [f, hj0, hjM]
    simp only [hf', Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
  rw [hsplit, hs]

/-- **Mean absorption time as a solution of the first-step equation.** Let `P` be a stochastic
matrix on `{0, …, M}`, `M ≠ 0`, whose endpoints `0` and `M` are absorbing, with
`P^t(i, 0) + P^t(i, M) → 1` for every state `i`. If `u` vanishes at `0` and `M` and solves
`u i = 1 + ∑_k P(i, k) u k` at every other state, then `meanAbsorptionTime P i = u i`. -/
theorem meanAbsorptionTime_eq (hM : M ≠ 0) (h0 : P.IsAbsorbing 0)
    (hlast : P.IsAbsorbing (Fin.last M))
    (habs : ∀ i, Tendsto (fun t => P.matPow t i 0 + P.matPow t i (Fin.last M)) atTop (𝓝 1))
    {u : Fin (M + 1) → ℝ} (hu0 : u 0 = 0) (huM : u (Fin.last M) = 0)
    (hu : ∀ i, i ≠ 0 → i ≠ Fin.last M → u i = 1 + ∑ k, P.prob i k * u k) (i : Fin (M + 1)) :
    P.meanAbsorptionTime i = u i :=
  (P.hasSum_absorptionTail hM h0 hlast habs hu0 huM hu i).tsum_eq

-- **Conditional absorption-time tail sums.** Let `P` be a stochastic matrix on `{0, …, M}` and
-- `k ≠ k'` two absorbing states with `P^t(i, k) + P^t(i, k') → 1` for every state `i`, and let
-- `π` be a function with `P^t(i, k) → π i` for every state `i`. Let `θ` be a function with
-- `θ k = θ k' = 0` and `θ i = π i + ∑_j P(i, j) θ j` for every state `i ∉ {k, k'}`. Then the series
-- `∑_t (π i - P^t(i, k))` has sum `θ i` for every state `i`.
theorem hasSum_condAbsorptionTail {k k' : Fin (M + 1)} (hkk' : k ≠ k') (hk : P.IsAbsorbing k)
    (hk' : P.IsAbsorbing k')
    (habs : ∀ i, Tendsto (fun t => P.matPow t i k + P.matPow t i k') atTop (𝓝 1))
    {π : Fin (M + 1) → ℝ} (hπ : ∀ i, Tendsto (fun t => P.matPow t i k) atTop (𝓝 (π i)))
    {θ : Fin (M + 1) → ℝ} (hθk : θ k = 0) (hθk' : θ k' = 0)
    (hθ : ∀ i, i ≠ k → i ≠ k' → θ i = π i + ∑ j, P.prob i j * θ j) (i : Fin (M + 1)) :
    HasSum (fun t => π i - P.matPow t i k) (θ i) := by
  classical
  -- `π` is harmonic, `π k = 1`, `π k' = 0`, and `0 ≤ π`.
  have hπk : π k = 1 := by
    refine tendsto_nhds_unique (hπ k) ?_
    simp [P.matPow_of_isAbsorbing hk]
  have hπk' : π k' = 0 := by
    refine tendsto_nhds_unique (hπ k') ?_
    simp [P.matPow_of_isAbsorbing hk', hkk'.symm]
  have hπ0 : ∀ j, 0 ≤ π j := fun j =>
    ge_of_tendsto' (hπ j) fun t => P.matPow_nonneg t j k
  have hharm : ∀ i, π i = ∑ j, P.prob i j * π j := by
    intro i
    have h1 : Tendsto (fun t => P.matPow (t + 1) i k) atTop (𝓝 (π i)) :=
      (hπ i).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun t => P.matPow (t + 1) i k) atTop (𝓝 (∑ j, P.prob i j * π j)) := by
      simp only [matPow]
      exact tendsto_finsetSum _ fun j _ => (hπ j).const_mul _
    exact tendsto_nhds_unique h1 h2
  have hharm_pow : ∀ s i, π i = ∑ j, P.matPow s i j * π j := by
    intro s
    induction s with
    | zero => intro i; simp [matPow]
    | succ s ih =>
      intro i
      rw [hharm i]
      simp only [matPow, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, ← ih j]
  -- The reward `f = π` off `{k, k'}`.
  let f : Fin (M + 1) → ℝ := fun j => if j = k ∨ j = k' then 0 else π j
  have hf : ∀ j, 0 ≤ f j := fun j => by dsimp only [f]; split_ifs <;> simp [hπ0 j]
  have hpois : ∀ i, θ i = f i + ∑ j, P.prob i j * θ j := by
    intro i
    by_cases hik : i = k
    · subst hik
      simp [f, hk.sum_prob_mul, hθk]
    by_cases hik' : i = k'
    · subst hik'
      simp [f, hk'.sum_prob_mul, hθk']
    simpa [f, hik, hik'] using hθ i hik hik'
  have hlim : ∀ i, Tendsto (fun t => ∑ j, P.matPow t i j * θ j) atTop (𝓝 0) := by
    intro i
    rw [show (0 : ℝ) = ∑ _j : Fin (M + 1), (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun j _ => ?_
    by_cases hjk : j = k
    · subst hjk; simp [hθk]
    by_cases hjk' : j = k'
    · subst hjk'; simp [hθk']
    have hrest : Tendsto (fun t => 1 - (P.matPow t i k + P.matPow t i k')) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (habs i)
    have hle : ∀ t, P.matPow t i j ≤ 1 - (P.matPow t i k + P.matPow t i k') := by
      intro t
      have hs := P.matPow_row_sum t i
      have hle' := Finset.sum_le_sum_of_subset_of_nonneg
        (subset_univ ({j, k, k'} : Finset (Fin (M + 1))))
        (fun l _ _ => P.matPow_nonneg t i l)
      rw [hs, Finset.sum_insert (by simp [hjk, hjk']), Finset.sum_pair hkk'] at hle'
      linarith
    have hp : Tendsto (fun t => P.matPow t i j) atTop (𝓝 0) :=
      squeeze_zero (fun t => P.matPow_nonneg t i j) hle hrest
    simpa using hp.mul_const (θ j)
  have hsum := P.hasSum_matPow_mul_of_poisson hf hpois hlim i
  refine hsum.congr_fun fun t => ?_
  have hf' : ∀ j, P.matPow t i j * f j = P.matPow t i j * π j -
      (if j = k then P.matPow t i j else 0) := by
    intro j
    by_cases hjk : j = k
    · subst hjk; simp [f, hπk]
    by_cases hjk' : j = k'
    · subst hjk'; simp [f, hπk', hjk]
    simp [f, hjk, hjk']
  simp only [hf', Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
  rw [← hharm_pow t i]

/-- **Mean conditional absorption time as a ratio of solutions.** Let `P` be a stochastic matrix
on `{0, …, M}` and `k ≠ k'` two absorbing states with `P^t(i, k) + P^t(i, k') → 1` for every
state `i`, let `π` be a function with `P^t(i, k) → π i` for every state `i`, and let `θ` vanish at
`k` and `k'` and solve `θ j = π j + ∑_l P(j, l) θ l` at every other state `j`. Then for every
state `i` with `π i ≠ 0`, `condMeanAbsorptionTime P i k = θ i / π i`. -/
theorem condMeanAbsorptionTime_eq {k k' : Fin (M + 1)} (hkk' : k ≠ k') (hk : P.IsAbsorbing k)
    (hk' : P.IsAbsorbing k')
    (habs : ∀ i, Tendsto (fun t => P.matPow t i k + P.matPow t i k') atTop (𝓝 1))
    {π : Fin (M + 1) → ℝ} (hπ : ∀ i, Tendsto (fun t => P.matPow t i k) atTop (𝓝 (π i)))
    {θ : Fin (M + 1) → ℝ} (hθk : θ k = 0) (hθk' : θ k' = 0)
    (hθ : ∀ j, j ≠ k → j ≠ k' → θ j = π j + ∑ l, P.prob j l * θ l) {i : Fin (M + 1)}
    (hπi : π i ≠ 0) : P.condMeanAbsorptionTime i k = θ i / π i := by
  have hlim : P.absorptionProb i k = π i := (hπ i).limUnder_eq
  have h := (P.hasSum_condAbsorptionTail hkk' hk hk' habs hπ hθk hθk' hθ i).div_const (π i)
  unfold condMeanAbsorptionTime
  rw [hlim]
  refine (h.congr_fun fun t => ?_).tsum_eq
  field_simp

-- **Absorption probability from the limit.** If `P^t(i, k) → p` as `t → ∞`, then
-- `absorptionProb P i k = p`.
theorem absorptionProb_eq_of_tendsto {i k : Fin (M + 1)} {p : ℝ}
    (h : Tendsto (fun t => P.matPow t i k) atTop (𝓝 p)) : P.absorptionProb i k = p :=
  h.limUnder_eq

-- **Reversing the states.** Let `P` and `Q` be stochastic matrices on `{0, …, M}` with
-- `Q(M - i, M - j) = P(i, j)` for all states `i, j` (`Fin.rev`). Then
-- `Q^t(M - i, M - j) = P^t(i, j)` for every `t`.
theorem matPow_rev {P Q : StochasticMatrix M}
    (h : ∀ i j, Q.prob (Fin.rev i) (Fin.rev j) = P.prob i j) (t : ℕ) (i j : Fin (M + 1)) :
    Q.matPow t (Fin.rev i) (Fin.rev j) = P.matPow t i j := by
  induction t generalizing i with
  | zero => simp [matPow, Fin.rev_inj]
  | succ t ih =>
    simp only [matPow]
    rw [← Equiv.sum_comp (Fin.revPerm (n := M + 1))]
    exact Finset.sum_congr rfl fun k _ => by simp [Fin.revPerm_apply, h, ih]

-- **Reversing the states preserves the mean absorption time.** If `Q(M - i, M - j) = P(i, j)`
-- for all states, then the mean absorption time of `Q` from `M - i` equals that of `P` from `i`.
theorem meanAbsorptionTime_rev {P Q : StochasticMatrix M}
    (h : ∀ i j, Q.prob (Fin.rev i) (Fin.rev j) = P.prob i j) (i : Fin (M + 1)) :
    Q.meanAbsorptionTime (Fin.rev i) = P.meanAbsorptionTime i := by
  unfold meanAbsorptionTime
  congr 1
  funext t
  have h0 := matPow_rev h t i (Fin.last M)
  have hM := matPow_rev h t i 0
  rw [Fin.rev_last] at h0
  rw [Fin.rev_zero] at hM
  rw [h0, hM]
  ring

-- **Reversing the states preserves absorption probabilities.** If `Q(M - i, M - j) = P(i, j)`
-- for all states, then `absorptionProb Q (M - i) (M - k) = absorptionProb P i k`.
theorem absorptionProb_rev {P Q : StochasticMatrix M}
    (h : ∀ i j, Q.prob (Fin.rev i) (Fin.rev j) = P.prob i j) (i k : Fin (M + 1)) :
    Q.absorptionProb (Fin.rev i) (Fin.rev k) = P.absorptionProb i k := by
  unfold absorptionProb
  simp only [matPow_rev h]

-- **Reversing the states preserves the mean conditional absorption time.** If
-- `Q(M - i, M - j) = P(i, j)` for all states, then the mean absorption time of `Q` from `M - i`
-- conditioned on absorption at `M - k` equals that of `P` from `i` conditioned on absorption at
-- `k`.
theorem condMeanAbsorptionTime_rev {P Q : StochasticMatrix M}
    (h : ∀ i j, Q.prob (Fin.rev i) (Fin.rev j) = P.prob i j) (i k : Fin (M + 1)) :
    Q.condMeanAbsorptionTime (Fin.rev i) (Fin.rev k) = P.condMeanAbsorptionTime i k := by
  unfold condMeanAbsorptionTime
  simp only [matPow_rev h, absorptionProb_rev h]

end StochasticMatrix
