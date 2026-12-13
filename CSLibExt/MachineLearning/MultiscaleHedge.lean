/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Hedge
public import MathlibExt.GameTheory.Regret
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Defs

/-!
# Multi-scale multiplicative weights for swap regret

The multi-scale multiplicative weights algorithm of B. Peng and A. Rubinstein,
*Fast Swap Regret Minimization and Applications to Approximate Correlated
Equilibria*, STOC (2024), arXiv:2310.19647, Algorithm 2. For `n ≥ 2` actions,
a target `ε ∈ (0, 1]` and a reward width `B > 0`, with `S = ⌈log₂(1/ε)⌉ + 1`
levels, block size `H = ⌈4 log(n) 2^{2S}⌉` and horizon `T = H^{2^S}` days, `2^S`
threads of multiplicative weights run in parallel over daily rewards in
`[0, B]`: thread `k` restarts every `H^k` days, groups `H^{k-1}` consecutive
days of each run into one meta-day, and runs multiplicative weights for `H`
meta-day steps on the meta-day aggregated losses with the source's tuned rate
`√(log n / H) / (H^{k-1} B)` (Lemma 2.4), while the learner plays the uniform
mixture of the threads' current distributions (`multiscalePlay`).

For `n = 1` swap regret is identically zero, so the construction fixes `n ≥ 2`.
The swap-regret guarantee is a separate statement building on this construction.

Each thread's distribution is the normalized Hedge weight vector of its current run, whose
entries are positive by the closed form `Cslib.MachineLearning.Hedge.weights_apply`, and the
learner's play is their average. The two-sided bound on the block size comes from
`2 / ε ≤ 2^S < 4 / ε` and `log 2 ≥ 1 / 2`.

## Main definitions

* `Cslib.MachineLearning.MultiscaleHedge.multiscalePlay`: the threads' distributions and the
  learner's plays, with the bound on the block size.

## References

* B. Peng and A. Rubinstein, *Fast Swap Regret Minimization and Applications to Approximate
  Correlated Equilibria*, STOC (2024), arXiv:2310.19647, Section 3 and Algorithm 2, with the
  tuned rate from Lemma 2.4.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.MultiscaleHedge

open MathlibExt.GameTheory.Regret
open scoped BigOperators

/-- **Number of levels.** For a target `ε`, `S = ⌈log₂(1/ε)⌉ + 1`. -/
noncomputable def numLevels (ε : ℝ) : ℕ := ⌈Real.logb 2 (1 / ε)⌉₊ + 1

/-- **Block size.** For `n` actions and a target `ε`, `H = ⌈4 log(n) 2^{2S}⌉`,
`Θ(log n / ε²)` (see the two-sided bounds in `multiscalePlay`). -/
noncomputable def blockSize (n : ℕ) (ε : ℝ) : ℕ :=
  ⌈4 * Real.log n * 2 ^ (2 * numLevels ε)⌉₊

/-- **Horizon.** The algorithm runs for `T = H^{2^S}` days. -/
noncomputable def horizon (n : ℕ) (ε : ℝ) : ℕ :=
  blockSize n ε ^ (2 ^ numLevels ε)

/-- **Number of threads.** The algorithm maintains `2^S` threads. -/
noncomputable def numThreads (ε : ℝ) : ℕ := 2 ^ numLevels ε

/-- **Thread level.** Thread `k : Fin 2^S` is the source's thread `k + 1`, with
run length `H^{k+1}`. -/
noncomputable def threadLevel {ε : ℝ} (k : Fin (numThreads ε)) : ℕ := k.val + 1

/-- **Run length.** Thread `k` restarts every `H^k` days (`k` its 1-based level). -/
noncomputable def runLength (n : ℕ) (ε : ℝ) (k : Fin (numThreads ε)) : ℕ :=
  blockSize n ε ^ threadLevel k

/-- **Meta-day length.** Thread `k` groups `H^{k-1}` consecutive days of a run
into one meta-day. -/
noncomputable def metaLength (n : ℕ) (ε : ℝ) (k : Fin (numThreads ε)) : ℕ :=
  blockSize n ε ^ k.val

/-- **Restart count.** Thread `k` runs `T / H^k` times in total. -/
noncomputable def numRuns (n : ℕ) (ε : ℝ) (k : Fin (numThreads ε)) : ℕ :=
  horizon n ε / runLength n ε k

/-- **Current run.** The 0-based index of thread `k`'s run containing day `t`. -/
noncomputable def runOf (n : ℕ) (ε : ℝ) (k : Fin (numThreads ε)) (t : ℕ) : ℕ :=
  t / runLength n ε k

/-- **Completed meta-days.** The number of meta-days of thread `k`'s current run
finished before day `t`. -/
noncomputable def metaDone (n : ℕ) (ε : ℝ) (k : Fin (numThreads ε)) (t : ℕ) : ℕ :=
  (t % runLength n ε k) / metaLength n ε k

/-- **Thread learning rate.** The source initiates each run of thread `k` as MWU
with parameters `H`, `n` and meta-day width `H^{k-1} B` (Algorithm 2), tuned to
`η = √(log n / H) / (H^{k-1} B)` (Lemma 2.4 with `H` rounds and payoff bound
`H^{k-1} B`); here `H^{k-1}` is `metaLength k`. -/
noncomputable def rate (n : ℕ) (ε B : ℝ) (k : Fin (numThreads ε)) : ℝ :=
  √(Real.log n / blockSize n ε) / ((metaLength n ε k : ℝ) * B)

/-- **Daily losses from rewards.** The loss vector of day `t` under the
reward-to-loss convention `ℓ = B - r`. Past the horizon the losses are zero (the
construction only queries days below it). -/
noncomputable def dayLoss {n : ℕ} {ε : ℝ}
    (reward : Fin (horizon n ε) → (Fin n → ℝ)) (B : ℝ) (t : ℕ) : Fin n → ℝ :=
  fun a => if h : t < horizon n ε then B - reward ⟨t, h⟩ a else 0

/-- **Meta-day aggregated losses.** The sum of the losses of the `H^{k-1}` days
of meta-day `j` of run `ℓ` of thread `k`. -/
noncomputable def metaLoss (n : ℕ) (ε : ℝ) (k : Fin (numThreads ε))
    (reward : Fin (horizon n ε) → (Fin n → ℝ)) (B : ℝ) (ℓ j : ℕ) : Fin n → ℝ :=
  fun a => ∑ d ∈ Finset.range (metaLength n ε k),
    dayLoss reward B (ℓ * runLength n ε k + j * metaLength n ε k + d) a

/-- Actions are nonempty for `n ≥ 2`. -/
theorem finNonempty {n : ℕ} (hn : 2 ≤ n) : Nonempty (Fin n) :=
  ⟨⟨0, by omega⟩⟩

/-- **The block size is positive** for `n ≥ 2`. -/
theorem blockSize_pos {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) : 0 < blockSize n ε := by
  unfold blockSize
  rw [Nat.ceil_pos]
  have hn1 : (1 : ℝ) < n := by
    have h : 1 < n := by omega
    exact_mod_cast h
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  positivity

/-- **The thread learning rates are positive** for `n ≥ 2` and `B > 0`. -/
theorem rate_pos {n : ℕ} (hn : 2 ≤ n) {ε B : ℝ} (hB : 0 < B)
    (k : Fin (numThreads ε)) : 0 < rate n ε B k := by
  unfold rate
  have hn1 : (1 : ℝ) < n := by
    have h : 1 < n := by omega
    exact_mod_cast h
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hH : (0 : ℝ) < blockSize n ε := Nat.cast_pos.mpr (blockSize_pos hn ε)
  have hmeta : (0 : ℝ) < (metaLength n ε k : ℝ) := by
    rw [Nat.cast_pos]
    unfold metaLength
    exact pow_pos (blockSize_pos hn ε) _
  exact div_pos (Real.sqrt_pos.mpr (div_pos hlog hH)) (mul_pos hmeta hB)

end Cslib.MachineLearning.MultiscaleHedge

end

public section

set_option autoImplicit false

namespace Cslib.MachineLearning.MultiscaleHedge

open MathlibExt.GameTheory.Regret
open scoped BigOperators

-- The Hedge distribution of thread `k`'s current run on day `t`, as in `multiscalePlay`.
private noncomputable def threadDist (n : ℕ) (ε B : ℝ)
    (reward : Fin (horizon n ε) → (Fin n → ℝ)) (k : Fin (numThreads ε))
    (t : Fin (horizon n ε)) : Fin n → ℝ :=
  let w := Hedge.weights (rate n ε B k)
    ((List.range (metaDone n ε k t.val)).map
      (fun j => metaLoss n ε k reward B (runOf n ε k t.val) j))
    (fun _ => 1)
  fun a => w a / ∑ b, w b

-- Hedge weights from unit weights normalize to a distribution: they are positive.
private theorem isSimplex_threadDist {n : ℕ} (hn : 2 ≤ n) (ε B : ℝ)
    (reward : Fin (horizon n ε) → (Fin n → ℝ)) (k : Fin (numThreads ε))
    (t : Fin (horizon n ε)) : IsSimplex (threadDist n ε B reward k t) := by
  rw [isSimplex_iff]
  set w := Hedge.weights (rate n ε B k)
    ((List.range (metaDone n ε k t.val)).map
      (fun j => metaLoss n ε k reward B (runOf n ε k t.val) j))
    (fun _ => 1) with hw
  have hpos : ∀ i, 0 < w i := fun i => by
    rw [hw, Hedge.weights_apply]
    positivity
  have hsum : 0 < ∑ b, w b :=
    Finset.sum_pos (fun i _ => hpos i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨fun a => div_nonneg (hpos a).le hsum.le, ?_⟩
  change ∑ a, w a / ∑ b, w b = 1
  rw [← Finset.sum_div, div_self hsum.ne']

-- The uniform average of the threads' distributions is a distribution.
private theorem isSimplex_mixture {n : ℕ} {ε : ℝ}
    (d : Fin (numThreads ε) → Fin n → ℝ) (hd : ∀ k, IsSimplex (d k)) :
    IsSimplex fun a => (∑ k, d k a) / (numThreads ε : ℝ) := by
  have hN : (0 : ℝ) < numThreads ε := by
    unfold numThreads
    positivity
  rw [isSimplex_iff]
  refine ⟨fun a => div_nonneg (Finset.sum_nonneg fun k _ => ((isSimplex_iff _).mp (hd k)).1 a)
    hN.le, ?_⟩
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [fun k => ((isSimplex_iff _).mp (hd k)).2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self hN.ne'

-- The block size is between `4` and `66` times `log n / ε ^ 2`: with `m = ⌈log₂(1/ε)⌉`,
-- `1 / ε ≤ 2 ^ m < 2 / ε`, and the block size is the ceiling of `16 log(n) (2 ^ m) ^ 2`.
private theorem blockSize_bounds {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    4 * (Real.log n / ε ^ 2) ≤ (blockSize n ε : ℝ) ∧
      (blockSize n ε : ℝ) ≤ 66 * (Real.log n / ε ^ 2) := by
  set m := ⌈Real.logb 2 (1 / ε)⌉₊ with hm
  have hinv : 1 ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]
    linarith
  have hx : 0 ≤ Real.logb 2 (1 / ε) := Real.logb_nonneg (by norm_num) hinv
  have hA1 : 1 / ε ≤ (2 : ℝ) ^ m := by
    calc 1 / ε = (2 : ℝ) ^ Real.logb 2 (1 / ε) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2 : ℝ) ^ m := Real.rpow_natCast 2 m
  have hA2 : (2 : ℝ) ^ m < 2 / ε := by
    calc (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
      _ < (2 : ℝ) ^ (Real.logb 2 (1 / ε) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Nat.ceil_lt_add_one hx)
      _ = 2 / ε := by
          rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
            (by positivity), Real.rpow_one]
          ring
  set A := (2 : ℝ) ^ m with hA
  have hA0 : 0 ≤ A := by positivity
  have hsq1 : 1 / ε ^ 2 ≤ A ^ 2 := by
    rw [← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) hA1 2
  have hsq2 : A ^ 2 < 4 / ε ^ 2 := by
    have h := pow_lt_pow_left₀ hA2 hA0 two_ne_zero
    rwa [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn1
  -- `log 2 ≥ 1 / 2`, from `log x ≤ x - 1` at `x = 1 / 2`.
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlog : (1 / 2 : ℝ) ≤ Real.log n := hhalf.trans hlog2
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hL : Real.log n ≤ Real.log n / ε ^ 2 := le_div_self hlogpos.le hε2 hε21
  have hpow : (2 : ℝ) ^ (2 * numLevels ε) = 4 * A ^ 2 := by
    rw [hA, ← pow_mul, numLevels, ← hm]
    ring
  have hX : 4 * Real.log n * 2 ^ (2 * numLevels ε) = 16 * (Real.log n * A ^ 2) := by
    rw [hpow]
    ring
  have hLA : 0 ≤ Real.log n * A ^ 2 := by positivity
  have hlow := Nat.le_ceil (16 * (Real.log n * A ^ 2))
  have hup := Nat.ceil_lt_add_one (show 0 ≤ 16 * (Real.log n * A ^ 2) by positivity)
  have k1 : Real.log n * (1 / ε ^ 2) ≤ Real.log n * A ^ 2 :=
    mul_le_mul_of_nonneg_left hsq1 hlogpos.le
  have k2 : Real.log n * A ^ 2 < Real.log n * (4 / ε ^ 2) :=
    mul_lt_mul_of_pos_left hsq2 hlogpos
  have e1 : Real.log n * (1 / ε ^ 2) = Real.log n / ε ^ 2 := by ring
  have e2 : Real.log n * (4 / ε ^ 2) = 4 * (Real.log n / ε ^ 2) := by ring
  unfold blockSize
  rw [hX]
  constructor <;> linarith

-- The hypotheses `hB` and `hrew` belong to the wanted statement and are kept, but the
-- construction does not use them: the Hedge weights are positive for every rate and every
-- loss. For this reason the unused-variables linter is off and `unusedArguments` is silenced
-- here.
set_option linter.unusedVariables false in
/-- **Multi-scale multiplicative weights** (Peng–Rubinstein, STOC 2024,
arXiv:2310.19647, Algorithm 2): for `n ≥ 2` actions, a target `ε ∈ (0, 1]`, a
reward width `B > 0` and daily rewards in `[0, B]` over the horizon
`T = H^{2^S}`, the threads' current distributions and the learner's plays.
Each day, every thread plays the Hedge distribution of its current run — unit
weights updated by `Hedge.update` once per completed meta-day, at the tuned
rate `√(log n / H) / (H^{k-1} B)`, on the meta-day aggregated losses — and the
learner plays the uniform mixture of the threads' distributions. The block size
satisfies `4 (log n / ε²) ≤ H ≤ 66 (log n / ε²)`, i.e. `H = Θ(log n / ε²)`
with constants independent of `n` and `ε`. -/
@[nolint unusedArguments]
noncomputable def multiscalePlay {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {B : ℝ} (hB : 0 < B) (reward : Fin (horizon n ε) → (Fin n → ℝ))
    (hrew : ∀ t a, 0 ≤ reward t a ∧ reward t a ≤ B) :
    { data : (Fin (numThreads ε) → Fin (horizon n ε) → (Fin n → ℝ)) ×
        (Fin (horizon n ε) → (Fin n → ℝ)) //
      let threadPlay := data.1
      let play := data.2
      letI _hn0 := finNonempty hn
      (∀ t, IsSimplex (play t)) ∧
      (∀ t a, play t a = (∑ k, threadPlay k t a) / (numThreads ε : ℝ)) ∧
      (∀ k t, IsSimplex (threadPlay k t)) ∧
      (∀ k t, threadPlay k t =
        let w := Hedge.weights (rate n ε B k)
          ((List.range (metaDone n ε k t.val)).map
            (fun j => metaLoss n ε k reward B (runOf n ε k t.val) j))
          (fun _ => 1)
        fun a => w a / ∑ b, w b) ∧
      (4 * (Real.log n / ε ^ 2) ≤ (blockSize n ε : ℝ) ∧
        (blockSize n ε : ℝ) ≤ 66 * (Real.log n / ε ^ 2)) } :=
  ⟨(threadDist n ε B reward,
      fun t a => (∑ k, threadDist n ε B reward k t a) / (numThreads ε : ℝ)),
    fun t => isSimplex_mixture (fun k => threadDist n ε B reward k t)
      (fun k => isSimplex_threadDist hn ε B reward k t),
    fun _ _ => rfl,
    fun k t => isSimplex_threadDist hn ε B reward k t,
    fun _ _ => rfl,
    blockSize_bounds hn hε0 hε1⟩

end Cslib.MachineLearning.MultiscaleHedge

end
