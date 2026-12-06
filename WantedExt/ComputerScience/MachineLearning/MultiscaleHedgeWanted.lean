/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Hedge
public import MathlibExt.GameTheory.Regret
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Defs

/-!
# Multi-scale multiplicative weights for swap regret (wanted construction)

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
reward-to-loss convention `ℓ = B - r`: shifting all rewards of a meta-day by
the constant `B` preserves the multiplicative-weights distributions while
keeping every loss in `[0, B]`. Past the horizon the losses are zero (the
construction only queries days below it). -/
noncomputable def dayLoss {n : ℕ} {ε : ℝ}
    (reward : Fin (horizon n ε) → (Fin n → ℝ)) (B : ℝ) (t : ℕ) : Fin n → ℝ :=
  fun a => if h : t < horizon n ε then B - reward ⟨t, h⟩ a else 0

/-- **Meta-day aggregated losses.** The sum of the losses of the `H^{k-1}` days
of meta-day `j` of run `ℓ` of thread `k`; for rewards in `[0, B]` these lie in
`[0, H^{k-1} B]`, the payoff bound the source's MWU tuning assumes. -/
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
def_wanted multiscalePlay {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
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
        (blockSize n ε : ℝ) ≤ 66 * (Real.log n / ε ^ 2)) }

end Cslib.MachineLearning.MultiscaleHedge
