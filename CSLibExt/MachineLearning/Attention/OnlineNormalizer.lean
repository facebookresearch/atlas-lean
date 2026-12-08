/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.Basic
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Data.Finset.Max

/-!
# Online softmax normalizer

`OnlineNormalizer.scan x k` computes the maximum and the max-shifted exponential sum
of the scores `x 0, …, x k`. It starts from the first score, so no real-valued sentinel is
needed. The state update reads only the old state and the next score. Normalizing a score
using the resulting state gives its ordinary softmax weight on that prefix.
`OnlineNormalizer.scan_correct` specializes both invariants and the weight identity to the
complete vector.

This is an exact-real result, not an error or performance bound.

## Reference

Maxim Milakov and Natalia Gimelshein,
[Online normalizer calculation for softmax](https://arxiv.org/abs/1805.02867),
Algorithm 3 and Theorem 1.
-/

@[expose] public section

namespace Cslib.MachineLearning

/-- The two registers of the online normalizer after a nonempty prefix. -/
structure OnlineNormalizer where
  /-- Running maximum of the scores. -/
  maxScore : ℝ
  /-- Sum of the exponentials shifted by the running maximum. -/
  denom : ℝ

namespace OnlineNormalizer

/-- Incorporate a score by rescaling the accumulated mass to the new maximum. -/
noncomputable def step (s : OnlineNormalizer) (t : ℝ) : OnlineNormalizer :=
  let m := max s.maxScore t
  ⟨m, s.denom * Real.exp (s.maxScore - m) + Real.exp (t - m)⟩

/-- Scan the nonempty prefix through position `k` (inclusive), starting at `(x 0, 1)`. -/
noncomputable def scan {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : OnlineNormalizer :=
  Fin.induction ⟨x 0, 1⟩ (fun i s => s.step (x i.succ)) k

/-- The first score is its own maximum and contributes `exp(0) = 1`. -/
@[simp] theorem scan_zero {n : ℕ} (x : Fin (n + 1) → ℝ) : scan x 0 = ⟨x 0, 1⟩ :=
  Fin.induction_zero ..

/-- Extending the prefix by one position uses only the previous state and the new score. -/
theorem scan_succ {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin n) :
    scan x i.succ = (scan x i.castSucc).step (x i.succ) :=
  Fin.induction_succ ..

/-- The running maximum is attained in the prefix and bounds every score in it. -/
theorem isGreatest_maxScore {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    IsGreatest (Set.range (Fin.take (k.val + 1) k.isLt x)) (scan x k).maxScore := by
  induction k using Fin.induction with
  | zero =>
    change IsGreatest (Set.range (Fin.take 1 _ x)) (x 0)
    rw [Set.range_unique]
    exact isGreatest_singleton
  | succ i ih =>
    rw [scan_succ]
    change IsGreatest (Set.range (Fin.take (i.val + 1).succ i.succ.isLt x))
      (max (scan x i.castSucc).maxScore (x i.succ))
    rw [Fin.take_succ_eq_snoc, Fin.range_snoc, max_comm]
    exact ih.insert _

/-- The running denominator is the shifted exponential sum over *positions* in the prefix. -/
theorem denom_eq_sum_exp {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    (scan x k).denom = ∑ j, Real.exp (Fin.take (k.val + 1) k.isLt x j - (scan x k).maxScore) := by
  induction k using Fin.induction with
  | zero =>
    change 1 = ∑ j : Fin 1, Real.exp (Fin.take 1 _ x j - x 0)
    rw [Fin.sum_univ_one]
    change 1 = Real.exp (x 0 - x 0)
    simp
  | succ i ih =>
    let s := scan x i.castSucc
    let m := max s.maxScore (x i.succ)
    rw [scan_succ]
    change s.denom * Real.exp (s.maxScore - m) + Real.exp (x i.succ - m) =
      ∑ j : Fin ((i.val + 1) + 1), Real.exp (Fin.take _ _ x j - m)
    rw [Fin.sum_univ_castSucc]
    apply congrArg (· + Real.exp (x i.succ - m))
    change (scan x i.castSucc).denom * _ = _
    rw [ih, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Real.exp_add]
    exact congrArg Real.exp (sub_add_sub_cancel _ _ _)

/-- The computed denominator is strictly positive at every step. -/
theorem denom_pos {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : 0 < (scan x k).denom := by
  rw [denom_eq_sum_exp]
  exact Real.sum_exp_pos _

/-- Using the scanned state to normalize any prefix position gives its ordinary softmax weight. -/
theorem weight_eq_softmax {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (j : Fin (k.val + 1)) :
    Real.exp (x (Fin.castLE k.isLt j) - (scan x k).maxScore) / (scan x k).denom =
      softmax (Fin.take (k.val + 1) k.isLt x) j := by
  rw [denom_eq_sum_exp]
  simpa only [softmax, Real.softmax, sub_eq_add_neg, Fin.take_apply] using
    Real.softmax_add_const (Fin.take (k.val + 1) k.isLt x) (-(scan x k).maxScore) j

/-- Algorithm 3 on a whole nonempty vector: the final state contains the attained maximum and
its shifted exponential sum, and its normalized weights agree pointwise with softmax. -/
theorem scan_correct {n : ℕ} (x : Fin (n + 1) → ℝ) :
    let s := scan x (Fin.last n)
    IsGreatest (Set.range x) s.maxScore ∧ s.denom = ∑ j, Real.exp (x j - s.maxScore) ∧
      ∀ j, Real.exp (x j - s.maxScore) / s.denom = softmax x j :=
  ⟨isGreatest_maxScore x (Fin.last n), denom_eq_sum_exp x (Fin.last n),
    weight_eq_softmax x (Fin.last n)⟩

end OnlineNormalizer

end Cslib.MachineLearning

namespace Cslib.Algorithms.Lean.Numerical.OnlineNormalizer

/-- **The online normalizer computes the softmax normalizer.** For a nonempty finite real
input, initialize the running maximum at the first input and the normalizer at `1`, then
update both once per subsequent input using the online recurrence. The final maximum is
the input maximum, the final normalizer is the sum of exponentials shifted by that maximum,
and dividing each shifted exponential by this normalizer gives `Cslib.MachineLearning.softmax`.

Indices are zero-based: `n + 1` is the input length and `Fin.last n` is the final index.
Initializing at the first input is the real-valued form of the source's initial state
`(-∞, 0)`. All operations are in exact real arithmetic.

Sources: M. Milakov and N. Gimelshein, *Online normalizer calculation for softmax* (2018),
arXiv:1805.02867, Algorithm 3 and Theorem 1; T. Dao et al., *FlashAttention: Fast and
Memory-Efficient Exact Attention with IO-Awareness* (2022), arXiv:2205.14135, §3.1 and
Appendix C, proof of Theorem 1 (the prefix maximum and normalizer invariant). -/
theorem computes_softmax_normalizer {n : ℕ} (x m d : Fin (n + 1) → ℝ)
    (hm_init : m 0 = x 0) (hd_init : d 0 = 1)
    (hm_step : ∀ j : Fin n, m j.succ = max (m j.castSucc) (x j.succ))
    (hd_step : ∀ j : Fin n,
      d j.succ = d j.castSucc * Real.exp (m j.castSucc - m j.succ) +
        Real.exp (x j.succ - m j.succ)) :
    m (Fin.last n) = Finset.univ.sup' Finset.univ_nonempty x ∧
      d (Fin.last n) = (∑ j, Real.exp (x j - m (Fin.last n))) ∧
      ∀ i : Fin (n + 1),
        Real.exp (x i - m (Fin.last n)) / d (Fin.last n) =
          Cslib.MachineLearning.softmax x i := by
  have key : ∀ k : Fin (n + 1),
      m k = (Cslib.MachineLearning.OnlineNormalizer.scan x k).maxScore ∧
        d k = (Cslib.MachineLearning.OnlineNormalizer.scan x k).denom := by
    intro k
    induction k using Fin.induction with
    | zero => simp [hm_init, hd_init]
    | succ i ih =>
      obtain ⟨ihm, ihd⟩ := ih
      rw [Cslib.MachineLearning.OnlineNormalizer.scan_succ]
      have hm : m i.succ =
          max (Cslib.MachineLearning.OnlineNormalizer.scan x i.castSucc).maxScore (x i.succ) := by
        rw [hm_step, ihm]
      refine ⟨hm, ?_⟩
      rw [hd_step, ihd, ihm, hm]
      rfl
  have h := Cslib.MachineLearning.OnlineNormalizer.scan_correct x
  dsimp only at h
  obtain ⟨hmax, hden, hw⟩ := h
  obtain ⟨hm, hd⟩ := key (Fin.last n)
  refine ⟨?_, ?_, ?_⟩
  · rw [hm]
    apply le_antisymm
    · obtain ⟨i, hi⟩ := hmax.1
      rw [← hi]
      exact Finset.le_sup' x (Finset.mem_univ i)
    · exact Finset.sup'_le _ _ fun i _ => hmax.2 ⟨i, rfl⟩
  · rw [hd, hm]
    exact hden
  · intro i
    rw [hd, hm]
    exact hw i

end Cslib.Algorithms.Lean.Numerical.OnlineNormalizer
