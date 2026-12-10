/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Attention.Basic
public import Mathlib.Data.Finset.Max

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
public theorem_wanted computes_softmax_normalizer {n : ℕ} (x m d : Fin (n + 1) → ℝ)
    (hm_init : m 0 = x 0) (hd_init : d 0 = 1)
    (hm_step : ∀ j : Fin n, m j.succ = max (m j.castSucc) (x j.succ))
    (hd_step : ∀ j : Fin n,
      d j.succ = d j.castSucc * Real.exp (m j.castSucc - m j.succ) +
        Real.exp (x j.succ - m j.succ)) :
    m (Fin.last n) = Finset.univ.sup' Finset.univ_nonempty x ∧
      d (Fin.last n) = (∑ j, Real.exp (x j - m (Fin.last n))) ∧
      ∀ i : Fin (n + 1),
        Real.exp (x i - m (Fin.last n)) / d (Fin.last n) =
          Cslib.MachineLearning.softmax x i

end Cslib.Algorithms.Lean.Numerical.OnlineNormalizer
