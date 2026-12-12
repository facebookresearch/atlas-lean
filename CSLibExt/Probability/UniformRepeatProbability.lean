/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.IIDRepeatProbability
public import CSLibExt.Crypto.Hash.Birthday

/-!
# The uniform law minimizes the repeat probability

For `k` i.i.d. samples from any probability mass function on a nonempty finite
type of size `n`, the probability of pairwise distinct samples is at most
`n.descFactorial k / n ^ k`, attained by the uniform law, which hence minimizes
the collision probability `Cslib.Crypto.Birthday.collisionProb`.

Main result: `PMF.iidRepeatProbability_uniform_minimizes_holds`. The upper bound
and the uniform exact value are `PMF.iidRepeatProbability_uniform_minimizes`;
the collision inequality follows by identifying
`Cslib.Crypto.Birthday.collisionProb` with the uniform repeat probability
through `Cslib.Crypto.Birthday.collisionProb_eq`.

Source: Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6, 2023, §B.1, proof of Corollary B.2.
-/

public section

open scoped ENNReal

namespace PMF

/-- For any probability mass function `p` on a nonempty finite type `α` of cardinality `n`,
the probability that `k` independent samples from `p` are pairwise distinct is at most
`n.descFactorial k / n^k`. The uniform law `uniformFintype α` attains this bound and minimizes
the probability of a collision, expressed by `Cslib.Crypto.Birthday.collisionProb`; its exact
value is given by `Cslib.Crypto.Birthday.collisionProb_eq`.

Nonemptiness ensures that the uniform law is defined. The sample count `k` is arbitrary,
including zero and values greater than `n`.

Source: Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6, 2023, §B.1, proof of Corollary B.2. -/
public theorem iidRepeatProbability_uniform_minimizes_holds
    (α : Type*) [Fintype α] [Nonempty α] (p : PMF α) (k : ℕ) :
    p.iidDistinctProbability k ≤
        ((Fintype.card α).descFactorial k : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) ^ k ∧
      (uniformFintype α).iidDistinctProbability k =
        ((Fintype.card α).descFactorial k : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) ^ k ∧
      Cslib.Crypto.Birthday.collisionProb α k ≤ (p.iidRepeatProbability k).toReal
    := by
  obtain ⟨hle, hcount, hrep⟩ := iidRepeatProbability_uniform_minimizes α p k
  have hU := (uniformFintype α).iidDistinctProbability_add_iidRepeatProbability k
  have hx_le : ((Fintype.card α).descFactorial k : ℝ≥0∞) /
      (Fintype.card α : ℝ≥0∞) ^ k ≤ 1 := by
    rw [← hcount]
    calc (uniformFintype α).iidDistinctProbability k
        ≤ (uniformFintype α).iidDistinctProbability k +
          (uniformFintype α).iidRepeatProbability k := le_self_add
      _ = 1 := hU
  have hx_ne : ((Fintype.card α).descFactorial k : ℝ≥0∞) /
      (Fintype.card α : ℝ≥0∞) ^ k ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hx_le
  have hrepU : (uniformFintype α).iidRepeatProbability k =
      1 - ((Fintype.card α).descFactorial k : ℝ≥0∞) /
        (Fintype.card α : ℝ≥0∞) ^ k := by
    rw [(uniformFintype α).iidRepeatProbability_eq_one_sub k, hcount]
  have hmain : Cslib.Crypto.Birthday.collisionProb α k =
      ((uniformFintype α).iidRepeatProbability k).toReal := by
    rw [Cslib.Crypto.Birthday.collisionProb_eq α k, hrepU,
      ENNReal.toReal_sub_of_le hx_le ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_natCast]
  have hP := p.iidDistinctProbability_add_iidRepeatProbability k
  have hfinP : p.iidRepeatProbability k ≠ ⊤ := by
    have hle : p.iidRepeatProbability k ≤
        p.iidDistinctProbability k + p.iidRepeatProbability k := by
      rw [add_comm (p.iidDistinctProbability k)]
      exact le_self_add
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (hle.trans_eq hP)
  refine ⟨hle, hcount, ?_⟩
  rw [hmain]
  exact ENNReal.toReal_mono hfinP hrep

end PMF
