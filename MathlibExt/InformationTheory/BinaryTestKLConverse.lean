/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.BinaryRelativeEntropy
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

namespace InformationTheory

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private lemma bool_law {ν : Measure Bool} [IsProbabilityMeasure ν] :
    ν = bernoulliMeasure true false ⟨ν.real {true}, measureReal_nonneg, measureReal_le_one⟩ := by
  let a : unitInterval := ⟨ν.real {true}, measureReal_nonneg, measureReal_le_one⟩
  change ν = bernoulliMeasure true false a
  rw [Measure.ext_iff_singleton]; intro b
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ν.real {b} = (bernoulliMeasure true false a).real {b}
  cases b
  · have h : ({false} : Set Bool) = {true}ᶜ := by ext x; cases x <;> simp
    rw [show (bernoulliMeasure true false a).real {false} = 1 - (a : ℝ) by simp, h,
      probReal_compl_eq_one_sub (measurableSet_singleton _)]
  · simp [a]

/-- **Weak converse for randomized binary testing.** For a test accepting with probabilities
$\alpha$ under $P$ and $\beta$ under $Q$, the binary divergences $d(\alpha\Vert\beta)$ and
$d(\beta\Vert\alpha)$ are bounded by $D(P\Vert Q)$ and $D(Q\Vert P)$ respectively. Both
bounds use natural logarithms and include infinite divergence and endpoint probabilities.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §14.3, Theorem 14.8, p. 282, with the binary divergence of (2.6).
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem weak_converse_binary_test {A : Type*} [MeasurableSpace A] (P Q : Measure A)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (K : Kernel A Bool) [IsMarkovKernel K] :
    let a : unitInterval := ⟨(K ∘ₘ P).real {true}, measureReal_nonneg, measureReal_le_one⟩
    let b : unitInterval := ⟨(K ∘ₘ Q).real {true}, measureReal_nonneg, measureReal_le_one⟩
    MathlibExt.InformationTheory.binaryRelativeEntropy a b ≤ klDiv P Q ∧
      MathlibExt.InformationTheory.binaryRelativeEntropy b a ≤ klDiv Q P := by
  dsimp only [MathlibExt.InformationTheory.binaryRelativeEntropy]
  rw [← bool_law (ν := K ∘ₘ P), ← bool_law (ν := K ∘ₘ Q)]
  exact ⟨klDiv_comp_right_le P Q K, klDiv_comp_right_le Q P K⟩

end InformationTheory
