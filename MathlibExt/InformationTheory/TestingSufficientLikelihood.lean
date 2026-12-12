/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.Sufficiency.Discrete

namespace InformationTheory

open MathlibExt.Probability.Statistics.Sufficiency
open scoped ENNReal NNReal

/-- **Sufficiency of the likelihood ratio.** In a discrete experiment with alternatives $P$
and $Q$, retaining just the atomwise ratio $P(x)/Q(x)$ preserves sufficiency for the binary
parameter. A positive numerator over a zero denominator is assigned infinity; outcomes null
under both laws do not affect the conclusion.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §14.2, Corollary 14.7, p. 282. The nonnegative extended likelihood ratio
encodes the same statistic as its extended logarithm on the support of the experiment.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem likelihood_ratio_sufficient {A : Type*} (p q : PMF A) :
    IsSufficientPMF (fun b : Bool => if b then p else q) (fun x => p x / q x) := by
  classical
  let g : Bool → ℝ≥0∞ → ℝ≥0 := fun b t =>
    if t = ⊤ then (if b then 1 else 0) else (if b then t.toNNReal else 1)
  let h : A → ℝ≥0 := fun x => if q x = 0 then (p x).toNNReal else (q x).toNNReal
  apply isSufficientPMF_of_factorization g h
  intro b x
  by_cases hq : q x = 0
  · by_cases hp : p x = 0
    · cases b <;> simp [hq,hp,g,h]
    · have hi : p x / q x = ⊤ := ENNReal.div_eq_top.mpr (Or.inl ⟨hp,hq⟩)
      rw [hq] at hi
      cases b <;> simp [g,h,hq,hi,ENNReal.coe_toNNReal (p.apply_ne_top x)]
  · have ht := ENNReal.div_ne_top (p.apply_ne_top x) hq
    cases b <;> simp [g,h,ht,hq,-ENNReal.toNNReal_div, ENNReal.coe_toNNReal (q.apply_ne_top x),
      ENNReal.coe_mul, ENNReal.coe_toNNReal ht, ENNReal.div_mul_cancel hq (q.apply_ne_top x)]

end InformationTheory
