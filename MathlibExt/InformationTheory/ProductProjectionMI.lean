/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.ReferenceOutputKL

namespace InformationTheory

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open MathlibExt.InformationTheory.ReferenceOutputKL

/-- **Mutual information as distance to independence.** For a joint probability on standard
Borel spaces, the least KL divergence to any product probability is the mutual information
in nats. The product of the actual marginals attains it. If that value is finite, a pair
of reference probabilities attains it exactly when both references are the actual marginals.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of 16 August 2024, §4.1, Theorem 4.3, p. 69, for minimization over product laws. Uniqueness
here is asserted only at finite mutual information.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem mutualInformation_product_projection {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]
    (p : ProbabilityMeasure (X × Y)) :
    let μ := (p : Measure (X × Y))
    let I := ENNReal.ofReal (Real.log 2) * measureMutualInformation p
    IsLeast {r | ∃ (a : ProbabilityMeasure X) (b : ProbabilityMeasure Y),
      r = klDiv μ ((a : Measure X).prod b)} I ∧
    (I ≠ ⊤ → ∀ (a : ProbabilityMeasure X) (b : ProbabilityMeasure Y),
      klDiv μ ((a : Measure X).prod b) = I ↔
        μ.map Prod.fst = (a : Measure X) ∧ μ.map Prod.snd = (b : Measure Y)) := by
  let μ := (p : Measure (X × Y))
  let I := ENNReal.ofReal (Real.log 2) * measureMutualInformation p
  have splitKL (a : ProbabilityMeasure X) (b : ProbabilityMeasure Y) :
      klDiv μ ((a : Measure X).prod b) = I +
        (klDiv (μ.map Prod.fst) a + klDiv (μ.map Prod.snd) b) := by
    have hdis := Measure.disintegrate μ μ.condKernel
    have hc := klDiv_compProd_eq_add (μ.fst) (a : Measure X) μ.condKernel
      (Kernel.const X (b : Measure Y))
    rw [hdis, Measure.compProd_const, Measure.compProd_const] at hc
    change klDiv μ ((a : Measure X).prod b) = klDiv (μ.map Prod.fst) a +
      klDiv μ ((μ.map Prod.fst).prod b) at hc
    rw [hc, klDiv_prod_reference_eq_measureMutualInformation_add p (b : Measure Y)]
    dsimp only [I, μ]
    ac_rfl
  dsimp only
  constructor
  · constructor
    · exact ⟨⟨μ.map Prod.fst, ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; simp⟩⟩,
        ⟨μ.map Prod.snd, ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ]; simp⟩⟩,
        ofReal_log_two_mul_measureMutualInformation p⟩
    · rintro _ ⟨a,b,rfl⟩
      exact (le_self_add (a := I)).trans_eq (splitKL a b).symm
  · intro hI a b
    rw [splitKL]
    constructor
    · intro he
      have h0 := (ENNReal.add_le_add_iff_left hI).mp
        (show I + (klDiv (μ.map Prod.fst) a + klDiv (μ.map Prod.snd) b) ≤ I + 0 by
          simpa only [add_zero] using he.le)
      exact (add_eq_zero.mp (le_antisymm h0 bot_le)).imp klDiv_eq_zero_iff.mp klDiv_eq_zero_iff.mp
    · rintro ⟨ha,hb⟩
      change I + (klDiv (μ.map Prod.fst) a + klDiv (μ.map Prod.snd) b) = I
      rw [klDiv_eq_zero_iff.mpr ha, klDiv_eq_zero_iff.mpr hb, add_zero, add_zero]

end InformationTheory
