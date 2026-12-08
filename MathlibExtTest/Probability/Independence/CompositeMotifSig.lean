/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Independence.CompositeMotifSig

/-!
# Tests for composite motif Sig scores

The two-variable instance (`n = 2`) of `compositeMotif_sig_le_sum`, with the
product and the score sum over `Fin 2` unfolded: the joint tail bound, the
logarithmic bound under positive tail probabilities, and the existential bound.

Source: J. M. Carlson, A. Chakravarty, R. S. Khetani and R. H. Gross,
"Bounded search for de novo identification of degenerate cis-regulatory elements",
BMC Bioinformatics 7:254 (2006), Lemmas 1–2, Corollary 1, Equations 4–5 and Theorem 1,
https://doi.org/10.1186/1471-2105-7-254.
-/

namespace MathlibExtTest.Probability.Independence.CompositeMotifSig

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.CompositeMotifSigWanted

theorem compositeMotif_sig_le_sum_two {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin 2 → Ω → ℝ)
    (k : Fin 2 → ℝ) (hMeas : ∀ i, AEMeasurable (X i) P)
    (hIndep : iIndepFun X P) :
    let pM := P.real {ω | (∑ i, k i) ≤ ∑ i, X i ω}
    let p := fun i => P.real {ω | k i ≤ X i ω}
    p 0 * p 1 ≤ pM ∧
      ((∀ i, 0 < p i) →
        sigScore pM ≤ sigScore (p 0) + sigScore (p 1) ∧
          (∀ σ : ℝ, sigScore pM = σ →
            ∃ i : Fin 2, σ / ((2 : ℕ) : ℝ) ≤ sigScore (p i))) := by
  intro pM p
  have h := compositeMotif_sig_le_sum P 2 X k hMeas hIndep
  refine ⟨?_, ?_⟩
  · have h1 : (∏ i, P.real {ω | k i ≤ X i ω})
        ≤ P.real {ω | (∑ i, k i) ≤ ∑ i, X i ω} := h.1
    rw [Fin.prod_univ_two] at h1
    exact h1
  · intro hpos
    refine ⟨?_, ?_⟩
    · have h2 : sigScore (P.real {ω | (∑ i, k i) ≤ ∑ i, X i ω})
          ≤ ∑ i, sigScore (P.real {ω | k i ≤ X i ω}) := (h.2 hpos).1
      conv at h2 => rhs; rw [Fin.sum_univ_two]
      exact h2
    · intro σ hσ
      exact (h.2 hpos).2 σ (by decide) hσ

end MathlibExtTest.Probability.Independence.CompositeMotifSig
