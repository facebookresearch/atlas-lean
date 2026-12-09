/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.HasLaw

/-!
# Composite motif Sig scores

This module defines the raw Sig score `sigScore p = -log p` and proves
`compositeMotif_sig_le_sum`: for finitely many jointly independent,
almost-everywhere measurable real random variables, the probability that their
sum reaches the sum of thresholds is at least the product of the individual
inclusive upper-tail probabilities. If every individual tail probability is
positive, the composite raw Sig score is at most the sum of the individual
scores, and if moreover `n > 0`, some instantiation has score at least the
composite score divided by `n`.

Source: J. M. Carlson, A. Chakravarty, R. S. Khetani and R. H. Gross,
"Bounded search for de novo identification of degenerate cis-regulatory elements",
BMC Bioinformatics 7:254 (2006), Lemmas 1–2, Corollary 1, Equations 4–5 and Theorem 1,
https://doi.org/10.1186/1471-2105-7-254. Carlson et al. state the product inequality for independent
variables (Corollary 1) and the Sig bounds for motif counts (Lemma 2 and Theorem 1). The
positive-tail Sig bounds for arbitrary real variables are derived here.
-/

@[expose] public section

namespace WantedExt.Biology.CompositeMotifSigWanted

open MeasureTheory ProbabilityTheory

/-- The raw Sig score `-log p`, with its probability interpretation restricted to `0 < p`.
This uses the natural logarithm and does not apply a multiple-testing correction. -/
noncomputable def sigScore (p : ℝ) : ℝ := -Real.log p

/-- For finitely many jointly independent, almost-everywhere measurable real random variables
`X i` and arbitrary real thresholds `k i`, the probability that their sum reaches the sum of
thresholds is at least the product of their individual inclusive upper-tail probabilities.
At `n = 2` this gives the inequality in Lemma 1, not its zero-threshold equality for counts.

If the individual tail probabilities are positive, the composite raw Sig score is at most
the sum of the individual scores. If also `n > 0` and the composite score is `σ`, some
instantiation has score at least `σ / n`. Positivity is required only for the logarithmic
conclusions, and nonemptiness only for the existential conclusion. These are raw scores,
before the practical Bonferroni correction.

Source: J. M. Carlson, A. Chakravarty, R. S. Khetani and R. H. Gross,
"Bounded search for de novo identification of degenerate cis-regulatory elements",
BMC Bioinformatics 7:254 (2006), Lemmas 1–2, Corollary 1, Equations 4–5 and Theorem 1,
https://doi.org/10.1186/1471-2105-7-254. Carlson et al. state the product inequality for independent
variables (Corollary 1) and the Sig bounds for motif counts (Lemma 2 and Theorem 1). The
positive-tail Sig bounds for arbitrary real variables are derived here. -/
public theorem compositeMotif_sig_le_sum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (X : Fin n → Ω → ℝ)
    (k : Fin n → ℝ) (hMeas : ∀ i, AEMeasurable (X i) P)
    (hIndep : iIndepFun X P) :
    let pM := P.real {ω | (∑ i, k i) ≤ ∑ i, X i ω}
    let p := fun i => P.real {ω | k i ≤ X i ω}
    (∏ i, p i) ≤ pM ∧
      ((∀ i, 0 < p i) →
        sigScore pM ≤ (∑ i, sigScore (p i)) ∧
          (∀ σ : ℝ, 0 < n → sigScore pM = σ →
            ∃ i : Fin n, σ / (n : ℝ) ≤ sigScore (p i))) := by
  intro pM p
  have hmap : P.map (fun ω i => X i ω) = Measure.pi fun i => P.map (X i) :=
    hIndep.map_fun_eq_pi_map hMeas
  have : ∀ i, IsFiniteMeasure (P.map (X i)) := fun i => P.isFiniteMeasure_map _
  have hpi : P.map (fun ω i => X i ω) (Set.pi Set.univ fun i => Set.Ici (k i))
      = ∏ i, P (X i ⁻¹' Set.Ici (k i)) := by
    rw [hmap, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact Measure.map_apply_of_aemeasurable (hMeas i) measurableSet_Ici
  have hlhs : P.map (fun ω i => X i ω) (Set.pi Set.univ fun i => Set.Ici (k i))
      = P ((fun ω i => X i ω) ⁻¹' (Set.pi Set.univ fun i => Set.Ici (k i))) :=
    Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval hMeas)
      (MeasurableSet.univ_pi fun i => measurableSet_Ici)
  have hfact : P ((fun ω i => X i ω) ⁻¹' (Set.pi Set.univ fun i => Set.Ici (k i)))
      = ∏ i, P (X i ⁻¹' Set.Ici (k i)) :=
    hlhs.symm.trans hpi
  have hsub : (fun ω i => X i ω) ⁻¹' (Set.pi Set.univ fun i => Set.Ici (k i))
      ⊆ {ω | (∑ i, k i) ≤ ∑ i, X i ω} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ici] at hω
    exact Finset.sum_le_sum fun i _ => hω i
  have hmono : P ((fun ω i => X i ω) ⁻¹' (Set.pi Set.univ fun i => Set.Ici (k i)))
      ≤ P {ω | (∑ i, k i) ≤ ∑ i, X i ω} :=
    measure_mono hsub
  have h2a : (∏ i, P {ω | k i ≤ X i ω})
      = P ((fun ω i => X i ω) ⁻¹' (Set.pi Set.univ fun i => Set.Ici (k i))) :=
    hfact.symm
  have h2b : (∏ i, P {ω | k i ≤ X i ω}).toReal = ∏ i, P.real {ω | k i ≤ X i ω} :=
    ENNReal.toReal_prod _ _
  have hprod : (∏ i, p i) ≤ pM := by
    change (∏ i, P.real {ω | k i ≤ X i ω}) ≤ P.real {ω | (∑ i, k i) ≤ ∑ i, X i ω}
    rw [← h2b, h2a]
    exact ENNReal.toReal_mono (measure_ne_top P _) hmono
  refine ⟨hprod, ?_⟩
  intro hpos
  have hprodpos : 0 < ∏ i, P.real {ω | k i ≤ X i ω} :=
    Finset.prod_pos fun i _ => hpos i
  have hlog : Real.log (∏ i, p i) ≤ Real.log pM :=
    Real.log_le_log hprodpos hprod
  have hsumlog : (∑ i, Real.log (p i)) = Real.log (∏ i, p i) :=
    (Real.log_prod fun i _ => ne_of_gt (hpos i)).symm
  have hle1 : sigScore pM ≤ ∑ i, sigScore (p i) := by
    rw [← hsumlog] at hlog
    simp only [sigScore, Finset.sum_neg_distrib]
    exact neg_le_neg hlog
  refine ⟨hle1, ?_⟩
  intro σ hn hσeq
  have hn' : (n : ℝ) ≠ 0 := fun h => hn.ne' (Nat.cast_eq_zero.mp h)
  have hσ : σ = ∑ _i : Fin n, σ / (n : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ σ hn']
  have hle2 : (∑ _i : Fin n, σ / (n : ℝ)) ≤ ∑ i, sigScore (p i) := by
    rw [← hσ, ← hσeq]
    exact hle1
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle2
  exact ⟨i, hi⟩

end WantedExt.Biology.CompositeMotifSigWanted
