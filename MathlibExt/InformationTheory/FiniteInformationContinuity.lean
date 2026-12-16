/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.InformationMeasures

namespace InformationTheory

open Real Filter
open scoped Topology ENNReal

private lemma entropy_limit {A T : Type*} [Fintype A] {l : Filter T} (p : T → PMF A) (q : PMF A)
    (h : ∀ a, Tendsto (fun t => (p t a).toReal) l (𝓝 (q a).toReal)) :
    Tendsto (fun t => shannonEntropy (p t)) l (𝓝 (shannonEntropy q)) := by
  exact (tendsto_finsetSum _ (fun a _ => continuous_negMulLog.continuousAt.tendsto.comp
    (h a))).div_const _

/-- **Continuity of finite information measures.** Let $X$ and $Y$ be finite alphabets with all
singletons measurable. Let $(P_t)$ be joint laws on $X\times Y$ whose masses converge at every
pair, along a filter on the index set, to those of a joint law $Q$. The joint Shannon entropy
and the mutual information of the two coordinates, both in bits, converge to their values at $Q$.
For any fixed joint law $R$ positive at every pair, the KL divergence from $P_t$ to $R$ converges
to that from $Q$ to $R$, using natural logarithms. Neither $P_t$ nor $Q$ needs full support.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §4.5, Proposition 4.8, p. 78 (divergence and entropy), and
§4.7, Proposition 4.13(a), p. 81 (mutual information).
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem finite_information_continuity {X Y T : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y]
    {l : Filter T} (p : T → PMF (X × Y)) (q r : PMF (X × Y)) (hr : ∀ x, r x ≠ 0)
    (h : ∀ x, Tendsto (fun t => (p t x).toReal) l (𝓝 (q x).toReal)) :
    Tendsto (fun t => klDiv (p t).toMeasure r.toMeasure) l (𝓝 (klDiv q.toMeasure r.toMeasure)) ∧
    Tendsto (fun t => shannonEntropy (p t)) l (𝓝 (shannonEntropy q)) ∧
    Tendsto (fun t => finiteMutualInformation (p t)) l (𝓝 (finiteMutualInformation q)) := by
  have H := entropy_limit p q h
  refine ⟨?_, H, ?_⟩
  · have form (P : PMF (X × Y)) : klDiv P.toMeasure r.toMeasure =
        ENNReal.ofReal (∑ x, (-negMulLog (P x).toReal - (P x).toReal * log (r x).toReal)) := by
      rw [klDiv_toMeasure_eq_ofReal_sum (fun x hx => (hr x hx).elim)]
      congr 1; apply Finset.sum_congr rfl; intro x _
      by_cases hh : P x = 0
      · simp [hh]
      · rw [log_div (ENNReal.toReal_pos hh (P.apply_ne_top x)).ne'
          (ENNReal.toReal_pos (hr x) (r.apply_ne_top x)).ne', negMulLog]; ring
    simp only [form]
    exact ENNReal.tendsto_ofReal (tendsto_finsetSum _ fun x _ =>
      ((continuous_negMulLog.continuousAt.tendsto.comp (h x)).neg).sub ((h x).mul_const _))
  · simp only [finiteMutualInformation_eq]
    apply Filter.Tendsto.sub _ H
    apply Filter.Tendsto.add
    · apply entropy_limit; intro x; simp only [PMF.toReal_map_fst_apply]
      exact tendsto_finsetSum _ fun y _ => h (x,y)
    · apply entropy_limit; intro y; simp only [PMF.toReal_map_snd_apply]
      exact tendsto_finsetSum _ fun x _ => h (x,y)

end InformationTheory
