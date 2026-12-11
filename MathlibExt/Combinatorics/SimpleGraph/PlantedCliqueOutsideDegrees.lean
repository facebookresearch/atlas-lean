/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.PlantedClique

import Mathlib.MeasureTheory.Integral.Pi
import MathlibExt.Probability.HoeffdingBounded

/-!
# Outside degrees in the planted clique model

For each vertex outside the planted set, its edges to the set are distinct fair Bernoulli
coordinates of the background graph. Hoeffding's inequality and a union bound control the
largest outside degree into the set.
-/

open MeasureTheory ProbabilityTheory unitInterval

namespace SimpleGraph

variable {n : ℕ}

private local instance : MeasurableSingletonClass (SimpleGraph (Fin n)) where
  measurableSet_singleton G := by
    have h : edgeSet ⁻¹' {G.edgeSet} = {G} := by
      ext H
      simp [edgeSet_injective.eq_iff]
    rw [← h]
    exact measurable_edgeSet (measurableSet_singleton G.edgeSet)

private noncomputable def halfCoin : I := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma adj_plant_of_notMem (S : Finset (Fin n)) (G : SimpleGraph (Fin n))
    {v u : Fin n} (hv : v ∉ S) :
    (G ⊔ (⊤ : SimpleGraph (S : Set (Fin n))).spanningCoe).Adj v u ↔ G.Adj v u := by
  rw [sup_adj, map_adj']
  constructor
  · rintro (h | ⟨-, a, -, -, rfl, -⟩)
    · exact h
    · exact (hv a.property).elim
  · exact Or.inl

open Classical in
private lemma binomialRandom_outsideDegree_tail (S : Finset (Fin n)) (hS : S.Nonempty)
    {v : Fin n} (hv : v ∉ S) :
    (binomialRandom (Fin n) halfCoin).real
        {G | (5 / 8 : ℝ) * S.card < ((S.filter (G.Adj v)).card : ℝ)} ≤
      Real.exp (-(S.card : ℝ) / 32) := by
  -- Work with the very product of edge coordinates used by Mathlib's binomial graph law.
  let marginal (e : Sym2 (Fin n)) : Measure Prop :=
    bernoulliMeasure (¬ e.IsDiag) False halfCoin
  let μ := Measure.pi marginal
  let graph (ω : Sym2 (Fin n) → Prop) : SimpleGraph (Fin n) := fromEdgeSet {e | ω e}
  have hGraph : Measurable graph := measurable_fromEdgeSet.comp measurable_setOfPred
  have hLaw : binomialRandom (Fin n) halfCoin = μ.map graph := by
    rw [binomialRandom_eq_map, setBernoulli_eq_map, Measure.infinitePi_eq_pi,
      Measure.map_map measurable_fromEdgeSet measurable_setOfPred]
    simp only [Function.comp_def, Set.mem_compl_iff, Sym2.mem_diagSet, graph, μ, marginal]
  rw [hLaw, map_measureReal_apply hGraph MeasurableSet.of_discrete]
  let equiv := S.equivFin.symm
  let edge (i : Fin S.card) : Sym2 (Fin n) := s(v, (equiv i : Fin n))
  have he : Function.Injective edge := fun i j hij =>
    equiv.injective (Subtype.ext (Sym2.congr_right.mp hij))
  have hne (i : Fin S.card) : v ≠ (equiv i : Fin n) :=
    fun h => hv (h.symm ▸ (equiv i).property)
  let indicator (b : Prop) : ℝ := if b then 1 else 0
  have hIndicator : Measurable indicator := Measurable.of_discrete
  let X (i : Fin S.card) (ω : Sym2 (Fin n) → Prop) : ℝ := indicator (ω (edge i))
  have hIndep : iIndepFun X μ :=
    (iIndepFun_pi (μ := marginal) (X := fun _ => indicator)
      (fun _ => hIndicator.aemeasurable)).precomp he
  have hMeas (i : Fin S.card) : AEMeasurable (X i) μ :=
    (hIndicator.comp (measurable_pi_apply (edge i))).aemeasurable
  have hRange (i : Fin S.card) : ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 := by
    apply Filter.Eventually.of_forall
    intro ω
    change (if ω (edge i) then (1 : ℝ) else 0) ∈ Set.Icc 0 1
    split_ifs <;> simp
  have hMean (i : Fin S.card) : ∫ ω, X i ω ∂μ = (1 / 2 : ℝ) := by
    change ∫ ω, indicator (ω (edge i)) ∂Measure.pi marginal = _
    rw [integral_comp_eval hIndicator.aestronglyMeasurable]
    have hOff : ¬ (edge i).IsDiag := fun h => hne i (Sym2.mk_isDiag_iff.mp h)
    simp [marginal, integral_bernoulliMeasure, hOff, indicator, halfCoin]
  have hCount (ω : Sym2 (Fin n) → Prop) [DecidablePred ((graph ω).Adj v)] :
      ∑ i, X i ω = ((S.filter ((graph ω).Adj v)).card : ℝ) := by
    calc
      _ = ∑ u : S, (if (graph ω).Adj v u then (1 : ℝ) else 0) := by
        apply Fintype.sum_equiv equiv
        intro i
        simp [X, indicator, edge, graph, fromEdgeSet_adj, hne i]
      _ = ∑ u ∈ S, (if (graph ω).Adj v u then (1 : ℝ) else 0) :=
        Finset.sum_coe_sort S (fun u => if (graph ω).Adj v u then (1 : ℝ) else 0)
      _ = _ := Finset.sum_boole _ _
  have hSize : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hSubset : graph ⁻¹' {G | (5 / 8 : ℝ) * S.card < ((S.filter (G.Adj v)).card : ℝ)} ⊆
      {ω | (1 / 8 : ℝ) ≤ (1 / S.card : ℝ) * ∑ i, X i ω -
        (1 / S.card : ℝ) * ∑ i, ∫ ω, X i ω ∂μ} := by
    intro ω hω
    have hStrict : (5 / 8 : ℝ) * S.card < ∑ i, X i ω := by
      rw [@hCount ω (fun u => Classical.propDecidable ((graph ω).Adj v u))]
      exact hω
    simp only [Set.mem_ofPred_eq, hMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← mul_sub, one_div (S.card : ℝ), ← div_eq_inv_mul, le_div_iff₀ hSize]
    linarith only [hStrict]
  refine (measureReal_mono hSubset).trans ?_
  convert MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_ge_le
    hIndep hMeas hRange (t := 1 / 8) (by norm_num) using 1
  congr 1
  ring

public section

open Classical in
/-- **Outside vertices have at most five eighths of the planted set as neighbors.**
For a nonempty set `S` of vertices in `Fin n`, draw the graph from the conditional law of
`plantedCliqueModel n` given `S`. The probability that some vertex outside `S` has strictly
more than `(5/8) * S.card` neighbors in `S` is at most `n * exp (-S.card / 32)`, with the
cardinalities interpreted as real numbers.

The model uses the fair background graph of Alon, Krivelevich and Sudakov, *Finding a large
hidden clique in a random graph* (1998), Section 1. Planting preserves the edges from an
outside vertex to `S`. Their indicators have mean `1/2`, so the one-sided Hoeffding bound
(Bach, *Learning Theory from First Principles*, Proposition 1.2; Hoeffding, 1963, Theorem 2)
at deviation `1/8` applies to each outside vertex. A union bound does not require independence
between different outside vertices. -/
lemma plantedCliqueModel_outsideDegree_tail (S : Finset (Fin n)) (hS : S.Nonempty) :
    ((plantedCliqueModel n).conditionalLaw S).toMeasure.real
        {G | ∃ v ∉ S, (5 / 8 : ℝ) * S.card < ((S.filter (G.Adj v)).card : ℝ)} ≤
      (n : ℝ) * Real.exp (-(S.card : ℝ) / 32) := by
  let outside : Finset (Fin n) := Finset.univ \ S
  let bad (v : Fin n) : Set (SimpleGraph (Fin n)) :=
    {G | (5 / 8 : ℝ) * S.card < ((S.filter (G.Adj v)).card : ℝ)}
  let plant (G : SimpleGraph (Fin n)) := G ⊔ (⊤ : SimpleGraph (S : Set (Fin n))).spanningCoe
  have hEvent : plant ⁻¹'
      {G | ∃ v ∉ S, (5 / 8 : ℝ) * S.card < ((S.filter (G.Adj v)).card : ℝ)} =
      ⋃ v ∈ outside, bad v := by
    ext G
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, outside,
      Finset.mem_sdiff, Finset.mem_univ, true_and, bad]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    -- The preimage uses the same decision procedure as the event on arbitrary graphs.
    have hFilter : @Finset.filter _ ((plant G).Adj v)
        (fun u => Classical.propDecidable ((plant G).Adj v u)) S = S.filter (G.Adj v) := by
      ext u
      simp only [Finset.mem_filter, plant, adj_plant_of_notMem S G hv]
    exact Iff.of_eq (congrArg (fun T : Finset (Fin n) => (5 / 8 : ℝ) * S.card < (T.card : ℝ))
      hFilter)
  let μ := binomialRandom (Fin n) halfCoin
  calc
    _ = μ.real (⋃ v ∈ outside, bad v) := by
      rw [(plantedCliqueModel n).conditionalLaw_eq_map, measureReal_def,
        PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete MeasurableSet.of_discrete,
        (plantedCliqueModel n).nullLaw_toMeasure, ← measureReal_def]
      exact congrArg μ.real hEvent
    _ ≤ ∑ v ∈ outside, μ.real (bad v) := measureReal_biUnion_finset_le outside bad
    _ ≤ ∑ _v ∈ outside, Real.exp (-(S.card : ℝ) / 32) := by
      refine Finset.sum_le_sum fun v hv => binomialRandom_outsideDegree_tail S hS ?_
      exact (Finset.mem_sdiff.mp hv).2
    _ = (outside.card : ℝ) * Real.exp (-(S.card : ℝ) / 32) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hCard : outside.card ≤ n := by simpa using outside.card_le_univ
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) (Real.exp_pos _).le

end

end SimpleGraph
