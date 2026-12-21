/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RandomGraphTriangleThreshold
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Combinatorics
open MeasureTheory Finset Filter unitInterval
open scoped Topology
open MathlibExt.Probability.Combinatorics.RandomSubset
open MathlibExt.Probability.Combinatorics.SecondMomentMethod
open MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Combinatorics.RandomGraphTriangleThreshold

/-- **Four-clique counts and pair overlaps in the independent-edge graph.**
Give every edge of an $n$-vertex graph probability $p_n$, independently. The expected
number of four-cliques is $\binom n4 p_n^6$. For two four-sets sharing $j$ vertices,
the probability that both are cliques is $p_n^{12-\binom j2}$, including identical sets.
If $n^2p_n^3\to0$, the expected count tends to zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.42(b), p. 323, which asks when the expected number of
four-cliques can stay nonnegligible. The exact first moment, overlap probabilities and the
vanishing bound under the equivalent smallness condition n²p³ tending to zero are proved here;
this is not a threshold theorem for colorability. -/
theorem sparse_four_clique_moments (p : ℕ → I) :
    let μ := fun n => randomSubsetLaw (fun _ : Pair n => p n)
    let A := fun n (T : {s : Finset (Fin n) // s.card = 4}) => containsEvent (pairsIn T.val)
    let E := fun n => ∫ ω, count (A n) ω ∂μ n
    (∀ n, E n = (n.choose 4 : ℝ) * (p n : ℝ) ^ 6) ∧
      (∀ n S T, (μ n).real (A n S ∩ A n T) =
        (p n : ℝ) ^ (12 - (S.val ∩ T.val).card.choose 2)) ∧
      (Tendsto (fun n : ℕ => (n : ℝ)^2 * (p n : ℝ)^3) atTop (nhds 0) →
        Tendsto E atTop (nhds 0)) := by
  classical
  intro μ A E
  have mean n : E n = (n.choose 4 : ℝ) * (p n : ℝ)^6 := by
    dsimp only [E]; unfold MathlibExt.Probability.Combinatorics.SecondMomentMethod.count
    rw [integral_finsetSum _ (fun t _ => (integrable_const (1 : ℝ)).indicator
      (measurableSet_containsEvent (pairsIn t.val)))]
    change (∑ t, ∫ ω, (A n t).indicator (fun _ => (1 : ℝ)) ω ∂μ n) = _
    calc _ = ∑ t, (μ n).real (A n t) := sum_congr rfl
               fun t _ => integral_indicator_one (measurableSet_containsEvent (pairsIn t.val))
         _ = _ := by
          dsimp only [A, μ]
          have six (t : {s : Finset (Fin n) // s.card = 4}) : (pairsIn t.val).card = 6 := by
            rw [card_pairsIn,t.property]; rfl
          simp only [randomSubsetLaw_real_containsEvent, prod_const, six, sum_const, card_univ,
            Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨mean, ?_, ?_⟩
  · intro n S T; dsimp only [μ,A]; rw [containsEvent_inter, randomSubsetLaw_real_containsEvent,
      prod_const]
    congr 1; have h := card_union_add_card_inter (pairsIn S.val) (pairsIn T.val)
    rw [pairsIn_inter, card_pairsIn, card_pairsIn, card_pairsIn, S.property, T.property] at h
    rw [show Nat.choose 4 2 = 6 by decide] at h; omega
  · intro small
    have hi n : E n ≤ ((n : ℝ)^2 * (p n : ℝ)^3)^2 := by
      rw [mean]; have le : (n.choose 4 : ℝ) ≤ (n : ℝ)^4 := by exact_mod_cast Nat.choose_le_pow n 4
      calc _ ≤ (n : ℝ)^4 * (p n : ℝ)^6 := by gcongr
           _ = _ := by ring
    apply squeeze_zero (fun n => by rw [mean]; positivity) hi
    simpa using small.pow 2

end MathlibExt.Combinatorics
