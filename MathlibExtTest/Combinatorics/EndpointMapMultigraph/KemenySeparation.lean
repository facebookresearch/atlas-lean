/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.EndpointMapMultigraph.KemenySeparation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin

open EndpointMapMultigraph EndpointMapMultigraph.OneSeparation Finset

private abbrev net {n k : ℕ} (a b : Fin k → Fin n) : FiniteMultigraph :=
  ⟨Fin n, Fin k, inferInstance, inferInstance, inferInstance, inferInstance, a, b⟩
private abbrev E := net (![0] : Fin 1 → Fin 2) ![1]
private abbrev P := net (![0, 0] : Fin 2 → Fin 3) ![1, 2]
private abbrev T := net (![0, 0, 1] : Fin 3 → Fin 3) ![1, 2, 2]
private abbrev Good (G : FiniteMultigraph) := (underlyingGraph G.end₁ G.end₂).Connected
private abbrev NoLoop (G : FiniteMultigraph) := ∀ e, G.end₁ e ≠ G.end₂ e
private lemma el : NoLoop E := by decide +kernel
private lemma pl : NoLoop P := by decide +kernel
private lemma tl : NoLoop T := by decide +kernel
private lemma ec : Good E := by
  apply (underlyingGraph E.end₁ E.end₂).connected_iff_exists_forall_reachable.mpr
  refine ⟨0, ?_⟩; intro x; fin_cases x
  · exact SimpleGraph.Reachable.refl _
  · exact (underlyingGraph_adj_of_ne _ _ (el 0)).reachable
private lemma pc : Good P := by
  apply (underlyingGraph P.end₁ P.end₂).connected_iff_exists_forall_reachable.mpr
  refine ⟨0, ?_⟩; intro x; fin_cases x
  · exact SimpleGraph.Reachable.refl _
  · exact (underlyingGraph_adj_of_ne _ _ (pl 0)).reachable
  · exact (underlyingGraph_adj_of_ne _ _ (pl 1)).reachable
private lemma tc : Good T := by
  apply (underlyingGraph T.end₁ T.end₂).connected_iff_exists_forall_reachable.mpr
  refine ⟨0, ?_⟩; intro x; fin_cases x
  · exact SimpleGraph.Reachable.refl _
  · exact (underlyingGraph_adj_of_ne _ _ (tl 0)).reachable
  · exact (underlyingGraph_adj_of_ne _ _ (tl 1)).reachable

private abbrev HE : Fin 2 → Fin 2 → ℝ := !![0, 1;1, 0]
private abbrev HP : Fin 3 → Fin 3 → ℝ := !![0, 1, 1;3, 0, 4;3, 4, 0]
private abbrev HT : Fin 3 → Fin 3 → ℝ := !![0, 2, 2;2, 0, 2;2, 2, 0]
private lemma eh (c : ℝ) (pos : 0 < c) (z : E.Vertex) :
    IsHittingTimeSolution E.end₁ E.end₂ (fun _ => c) (fun _ => pos) ec z (HE z) := by
  constructor
  · fin_cases z <;> rfl
  · intro x ne; fin_cases z <;> fin_cases x <;> first | exact (ne rfl).elim |
      simp [E, net, HE, neighbourSum, weightedDegree]
private lemma ph (z : P.Vertex) :
    IsHittingTimeSolution P.end₁ P.end₂ 1 (fun _ => zero_lt_one) pc z (HP z) := by
  constructor
  · fin_cases z <;> rfl
  · intro x ne; fin_cases z <;> fin_cases x <;> first | exact (ne rfl).elim |
      (simp only [neighbourSum, weightedDegree, P, net, Fin.sum_univ_two]; norm_num [HP])
private lemma th (z : T.Vertex) :
    IsHittingTimeSolution T.end₁ T.end₂ 1 (fun _ => zero_lt_one) tc z (HT z) := by
  constructor
  · fin_cases z <;> rfl
  · intro x ne; fin_cases z <;> fin_cases x <;> first | exact (ne rfl).elim |
      (simp only [neighbourSum, weightedDegree, T, net, Fin.sum_univ_three]; norm_num [HT])
private lemma ep : kemeny E 1 = 1 / 2 ∧ moment E 1 0 = 1 := by
  have m : 0 < ∑ _ : E.Edge, (1 : ℝ) := by norm_num [E, net]
  have k := random_target E (w := 1) (fun _ => zero_lt_one) el ec m 0 HE (eh 1 zero_lt_one)
  have mu := target_profile E 1 (fun _ => zero_lt_one) el ec m 0 HE (eh 1 zero_lt_one)
  dsimp only [weightedDegree, E, net] at k mu
  norm_num [Fin.sum_univ_two, Fin.sum_univ_three, HE] at k mu; constructor <;> linarith
private lemma pp : kemeny P 1 = 3 / 2 ∧ moment P 1 0 = 2 := by
  have m : 0 < ∑ _ : P.Edge, (1 : ℝ) := by norm_num [P, net]
  have k := random_target P (w := 1) (fun _ => zero_lt_one) pl pc m 0 HP ph
  have mu := target_profile P 1 (fun _ => zero_lt_one) pl pc m 0 HP ph
  dsimp only [weightedDegree, P, net] at k mu
  norm_num [Fin.sum_univ_two, Fin.sum_univ_three, HP] at k mu; constructor <;> linarith
private lemma tp : kemeny T 1 = 4 / 3 ∧ moment T 1 0 = 8 / 3 := by
  have m : 0 < ∑ _ : T.Edge, (1 : ℝ) := by norm_num [T, net]
  have k := random_target T (w := 1) (fun _ => zero_lt_one) tl tc m 0 HT th
  have mu := target_profile T 1 (fun _ => zero_lt_one) tl tc m 0 HT th
  dsimp only [weightedDegree, T, net] at k mu
  norm_num [Fin.sum_univ_two, Fin.sum_univ_three, HT] at k mu; constructor <;> linarith

-- Add the edge between the two leaves of the path summand, keeping the pendant edge.
-- K increases rather than decreases: the claw and the triangle-with-leaf differ by 1/24.
example : kemeny (glue E P 0 0) (Sum.elim 1 1) = 5 / 2 ∧
    kemeny (glue E T 0 0) (Sum.elim 1 1) = 61 / 24 := by
  rw [kemeny_glue E 1 P 0 0 1 (fun _ => zero_lt_one) (fun _ => zero_lt_one) el pl ec pc
        (by norm_num [E, P, T, net]) (by norm_num [E, P, T, net]),
      kemeny_glue E 1 T 0 0 1 (fun _ => zero_lt_one) (fun _ => zero_lt_one) el tl ec tc
        (by norm_num [E, P, T, net]) (by norm_num [E, P, T, net])]
  rw [ep.1, ep.2, pp.1, pp.2, tp.1, tp.2]; norm_num [E, P, T, net]

-- The resistance between the tips of two single edges in series with unequal conductances.
private lemma edgeR (c : ℝ) (pos : 0 < c) :
    effectiveResistance E.end₁ E.end₂ (fun _ => c) 1 0 = 1 / c := by
  have e := commute_time_identity E.end₁ E.end₂ (w := fun _ => c) (fun _ => pos) el ec
    (eh c pos 1) (eh c pos 0)
  have sum : ∑ _ : E.Edge, c = c := by simp [E, net]
  rw [sum] at e; apply (eq_div_iff pos.ne').mpr
  change 1 + 1 = _ at e; linarith
example : let K := glue E E 0 0
          effectiveResistance K.end₁ K.end₂ (Sum.elim (fun _ => 2) (fun _ => 3))
            (.inl 1) (includeRight E E 0 0 1) = 5 / 6 := by
  have e := resistance_glue E (fun _ => 2) E 0 0 (fun _ => 3) (fun _ => by norm_num)
    (fun _ => by norm_num) el el ec ec (.inl 1) (includeRight E E 0 0 1)
  change _ = effectiveResistance E.end₁ E.end₂ _ 1 0 + effectiveResistance E.end₁ E.end₂ _ 0 1 at e
  dsimp only
  rw [e, edgeR 2 (by norm_num)]
  have rev := commute_time_identity E.end₁ E.end₂ (w := fun _ => 3) (fun _ => by norm_num) el ec
    (eh 3 (by norm_num) 0) (eh 3 (by norm_num) 1)
  change 1 + 1 = _ at rev; norm_num [E, P, T, net] at rev ⊢; linarith

-- Moving the attachment from the centre to a leaf makes a path on four vertices.
example : kemeny (glue E P 0 1) (Sum.elim 1 1) = 19 / 6 := by
  have m : 0 < ∑ _ : P.Edge, (1 : ℝ) := by norm_num [P, net]
  have mu := target_profile P 1 (fun _ => zero_lt_one) pl pc m 1 HP ph
  rw [pp.1] at mu; dsimp only [weightedDegree, P, net] at mu
  norm_num [Fin.sum_univ_two, Fin.sum_univ_three, HP] at mu
  rw [kemeny_glue E 1 P 0 1 1 (fun _ => zero_lt_one) (fun _ => zero_lt_one) el pl ec pc
    (by norm_num [E, net]) m, ep.1, ep.2, pp.1, mu]; norm_num [E, P, net]

-- Evaluate the replacement identity itself: the scaled change in K is exactly 1/2.
example :
    (kemeny (glue E T 0 0) (Sum.elim 1 1) - kemeny (glue E P 0 0) (Sum.elim 1 1)) * 12 = 1 / 2 := by
  have e := replacement E 1 P 0 0 1 T 0 1 (fun _ => zero_lt_one) (fun _ => zero_lt_one)
    (fun _ => zero_lt_one) el pl tl ec pc tc (by norm_num [E, net])
    (by norm_num [P, net]) (by norm_num [T, net])
  dsimp only at e; rw [ep.1, ep.2, pp.1, pp.2, tp.1, tp.2] at e
  norm_num [E, P, T, net] at e ⊢; linarith

-- Two unequal conductances on the same unordered pair are two choices of edge, not a path.
private abbrev parallel := net (![0, 0] : Fin 2 → Fin 2) ![1, 1]
private abbrev weights : parallel.Edge → ℝ := ![2, 3]
private lemma parallel_loopless : NoLoop parallel := by decide +kernel
private lemma parallel_connected : Good parallel := by
  apply (underlyingGraph parallel.end₁ parallel.end₂).connected_iff_exists_forall_reachable.mpr
  refine ⟨0, ?_⟩; intro x; fin_cases x
  · exact SimpleGraph.Reachable.refl _
  · exact (underlyingGraph_adj_of_ne _ _ (parallel_loopless 0)).reachable

private lemma sum_parallel (f : parallel.Edge → ℝ) : ∑ e, f e = f 0 + f 1 := Fin.sum_univ_two f

example : effectiveResistance parallel.end₁ parallel.end₂ weights 0 1 = 1 / 5 ∧
    kemeny parallel weights = 1 / 2 := by
  have hp (e : parallel.Edge) : 0 < weights e := by fin_cases e <;> norm_num [weights]
  have hh (z : parallel.Vertex) : IsHittingTimeSolution parallel.end₁ parallel.end₂ weights hp
      parallel_connected z (HE z) := by
    constructor
    · fin_cases z <;> rfl
    · intro x ne; fin_cases z <;> fin_cases x <;> first | exact (ne rfl).elim |
        norm_num [weightedDegree, neighbourSum, sum_parallel, parallel, net, HE, weights]
  have hvol : 0 < ∑ e, weights e := by rw [sum_parallel]; norm_num [weights]
  have ct := commute_time_identity parallel.end₁ parallel.end₂ hp parallel_loopless
    parallel_connected (hh 0) (hh 1)
  have k := random_target parallel hp parallel_loopless parallel_connected hvol 0 HE hh
  rw [sum_parallel] at ct
  rw [show (∑ z : parallel.Vertex, _) = _ from sum_parallel _] at k
  norm_num [weightedDegree, sum_parallel, parallel, net, weights, HE] at ct k
  constructor <;> linarith
