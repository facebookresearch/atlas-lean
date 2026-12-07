/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import MathlibExt.Combinatorics.SimpleGraph.ListColoring

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# List chromatic number of almost all graphs (Erdős Problem 799)

This file defines the uniform proportion of graphs with a prescribed list-coloring bound
and the assertion that this proportion tends to one for every positive linear bound.
The proof bounds the probability of a clique of size `t = 4⌈log₂ n⌉ + 8` by `(1/2)^t`
(a union bound over the `n.choose t` vertex sets), and this tends to zero because `t`
tends to infinity.
A finite Ramsey bound then supplies independent sets of each fixed size in sufficiently
large vertex subsets. Greedy coloring uses colors that occur frequently in the lists;
double counting and Hall's theorem color the remaining vertices with distinct colors.
For each fixed independent-set size, the resulting bound is a linear term plus a
polynomial in the logarithm of the vertex count.

"Almost all graphs" is the uniform proportion over the graphs on `Fin n`. `χ_L(G) ≤ q` is
`MathlibExt`'s `SimpleGraph.IsListColorable G q`, and `χ_L(G) = o(n)` is: for every `ε > 0` the
proportion of graphs with `χ_L(G) ≤ ε n` tends to `1`.

Sources:
- T. F. Bloom, Erdős Problems, Problem #799, https://www.erdosproblems.com/799.
- N. Alon, Choice numbers of graphs: a probabilistic approach, Combin. Probab. Comput.
  1 (1992), 107–114, https://doi.org/10.1017/S0963548300000122.
- UnsolvedMath record UM-30007038 (`EP-799`), dataset ulamai/UnsolvedMath v1.8.0.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.RandomGraphListChromaticErdosProblem799Wanted

open Classical in
/-- The proportion of the graphs on `Fin n` (the uniform model `G(n, 1/2)`) whose list chromatic
number is at most `ε n`, i.e. that are `q`-list-colorable for some `q ≤ ε n`. -/
noncomputable def smallListChromaticProportion (ε : ℝ) (n : ℕ) : ℝ :=
  ((Finset.univ.filter fun G : SimpleGraph (Fin n) =>
      ∃ q : ℕ, (q : ℝ) ≤ ε * n ∧ G.IsListColorable q).card : ℝ) /
    Fintype.card (SimpleGraph (Fin n))

/-- Erdős Problem 799 (Erdős, Rubin, Taylor): `χ_L(G) = o(n)` for almost all graphs `G` on `n`
vertices: for every `ε > 0` the proportion of graphs with `χ_L(G) ≤ ε n` tends to `1`. -/
def listChromaticNumberSublinearAlmostAll : Prop :=
  ∀ ε : ℝ, 0 < ε → Filter.Tendsto (smallListChromaticProportion ε) Filter.atTop (nhds 1)

open Finset MeasureTheory unitInterval Filter

private lemma sparse_lists_matching {V C : Type*} [Fintype V] [DecidableEq C]
    (lists : V → Finset C) (m : ℕ) (hm : 0 < m)
    (hlists : ∀ v, m ≤ (lists v).card)
    (hfreq : ∀ c, (univ.filter fun v => c ∈ lists v).card ≤ m) :
    ∃ f : V → C, Function.Injective f ∧ ∀ v, f v ∈ lists v := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' lists).mp
  intro S
  have hcount : S.card * m ≤ (S.biUnion lists).card * m := by
    apply card_mul_le_card_mul (fun v c => c ∈ lists v)
    · intro v hv
      have heq : (S.biUnion lists).bipartiteAbove (fun v c => c ∈ lists v) v =
          lists v := by
        ext c
        simp only [mem_bipartiteAbove, and_iff_right_iff_imp]
        exact fun hc => mem_biUnion.mpr ⟨v, hv, hc⟩
      simpa only [heq] using hlists v
    · intro c _
      exact (card_le_card (filter_subset_filter _ (subset_univ S))).trans (hfreq c)
  exact Nat.le_of_mul_le_mul_right hcount hm

private lemma list_coloring_on {V C : Type*}
    (G : SimpleGraph V) (k m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (hindep : ∀ U : Finset V, m ≤ U.card →
      ∃ R : Finset V, R ⊆ U ∧ R.card = k ∧ G.IsIndepSet (R : Set V))
    (S : Finset V) (lists : V → Finset C)
    (hlists : ∀ v ∈ S, S.card / k + m ≤ (lists v).card) :
    ∃ f : S → C, (∀ v, f v ∈ lists v.1) ∧
      ∀ v w : S, G.Adj v.1 w.1 → f v ≠ f w := by
  classical
  induction hsize : S.card using Nat.strong_induction_on generalizing S lists with
  | ind n ih =>
    by_cases hlarge : ∃ c : C, m ≤ (S.filter fun v => c ∈ lists v).card
    · obtain ⟨c, hc⟩ := hlarge
      obtain ⟨R, hR, hcard, hI⟩ := hindep _ hc
      have hRS : R ⊆ S := hR.trans (filter_subset _ _)
      have hRmem : ∀ v ∈ R, c ∈ lists v := fun v hv => (mem_filter.mp (hR hv)).2
      have hRle : k ≤ S.card := hcard ▸ card_le_card hRS
      have hsd : (S \ R).card = S.card - k := by rw [card_sdiff_of_subset hRS, hcard]
      have hlt : (S \ R).card < n := by omega
      have hquot : (S \ R).card / k + 1 = S.card / k := by
        rw [hsd]
        have hd := Nat.add_div_right (S.card - k) hk
        simpa only [Nat.sub_add_cancel hRle] using hd.symm
      have hlists' : ∀ v ∈ S \ R,
          (S \ R).card / k + m ≤ ((lists v).erase c).card := by
        intro v hv
        have hvS := (mem_sdiff.mp hv).1
        have h := hlists v hvS
        have he : (lists v).card ≤ ((lists v).erase c).card + 1 := by
          rw [card_erase_eq_ite]
          split <;> omega
        omega
      obtain ⟨f, hf, hproper⟩ := ih _ hlt (S \ R) (fun v => (lists v).erase c) hlists' rfl
      let g (v : S) : C := if hv : v.1 ∈ R then c else
        f ⟨v.1, mem_sdiff.mpr ⟨v.2, hv⟩⟩
      refine ⟨g, ?_, ?_⟩
      · intro v
        by_cases hv : v.1 ∈ R
        · simpa only [g, dite_eq_left hv] using hRmem v.1 hv
        · simpa only [g, dite_eq_right hv] using
            (mem_erase.mp (hf ⟨v.1, mem_sdiff.mpr ⟨v.2, hv⟩⟩)).2
      · intro v w hadj
        by_cases hv : v.1 ∈ R <;> by_cases hw : w.1 ∈ R
        · exact False.elim (hI hv hw hadj.ne hadj)
        · simpa only [g, dite_eq_left hv, dite_eq_right hw] using
            (mem_erase.mp (hf ⟨w.1, mem_sdiff.mpr ⟨w.2, hw⟩⟩)).1.symm
        · simpa only [g, dite_eq_right hv, dite_eq_left hw] using
            (mem_erase.mp (hf ⟨v.1, mem_sdiff.mpr ⟨v.2, hv⟩⟩)).1
        · simpa only [g, dite_eq_right hv, dite_eq_right hw] using
            hproper ⟨v.1, mem_sdiff.mpr ⟨v.2, hv⟩⟩
              ⟨w.1, mem_sdiff.mpr ⟨w.2, hw⟩⟩ hadj
    · have hfreq (c : C) : (univ.filter fun v : S => c ∈ lists v.1).card ≤ m := by
        have hc : (S.filter fun v => c ∈ lists v).card < m :=
          not_le.mp (fun hh => hlarge ⟨c, hh⟩)
        apply le_trans _ hc.le
        apply card_le_card_of_injOn (fun v : S => v.1)
        · intro v hv
          exact mem_filter.mpr ⟨v.2, (mem_filter.mp hv).2⟩
        · intro v _ w _ h
          exact Subtype.ext h
      obtain ⟨f, hinj, hf⟩ := sparse_lists_matching (fun v : S => lists v.1) m hm
        (fun v => (Nat.le_add_left m (S.card / k)).trans (hlists v.1 v.2)) hfreq
      exact ⟨f, hf, fun v w h => fun heq => h.ne (congrArg Subtype.val (hinj heq))⟩

private lemma isListColorable_of_independent_sets {n k m : ℕ}
    (G : SimpleGraph (Fin n)) (hk : 0 < k) (hm : 0 < m)
    (hindep : ∀ U : Finset (Fin n), m ≤ U.card →
      ∃ R : Finset (Fin n), R ⊆ U ∧ R.card = k ∧ G.IsIndepSet (R : Set (Fin n))) :
    G.IsListColorable (n / k + m) := by
  classical
  intro C _ lists hlists
  obtain ⟨f, hf, hproper⟩ := list_coloring_on G k m hk hm hindep univ lists
    (by simpa using hlists)
  exact ⟨SimpleGraph.Coloring.mk (fun v => f ⟨v, mem_univ v⟩)
    (fun h => hproper _ _ h), fun v => hf ⟨v, mem_univ v⟩⟩

private lemma ramsey_choose {V : Type*} (G : SimpleGraph V) (a b : ℕ)
    (S : Finset V) (hS : (a + b).choose a ≤ S.card) :
    (∃ R : Finset V, R ⊆ S ∧ R.card = a + 1 ∧ G.IsIndepSet (R : Set V)) ∨
      ∃ R : Finset V, R ⊆ S ∧ R.card = b + 1 ∧ G.IsClique (R : Set V) := by
  classical
  induction a generalizing b S with
  | zero =>
    obtain ⟨v, hv⟩ := card_pos.mp (by simpa using hS : 0 < S.card)
    exact Or.inl ⟨{v}, by simpa, by simp, by simp [SimpleGraph.IsIndepSet]⟩
  | succ a ih =>
    induction b generalizing S with
    | zero =>
      obtain ⟨v, hv⟩ := card_pos.mp (by simpa using hS : 0 < S.card)
      exact Or.inr ⟨{v}, by simpa, by simp, by simp [SimpleGraph.IsClique]⟩
    | succ b jh =>
      have hpos : 0 < S.card := lt_of_lt_of_le (Nat.choose_pos (by omega)) hS
      obtain ⟨v, hv⟩ := card_pos.mp hpos
      let A := (S.erase v).filter (G.Adj v)
      let B := (S.erase v).filter (fun w => ¬ G.Adj v w)
      have hAB : A.card + B.card + 1 = S.card := by
        dsimp only [A, B]
        rw [card_filter_add_card_filter_not, card_erase_add_one hv]
      have hchoose : (a + b + 1).choose a + (a + b + 1).choose (a + 1) ≤ S.card := by
        have heq : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
        rw [heq, Nat.choose_succ_succ] at hS
        exact hS
      have hAS : A ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
      have hBS : B ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
      by_cases hB : (a + b + 1).choose a ≤ B.card
      · rcases ih (b + 1) B (by simpa [Nat.add_assoc] using hB) with hR | hR
        · obtain ⟨R, hR, hcard, hI⟩ := hR
          have hvR : v ∉ R := fun hh => (mem_erase.mp (mem_filter.mp (hR hh)).1).1 rfl
          refine Or.inl ⟨insert v R, insert_subset hv (hR.trans hBS), ?_, ?_⟩
          · rw [card_insert_of_notMem hvR, hcard]
          · rw [coe_insert]
            intro x hx y hy hxy
            rcases Set.mem_insert_iff.mp hx with rfl | hxR
            · rcases Set.mem_insert_iff.mp hy with rfl | hyR
              · exact False.elim (hxy rfl)
              · exact (mem_filter.mp (hR hyR)).2
            · rcases Set.mem_insert_iff.mp hy with rfl | hyR
              · exact fun hadj => (mem_filter.mp (hR hxR)).2 hadj.symm
              · exact hI hxR hyR hxy
        · obtain ⟨R, hR, hcard, hC⟩ := hR
          exact Or.inr ⟨R, hR.trans hBS, hcard, hC⟩
      · have hA : (a + b + 1).choose (a + 1) ≤ A.card := by omega
        rcases jh A (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hA)
          with hR | hR
        · obtain ⟨R, hR, hcard, hI⟩ := hR
          exact Or.inl ⟨R, hR.trans hAS, hcard, hI⟩
        · obtain ⟨R, hR, hcard, hC⟩ := hR
          have hvR : v ∉ R := fun hh => (mem_erase.mp (mem_filter.mp (hR hh)).1).1 rfl
          refine Or.inr ⟨insert v R, insert_subset hv (hR.trans hAS), ?_, ?_⟩
          · rw [card_insert_of_notMem hvR, hcard]
          · rw [coe_insert]
            exact hC.insert (fun w hw _ => (mem_filter.mp (hR hw)).2)

private instance (n : ℕ) : MeasurableSingletonClass (SimpleGraph (Fin n)) := by
  constructor
  intro G
  have h := (measurableSet_singleton G.edgeSet).preimage SimpleGraph.measurable_edgeSet
  convert h using 1
  ext H
  simp only [Set.mem_preimage, Set.mem_singleton_iff, SimpleGraph.edgeSet_inj]

private noncomputable def graphLaw (n : ℕ) : Measure (SimpleGraph (Fin n)) :=
  SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num, by norm_num⟩

private instance (n : ℕ) : IsProbabilityMeasure (graphLaw n) := by
  unfold graphLaw
  infer_instance

private lemma graphLaw_singleton {n : ℕ} (G : SimpleGraph (Fin n)) :
    (graphLaw n).real {G} = (1 / 2 : ℝ) ^ (n.choose 2) := by
  classical
  have hE : G.edgeSet.ncard ≤ n.choose 2 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    simpa using (SimpleGraph.card_edgeFinset_le_card_choose_two (G := G))
  simp only [graphLaw, measureReal_def, SimpleGraph.binomialRandom_singleton,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]
  norm_num [unitInterval.toNNReal, unitInterval.symm]
  rw [← pow_add, Nat.add_sub_of_le hE]
  rfl

private lemma graphLaw_finset {n : ℕ} (S : Finset (SimpleGraph (Fin n))) :
    (graphLaw n).real (S : Set (SimpleGraph (Fin n))) =
      (S.card : ℝ) * (1 / 2 : ℝ) ^ (n.choose 2) := by
  classical
  have heq : (S : Set (SimpleGraph (Fin n))) = ⋃ G ∈ S, ({G} : Set _) := by
    ext G
    simp
  rw [heq, measureReal_biUnion_finset (by simp) (by simp)]
  simp_rw [graphLaw_singleton]
  simp

open scoped Classical in
private lemma graphLaw_proportion {n : ℕ} (P : SimpleGraph (Fin n) → Prop) :
    (graphLaw n).real {G | P G} =
      ((univ.filter P).card : ℝ) / Fintype.card (SimpleGraph (Fin n)) := by
  classical
  have htotal : (Fintype.card (SimpleGraph (Fin n)) : ℝ) *
      (1 / 2 : ℝ) ^ (n.choose 2) = 1 := by
    simpa using (graphLaw_finset (n := n) univ).symm
  have heq : {G | P G} = (univ.filter P : Finset _) := by ext G; simp
  rw [heq, graphLaw_finset]
  have hcard : (Fintype.card (SimpleGraph (Fin n)) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr Fintype.card_pos).ne'
  apply (eq_div_iff hcard).mpr
  rw [mul_assoc, mul_comm ((1 / 2 : ℝ) ^ _), htotal, mul_one]

private lemma graphLaw_edge_event {n : ℕ} (s : Finset (Sym2 (Fin n)))
    (hs : ∀ e ∈ s, ¬ e.IsDiag) :
    (graphLaw n).real {G | ∀ e ∈ s, e ∈ G.edgeSet} = (1 / 2 : ℝ) ^ s.card := by
  classical
  rw [measureReal_def, graphLaw, SimpleGraph.binomialRandom_eq_map, Measure.map_apply
    SimpleGraph.measurable_fromEdgeSet (Set.toFinite _).measurableSet]
  simp only [Set.preimage_ofPred_eq, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
    Sym2.mem_diagSet]
  have heq : {t : Set (Sym2 (Fin n)) | ∀ e ∈ s, e ∈ t ∧ ¬ e.IsDiag} =
      {t | ∀ e ∈ s, e ∈ t} := by
    ext t
    exact ⟨fun h e he => (h e he).1, fun h e he => ⟨h e he, hs e he⟩⟩
  rw [heq, ProbabilityTheory.setBernoulli_apply']
  have hc : (fun p : Sym2 (Fin n) → Prop => {i | p i}) ⁻¹'
      {t | ∀ e ∈ s, e ∈ t} =
      cylinder s ({fun _ => True} : Set (s → Prop)) := by
    ext p
    simp [cylinder, funext_iff]
  rw [hc, Measure.infinitePi_cylinder _ (measurableSet_singleton _)]
  norm_num [Measure.pi_singleton, ProbabilityTheory.bernoulliMeasure_def, hs,
    unitInterval.coe_toNNReal]

open scoped Classical in
private noncomputable def cliqueEdges {n : ℕ} (U : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset.filter (fun e => e.toFinset ⊆ U)

private lemma card_cliqueEdges {n : ℕ} (U : Finset (Fin n)) :
    (cliqueEdges U).card = U.card.choose 2 := by
  classical
  rw [cliqueEdges, SimpleGraph.card_filter_edgeFinset_toFinset_subset]
  have htop : (⊤ : SimpleGraph (Fin n)).induce (U : Set (Fin n)) = ⊤ :=
    SimpleGraph.induce_eq_top.mpr (SimpleGraph.IsClique.top _)
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, htop,
    Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  change (Fintype.card U).choose 2 = U.card.choose 2
  rw [Fintype.card_coe]

private lemma clique_probability_le {n : ℕ} (U : Finset (Fin n)) :
    (graphLaw n).real {G | G.IsClique (U : Set (Fin n))} ≤
      (1 / 2 : ℝ) ^ (U.card.choose 2) := by
  classical
  have hsub : {G : SimpleGraph (Fin n) | G.IsClique (U : Set (Fin n))} ⊆
      {G | ∀ e ∈ cliqueEdges U, e ∈ G.edgeSet} := by
    intro G hG e he
    revert he
    refine Sym2.ind (fun v w he => ?_) e
    simp only [cliqueEdges, mem_filter, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
    exact hG (he.2 (by simp)) (he.2 (by simp)) he.1
  have hs : ∀ e ∈ cliqueEdges U, ¬ e.IsDiag := by
    intro e he
    apply SimpleGraph.not_isDiag_of_mem_edgeSet (⊤ : SimpleGraph (Fin n))
    simpa only [SimpleGraph.mem_edgeFinset] using (mem_filter.mp he).1
  have he : (graphLaw n).real {G | ∀ e ∈ cliqueEdges U, e ∈ G.edgeSet} =
      (1 / 2 : ℝ) ^ (U.card.choose 2) := by
    rw [graphLaw_edge_event _ hs, card_cliqueEdges]
  exact (measureReal_mono hsub).trans_eq he

private lemma clique_union_bound (n t : ℕ) :
    (graphLaw n).real {G | ∃ U : Finset (Fin n), U.card = t ∧ G.IsClique (U : Set (Fin n))} ≤
      (n.choose t : ℝ) * (1 / 2 : ℝ) ^ (t.choose 2) := by
  classical
  let sets := (univ : Finset (Fin n)).powersetCard t
  have heq : {G : SimpleGraph (Fin n) | ∃ U : Finset (Fin n),
      U.card = t ∧ G.IsClique (U : Set (Fin n))} =
      ⋃ U ∈ sets, {G | G.IsClique (U : Set (Fin n))} := by
    ext G
    simp [sets, mem_powersetCard]
  rw [heq]
  calc
    _ ≤ ∑ U ∈ sets, (graphLaw n).real {G | G.IsClique (U : Set (Fin n))} :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _U ∈ sets, (1 / 2 : ℝ) ^ (t.choose 2) := by
      apply sum_le_sum
      intro U hU
      simpa only [(mem_powersetCard.mp hU).2] using clique_probability_le U
    _ = _ := by simp [sets]

private noncomputable def cliqueSize (n : ℕ) : ℕ := 4 * ⌈Real.logb 2 n⌉₊ + 8

private lemma clique_count_small {n : ℕ} (hn : 1 ≤ n) :
    (n.choose (cliqueSize n) : ℝ) * (1 / 2 : ℝ) ^ ((cliqueSize n).choose 2) ≤
      (1 / 2 : ℝ) ^ (cliqueSize n) := by
  let L := ⌈Real.logb 2 n⌉₊
  let t := cliqueSize n
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnPow : (n : ℝ) ≤ (2 : ℝ) ^ L := by
    rw [← Real.rpow_natCast]
    calc
      _ = (2 : ℝ) ^ Real.logb 2 n :=
        (Real.rpow_logb (by norm_num) (by norm_num) hn0).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  have hExp : L * t + t ≤ t.choose 2 := by
    rw [Nat.choose_two_right]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    have ht : t = 4 * L + 8 := rfl
    have hpred : t - 1 = 4 * L + 7 := by omega
    rw [hpred, ht]
    nlinarith
  have hchoose0 : (n.choose t : ℝ) ≤ (n : ℝ) ^ t := by exact_mod_cast Nat.choose_le_pow n t
  have hchoose : (n.choose t : ℝ) ≤ ((2 : ℝ) ^ L) ^ t :=
    hchoose0.trans (pow_le_pow_left₀ (by positivity) hnPow t)
  have hhalf : (1 / 2 : ℝ) ^ (t.choose 2) ≤ (1 / 2 : ℝ) ^ (L * t + t) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hExp
  change (n.choose t : ℝ) * (1 / 2 : ℝ) ^ (t.choose 2) ≤ (1 / 2 : ℝ) ^ t
  calc
    _ ≤ ((2 : ℝ) ^ L) ^ t * (1 / 2 : ℝ) ^ (L * t + t) :=
      mul_le_mul hchoose hhalf (by positivity) (by positivity)
    _ = _ := by
      rw [← pow_mul, pow_add, ← mul_assoc, ← mul_pow]
      norm_num

private lemma cliqueSize_tendsto : Tendsto cliqueSize atTop atTop := by
  have hL := tendsto_nat_ceil_atTop.comp
    ((Real.tendsto_logb_atTop (by norm_num : 1 < (2 : ℝ))).comp
      tendsto_natCast_atTop_atTop)
  apply tendsto_atTop_mono (fun n => ?_) hL
  change ⌈Real.logb 2 (n : ℝ)⌉₊ ≤ 4 * ⌈Real.logb 2 (n : ℝ)⌉₊ + 8
  omega

private lemma cliqueSize_tail :
    Tendsto (fun n => (1 / 2 : ℝ) ^ cliqueSize n) atTop (nhds 0) :=
  (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).comp
    cliqueSize_tendsto

private lemma remainder_small (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((k + cliqueSize n : ℕ) : ℝ) ^ k ≤ δ * n := by
  let C : ℝ := k + 12 + 4 / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsmall := ((Real.isLittleO_pow_log_id_atTop (n := k)).const_mul_left (C ^ k)).def hδ
  have hlog := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall,
    tendsto_natCast_atTop_atTop.eventually hlog, eventually_ge_atTop 1] with n hn hnlog hn1
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn : 0 ≤ Real.log n := by linarith
  have hceil : (⌈Real.logb 2 n⌉₊ : ℝ) ≤ Real.logb 2 n + 1 :=
    (Nat.ceil_lt_add_one (by exact div_nonneg hlogn hlog2.le)).le
  have hbound : ((k + cliqueSize n : ℕ) : ℝ) ≤ C * Real.log n := by
    dsimp only [cliqueSize]
    push_cast
    have h := mul_le_mul_of_nonneg_left hnlog (by positivity : 0 ≤ (k : ℝ) + 12)
    dsimp [C]
    simp only [Real.logb, div_eq_mul_inv] at hceil ⊢
    nlinarith
  have hpow := pow_le_pow_left₀ (by positivity) hbound k
  rw [mul_pow] at hpow
  have hn' : C ^ k * Real.log n ^ k ≤ δ * n := by
    simpa [Real.norm_eq_abs, abs_of_nonneg, hC, hlogn, hn0.le] using hn
  exact hpow.trans hn'

private lemma isListColorable_of_no_clique {n k t : ℕ} (G : SimpleGraph (Fin n))
    (hk : 0 < k) (ht : 0 < t)
    (hnot : ∀ R : Finset (Fin n), R.card = t → ¬ G.IsClique (R : Set (Fin n))) :
    G.IsListColorable (n / k + (k + t) ^ k) := by
  classical
  have hchoose : (k - 1 + (t - 1)).choose (k - 1) ≤ (k + t) ^ k := calc
    _ ≤ (k - 1 + (t - 1)) ^ (k - 1) := Nat.choose_le_pow _ _
    _ ≤ (k + t) ^ (k - 1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_le_pow_right (by omega : 0 < k + t) (by omega)
  apply isListColorable_of_independent_sets G hk (pow_pos (by omega) _)
  intro U hU
  rcases ramsey_choose G (k - 1) (t - 1) U (hchoose.trans hU) with hR | hR
  · simpa only [Nat.sub_add_cancel hk] using hR
  · obtain ⟨R, _, hcard, hC⟩ := hR
    exact False.elim (hnot R (by omega) hC)

/--
Resolved true: Alon proved `χ_L(G) ≪ (log log n / log n) n` almost surely for `G(n, 1/2)`, and Alon,
Krivelevich and Sudakov sharpened this to `χ_L(G) ≍ n / log n`; erdosproblems.com/799 lists the
problem as proved. Source: T. F. Bloom, Erdős Problems, Problem #799,
https://www.erdosproblems.com/799 (status PROVED); resolution: N. Alon, Choice numbers of graphs: a
probabilistic approach, Combin. Probab. Comput. 1 (1992), 107-114, χ_L(G(n, 1/2)) ≪ (log log n / log
n) n almost surely (erdosproblems.com/799), https://doi.org/10.1017/S0963548300000122.
-/
public theorem listChromaticNumberSublinearAlmostAll_holds :
    listChromaticNumberSublinearAlmostAll := by
  classical
  intro ε hε
  let k := ⌈2 / ε⌉₊ + 1
  have hk : 0 < k := Nat.succ_pos _
  have hεk : 2 ≤ ε * k := by
    have h := Nat.le_ceil (2 / ε)
    have hmul := mul_le_mul_of_nonneg_left h hε.le
    rw [mul_div_cancel₀ 2 hε.ne'] at hmul
    dsimp [k]
    push_cast
    linarith
  have hupper (n : ℕ) : smallListChromaticProportion ε n ≤ 1 := by
    rw [smallListChromaticProportion, ← graphLaw_proportion]
    exact (measureReal_mono (μ := graphLaw n) (Set.subset_univ _)).trans_eq probReal_univ
  have hlower : ∀ᶠ n : ℕ in atTop,
      1 - (1 / 2 : ℝ) ^ cliqueSize n ≤ smallListChromaticProportion ε n := by
    filter_upwards [remainder_small k (by linarith : 0 < ε / 2), eventually_ge_atTop 1]
      with n hn hn1
    have hq : ((n / k + (k + cliqueSize n) ^ k : ℕ) : ℝ) ≤ ε * n := by
      have hdiv : ((n / k : ℕ) : ℝ) * (k : ℝ) ≤ n := by
        exact_mod_cast Nat.div_mul_le_self n k
      have hmul := mul_le_mul_of_nonneg_left hεk
        (Nat.cast_nonneg (n / k) : (0 : ℝ) ≤ ((n / k : ℕ) : ℝ))
      have hdivε := mul_le_mul_of_nonneg_left hdiv hε.le
      push_cast at hn ⊢
      nlinarith
    let P (G : SimpleGraph (Fin n)) := ∃ q : ℕ, (q : ℝ) ≤ ε * n ∧ G.IsListColorable q
    let B := {G : SimpleGraph (Fin n) | ∃ U : Finset (Fin n),
      U.card = cliqueSize n ∧ G.IsClique (U : Set (Fin n))}
    have hsub : {G | P G}ᶜ ⊆ B := by
      intro G hG
      by_contra hB
      apply hG
      refine ⟨n / k + (k + cliqueSize n) ^ k, hq, ?_⟩
      apply isListColorable_of_no_clique G hk (by dsimp [cliqueSize]; omega)
      intro R hR hC
      exact hB ⟨R, hR, hC⟩
    have hbad : (graphLaw n).real {G | P G}ᶜ ≤ (1 / 2 : ℝ) ^ cliqueSize n :=
      (measureReal_mono hsub).trans
        ((clique_union_bound n (cliqueSize n)).trans (clique_count_small hn1))
    rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ,
      graphLaw_proportion] at hbad
    change 1 - smallListChromaticProportion ε n ≤ (1 / 2 : ℝ) ^ cliqueSize n at hbad
    linarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub cliqueSize_tail) tendsto_const_nhds
    hlower (Filter.Eventually.of_forall hupper)

end MathlibExt.GraphTheory.RandomGraphListChromaticErdosProblem799Wanted
