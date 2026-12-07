/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ConnectedKSetLogRank
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Log-rank scores on a four-patient cohort

Four patients in order of survival time, the third one censored, and four genes: genes `0` and
`1` are mutated in the first patient only, gene `2` in the last two patients and gene `3` in the
second. The log-rank weights are `3/4, 5/12, -7/12, -7/12`, so `V({0}) = 3/4`,
`V({2}) = -7/6`, `V({3}) = 5/12` and `V({0, 2}) = -5/12`; `{0, 2, 3}` covers every patient and
scores `0`. Genes `0` and `1` mutate the same patient, so `V({0, 1}) = V({0})`, not
`V({0}) + V({1})`. The censoring factor is `f(c)² = 17/144`.

The decision problems are checked on encoded instances: the size `k = 0` (where the max `k`-set
problem accepts the empty set and the connected one accepts nothing), a size equal to the number
of genes, malformed instances, and an interaction graph with and without the edge that makes a
covering pair of genes connected. The degree condition of Theorem 2, some gene of degree at most
`C n^{1/γ}`, holds for a path with `C = 1`, and with `C = 0` through its isolated gene, and fails
for the complete graph on four genes with `C = 1`.
-/

public section

namespace DomainsTest.Biology.CancerGenomics.ConnectedKSetLogRank

open Domains.Biology.CancerGenomics.ConnectedKSetLogRank
open Finset MetaMathlibExt

/-! ## The log-rank statistic and the score -/

/-- Deaths are observed for patients `0`, `1` and `3`; patient `2` is censored. -/
def cens : Fin 4 → Bool := ![true, true, false, true]

/-- Row `g` lists the patients in which gene `g` is mutated. -/
def muts : Fin 4 → Fin 4 → Bool :=
  ![![true, false, false, false], ![true, false, false, false],
    ![false, false, true, true], ![false, true, false, false]]

theorem weight_zero : logRankWeight cens 0 = 3 / 4 := by
  norm_num [logRankWeight, Finset.sum_filter, Fin.sum_univ_four, cens]

theorem weight_one : logRankWeight cens 1 = 5 / 12 := by
  norm_num [logRankWeight, Finset.sum_filter, Fin.sum_univ_four, cens]

theorem weight_two : logRankWeight cens 2 = -7 / 12 := by
  norm_num [logRankWeight, Finset.sum_filter, Fin.sum_univ_four, cens]

theorem weight_three : logRankWeight cens 3 = -7 / 12 := by
  norm_num [logRankWeight, Finset.sum_filter, Fin.sum_univ_four, cens]

-- The weights sum to zero, as `sum_logRankWeight` says.
example : ∑ i, logRankWeight cens i = 0 := by
  rw [Fin.sum_univ_four, weight_zero, weight_one, weight_two, weight_three]
  norm_num

theorem cov_zero : coverage muts {0} = ![true, false, false, false] := by decide
theorem cov_one : coverage muts {1} = ![true, false, false, false] := by decide
theorem cov_zero_one : coverage muts {0, 1} = ![true, false, false, false] := by decide
theorem cov_two : coverage muts {2} = ![false, false, true, true] := by decide
theorem cov_three : coverage muts {3} = ![false, true, false, false] := by decide
theorem cov_zero_two : coverage muts {0, 2} = ![true, false, true, true] := by decide
theorem cov_cover : coverage muts {0, 2, 3} = ![true, true, true, true] := by decide

/-- `V` of a vector, from the weights. -/
theorem logRank_vec (a b d e : Bool) :
    logRank ![a, b, d, e] cens =
      a.toNat * (3 / 4) + b.toNat * (5 / 12) + d.toNat * (-7 / 12) + e.toNat * (-7 / 12) := by
  rw [logRank_eq_sum_mul_weight, Fin.sum_univ_four, weight_zero, weight_one, weight_two,
    weight_three]
  simp

theorem logRank_zero : logRank (coverage muts {0}) cens = 3 / 4 := by
  rw [cov_zero, logRank_vec]; norm_num

theorem logRank_one : logRank (coverage muts {1}) cens = 3 / 4 := by
  rw [cov_one, logRank_vec]; norm_num

theorem logRank_two : logRank (coverage muts {2}) cens = -7 / 6 := by
  rw [cov_two, logRank_vec]; norm_num

theorem logRank_three : logRank (coverage muts {3}) cens = 5 / 12 := by
  rw [cov_three, logRank_vec]; norm_num

-- Eq. (1) evaluated directly, term by term, agrees with the weights:
-- `1 · (1 - 1/4) + 1 · (0 - 0/3) + 0 + 1 · (0 - 0/1) = 3/4`.
example : logRank ![true, false, false, false] cens = 3 / 4 := by
  have hc : mutatedCount ![true, false, false, false] = 1 := by decide
  have h0 : mutatedBefore ![true, false, false, false] 0 = 0 := by decide
  have h1 : mutatedBefore ![true, false, false, false] 1 = 1 := by decide
  have h3 : mutatedBefore ![true, false, false, false] 3 = 1 := by decide
  simp only [logRank, Fin.sum_univ_four, hc, h0, h1, h3]
  norm_num [cens]

/-- Two genes mutated in the same patient: the union counts that patient once, so the
statistic of the pair is that of one gene, not the sum. -/
example : logRank (coverage muts {0, 1}) cens = logRank (coverage muts {0}) cens := by
  rw [cov_zero_one, cov_zero]

example : logRank (coverage muts {0, 1}) cens ≠
    logRank (coverage muts {0}) cens + logRank (coverage muts {1}) cens := by
  rw [cov_zero_one, logRank_vec, logRank_zero, logRank_one]
  norm_num

-- The inclusion-exclusion correction of `logRank_coverage_union` is the shared patient's weight.
example : logRank (coverage muts ({0} ∪ {1})) cens =
    logRank (coverage muts {0}) cens + logRank (coverage muts {1}) cens - 3 / 4 := by
  rw [logRank_coverage_union, cov_zero, cov_one, Fin.sum_univ_four, weight_zero]
  norm_num

/-- Genes `0` and `2` mutate disjoint sets of patients: the statistic is additive. -/
example : logRank (coverage muts {0, 2}) cens = -5 / 12 := by
  rw [cov_zero_two, logRank_vec]; norm_num

example : logRank (coverage muts {0, 2}) cens =
    logRank (coverage muts {0}) cens + logRank (coverage muts {2}) cens := by
  have := logRank_coverage_union_of_disjoint muts cens (S := {0}) (T := {2}) (by decide)
  simpa using this

/-- A gene set covering every patient has statistic and score `0`. -/
example : logRank (coverage muts {0, 2, 3}) cens = 0 := by
  rw [cov_cover, logRank_vec]; norm_num

example : score muts cens {0, 2, 3} = 0 :=
  score_eq_zero_of_mutatedCount_eq muts cens (by decide)

example : score muts cens ∅ = 0 := score_empty muts cens

/-- `w({0}) = (3/4) / √(1 · 3)`. -/
theorem score_zero : score muts cens {0} = 3 / 4 / √3 := by
  have h : mutatedCount (coverage muts {0}) = 1 := by decide
  rw [score, logRank_zero, h]
  norm_num

/-- `w({2}) = (-7/6) / √(2 · 2) = -7/12`. -/
theorem score_two : score muts cens {2} = -7 / 12 := by
  have h : mutatedCount (coverage muts {2}) = 2 := by decide
  rw [score, logRank_two, h]
  rw [show ((2 : ℕ) : ℝ) * ((4 : ℕ) - (2 : ℕ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- `w({3}) = (5/12) / √3`. -/
theorem score_three : score muts cens {3} = 5 / 12 / √3 := by
  have h : mutatedCount (coverage muts {3}) = 1 := by decide
  rw [score, logRank_three, h]
  norm_num

/-- `w({1}) = w({0})`: genes `0` and `1` mutate the same patient. -/
theorem score_one : score muts cens {1} = 3 / 4 / √3 := by
  have h : mutatedCount (coverage muts {1}) = 1 := by decide
  rw [score, logRank_one, h]
  norm_num

/-- Gene `0` is an optimal single gene, on its own and on the complete interaction graph. -/
theorem isMaxKSet_zero : IsMaxKSet muts cens 1 {0} := by
  refine ⟨rfl, fun T hT => ?_⟩
  obtain ⟨g, rfl⟩ := Finset.card_eq_one.1 hT
  have h3 : (0 : ℝ) < √3 := by positivity
  have hpos : (0 : ℝ) < 3 / 4 / √3 := by positivity
  rw [score_zero]
  fin_cases g
  · exact (score_zero).le
  · exact (score_one).le
  · change score muts cens {2} ≤ _
    rw [score_two]
    linarith
  · change score muts cens {3} ≤ _
    rw [score_three]
    exact div_le_div_of_nonneg_right (by norm_num) h3.le

example : IsMaxConnectedKSet ⊤ muts cens 1 {0} :=
  (isMaxConnectedKSet_top_iff muts cens one_pos _).2 isMaxKSet_zero

-- Gene `0` is the best single gene: it beats genes `2` and `3`.
example :
    score muts cens {2} < score muts cens {0} ∧ score muts cens {3} < score muts cens {0} := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [score_zero, score_two, score_three]
  refine ⟨?_, div_lt_div_of_pos_right (by norm_num) h3⟩
  have : (0 : ℝ) < 3 / 4 / √3 := by positivity
  linarith

/-! ## The null variance -/

theorem nullVarianceFactor_cens : nullVarianceFactor cens = 17 / 144 := by
  norm_num [nullVarianceFactor, Fin.sum_univ_four, cens]

-- `σ(x^{0}, c)² = 1 · 3 · 17/144 = 17/48`, the source's `m₀ m₁ / (m (m - 1)) · (3 - 19/12)`.
example : logRankStdDev (coverage muts {0}) cens ^ 2 = 17 / 48 := by
  have h : mutatedCount (coverage muts {0}) = 1 := by decide
  rw [logRankStdDev_sq, h, nullVarianceFactor_cens]
  norm_num

example : logRankStdDev (coverage muts {0}) cens = √(17 / 48) := by
  have h : mutatedCount (coverage muts {0}) = 1 := by decide
  rw [logRankStdDev_eq_sqrt, h]
  norm_num [Fin.sum_univ_four, cens]

-- With one patient the censoring factor is `0` by convention.
example : nullVarianceFactor (m := 1) ![true] = 0 := by
  simp [nullVarianceFactor]

/-! ## Connected gene sets -/

/-- The path `0 - 1 - 2` with gene `3` isolated, built as `ConnectedKSetInstance.graph` builds an
instance's interaction graph. -/
def path : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun u v => ((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2)]

theorem path_adj_zero_one : path.Adj 0 1 := by
  simp [path, SimpleGraph.fromRel_adj]

theorem path_adj_one_two : path.Adj 1 2 := by
  simp [path, SimpleGraph.fromRel_adj]

theorem not_path_adj_zero_two : ¬ path.Adj 0 2 := by
  simp [path, SimpleGraph.fromRel_adj]

example : (path.induce ((({0, 1} : Finset (Fin 4))) : Set (Fin 4))).Connected := by
  rw [Finset.coe_pair]
  exact SimpleGraph.induce_pair_connected_of_adj path_adj_zero_one

example : (path.induce ((({0, 1, 2} : Finset (Fin 4))) : Set (Fin 4))).Connected := by
  have h : ((({0, 1, 2} : Finset (Fin 4))) : Set (Fin 4)) = {0, 1} ∪ {1, 2} := by
    ext v; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_union]; tauto
  rw [h]
  exact SimpleGraph.induce_union_connected
    (SimpleGraph.induce_pair_connected_of_adj path_adj_zero_one).preconnected
    (SimpleGraph.induce_pair_connected_of_adj path_adj_one_two).preconnected ⟨1, by simp⟩

/-- Genes `0` and `2` are not adjacent, so `{0, 2}` does not induce a connected subgraph. -/
example : ¬ (path.induce ((({0, 2} : Finset (Fin 4))) : Set (Fin 4))).Connected := by
  intro h
  have hr := h.preconnected ⟨0, by simp⟩ ⟨2, by simp⟩
  obtain ⟨p⟩ := hr
  cases p with
  | cons hadj q =>
    rename_i w
    obtain ⟨w, hw⟩ := w
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact (path.induce _).irrefl hadj
    · exact not_path_adj_zero_two hadj

-- The empty set is never connected; on the complete graph every nonempty set is.
example : ¬ (path.induce ((∅ : Finset (Fin 4)) : Set (Fin 4))).Connected := by
  intro h
  obtain ⟨⟨v, hv⟩⟩ := h.nonempty
  simp at hv

example :
    ((⊤ : SimpleGraph (Fin 4)).induce ((({0, 3} : Finset (Fin 4))) : Set (Fin 4))).Connected :=
  (induce_top_connected_iff _).2 ⟨0, by simp⟩

/-! ## The decision problems -/

/-- The cohort above as a max `k`-set log-rank instance of size `k` and threshold `0`. -/
def kInst (k : ℕ) : KSetInstance :=
  ([true, true, false, true],
    [[true, false, false, false], [true, false, false, false],
      [false, false, true, true], [false, true, false, false]], k, (false, 0, 1))

theorem kInst_wellFormed (k : ℕ) : (kInst k).WellFormed := by
  refine ⟨?_, Nat.one_pos⟩
  simp [kInst]

theorem kInst_threshold (k : ℕ) : (kInst k).threshold = 0 := by
  simp [kInst, KSetInstance.threshold]

/-- With `k = 0` the empty set, of score `0`, is a solution of the max `k`-set problem. -/
example : maxKSetLogRankDec (BitstringEncoding.bitEncode (kInst 0)) = true := by
  rw [maxKSetLogRankDec_bitEncode]
  refine ⟨kInst_wellFormed 0, ∅, rfl, ?_⟩
  rw [kInst_threshold, score_empty]

/-- With `k = 0` the max connected `k`-set problem has no solution, even on the complete graph:
the empty set is not connected. So `maxConnectedKSetLogRankDec_completeEdges` needs `k ≥ 1`. -/
example : maxConnectedKSetLogRankDec
    (BitstringEncoding.bitEncode (completeEdges (kInst 0).numGenes, kInst 0)) = false := by
  rw [Bool.eq_false_iff, ne_eq, maxConnectedKSetLogRankDec_bitEncode]
  rintro ⟨-, S, hS, hconn, -⟩
  obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
  have : S = ∅ := Finset.card_eq_zero.1 hS
  simp [this] at hv

/-- With `k = 4`, the number of genes, the only candidate is the whole gene set, which covers
every patient and scores `0`: the instance is a yes-instance for the threshold `0` and a
no-instance for the threshold `1/2`. -/
example : maxKSetLogRankDec (BitstringEncoding.bitEncode (kInst 4)) = true := by
  rw [maxKSetLogRankDec_bitEncode]
  refine ⟨kInst_wellFormed 4, univ, by decide, ?_⟩
  rw [kInst_threshold, score_eq_zero_of_mutatedCount_eq _ _ (by decide)]

example : maxKSetLogRankDec (BitstringEncoding.bitEncode
    (([true, true, false, true],
      [[true, false, false, false], [true, false, false, false],
        [false, false, true, true], [false, true, false, false]], 4, (false, 1, 2)) :
      KSetInstance)) = false := by
  rw [Bool.eq_false_iff, ne_eq, maxKSetLogRankDec_bitEncode]
  rintro ⟨-, S, hS, hB⟩
  have hu : S = univ := Finset.eq_univ_of_card S (by rw [hS, Fintype.card_fin]; rfl)
  rw [hu, score_eq_zero_of_mutatedCount_eq _ _ (by decide)] at hB
  norm_num [KSetInstance.threshold] at hB

/-- A size larger than the number of genes has no solution. -/
example : maxKSetLogRankDec (BitstringEncoding.bitEncode (kInst 5)) = false := by
  rw [Bool.eq_false_iff, ne_eq, maxKSetLogRankDec_bitEncode]
  rintro ⟨-, S, hS, -⟩
  have := Finset.card_le_univ S
  rw [hS, Fintype.card_fin] at this
  exact absurd this (by decide)

/-- Malformed instances are rejected: a row shorter than the censoring list, or a threshold with
denominator `0`. -/
example : maxKSetLogRankDec (BitstringEncoding.bitEncode
    (([true, true], [[true]], 1, (false, 0, 1)) : KSetInstance)) = false := by
  rw [Bool.eq_false_iff, ne_eq, maxKSetLogRankDec_bitEncode]
  rintro ⟨⟨h, -⟩, -⟩
  simp at h

example : maxKSetLogRankDec (BitstringEncoding.bitEncode
    (([true, true], [[true, true]], 1, (false, 0, 0)) : KSetInstance)) = false := by
  rw [Bool.eq_false_iff, ne_eq, maxKSetLogRankDec_bitEncode]
  rintro ⟨⟨-, h⟩, -⟩
  exact absurd h (by decide)

/-- Two of three genes together cover all four patients. -/
def pairInst : KSetInstance :=
  ([true, true, false, true],
    [[true, true, false, false], [false, false, true, true], [false, false, false, false]], 2,
    (false, 0, 1))

/-- Gene `0` of `pairInst`. -/
def pairGene0 : Fin pairInst.numGenes := ⟨0, by decide⟩

/-- Gene `1` of `pairInst`. -/
def pairGene1 : Fin pairInst.numGenes := ⟨1, by decide⟩

theorem pairInst_card : ({pairGene0, pairGene1} : Finset _).card = pairInst.size := by
  rw [Finset.card_pair (by decide)]
  rfl

theorem pairInst_cover :
    mutatedCount (coverage pairInst.mutation {pairGene0, pairGene1}) = pairInst.numPatients := by
  decide

theorem pairInst_feasible : pairInst.Feasible := by
  refine ⟨{pairGene0, pairGene1}, pairInst_card, ?_⟩
  rw [score_eq_zero_of_mutatedCount_eq _ _ pairInst_cover]
  simp [pairInst, KSetInstance.threshold]

example : maxKSetLogRankDec (BitstringEncoding.bitEncode pairInst) = true :=
  (maxKSetLogRankDec_bitEncode _).2 ⟨⟨by simp [pairInst], by decide⟩, pairInst_feasible⟩

/-- `pairInst` with the single edge `0 - 1`. -/
abbrev pairEdgeInst : ConnectedKSetInstance := ([(0, 1)], pairInst)

theorem pairEdgeInst_wellFormed : pairEdgeInst.WellFormed :=
  ⟨⟨by simp [pairInst], by decide⟩, by decide, by decide⟩

/-- With the edge `0 - 1` the covering pair is connected. -/
theorem pairEdgeInst_feasible : pairEdgeInst.Feasible := by
  refine ⟨{pairGene0, pairGene1}, pairInst_card, ?_, ?_⟩
  · rw [Finset.coe_pair]
    exact SimpleGraph.induce_pair_connected_of_adj (by
      simp only [ConnectedKSetInstance.graph, SimpleGraph.fromRel_adj]
      decide)
  · rw [score_eq_zero_of_mutatedCount_eq _ _ pairInst_cover]
    simp [pairInst, KSetInstance.threshold]

example : maxConnectedKSetLogRankDec (BitstringEncoding.bitEncode pairEdgeInst) = true :=
  (maxConnectedKSetLogRankDec_bitEncode _).2 ⟨pairEdgeInst_wellFormed, pairEdgeInst_feasible⟩

/-- With no edges no pair of genes is connected: a no-instance, though the max `k`-set instance
is a yes-instance. -/
example : maxConnectedKSetLogRankDec (BitstringEncoding.bitEncode
    (([], pairInst) : ConnectedKSetInstance)) = false := by
  rw [Bool.eq_false_iff, ne_eq, maxConnectedKSetLogRankDec_bitEncode]
  rintro ⟨-, S, hS, hconn, -⟩
  have hbot : ConnectedKSetInstance.graph (([], pairInst) : ConnectedKSetInstance) = ⊥ := by
    ext u v
    simp [ConnectedKSetInstance.graph, SimpleGraph.fromRel_adj]
  rw [hbot, SimpleGraph.induce_bot, SimpleGraph.connected_bot_iff] at hconn
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by rw [hS]; decide)
  exact hab (congrArg Subtype.val
    (hconn.1.elim (⟨a, by simpa using ha⟩ : (S : Set _)) ⟨b, by simpa using hb⟩))

-- On the complete graph the two problems agree for `k ≥ 1`.
example : maxConnectedKSetLogRankDec
    (BitstringEncoding.bitEncode (completeEdges pairInst.numGenes, pairInst)) = true := by
  rw [maxConnectedKSetLogRankDec_completeEdges pairInst (by decide)]
  exact (maxKSetLogRankDec_bitEncode _).2 ⟨⟨by simp [pairInst], by decide⟩, pairInst_feasible⟩

/-! ## The degree condition of Theorem 2 -/

/-- In an instance's interaction graph the neighbours of a gene `v ≠ w` are the genes `w` that
share a listed pair with it, for any `Fintype` instance on the neighbour set. -/
theorem neighborFinset_eq (E : List (ℕ × ℕ)) (i : KSetInstance) (v : Fin i.numGenes)
    (hF : Fintype ((ConnectedKSetInstance.graph (E, i)).neighborSet v)) :
    @SimpleGraph.neighborFinset _ (ConnectedKSetInstance.graph (E, i)) v hF =
      univ.filter fun w => v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ E ∨ ((w : ℕ), (v : ℕ)) ∈ E) := by
  ext w
  rw [SimpleGraph.mem_neighborFinset]
  simp [ConnectedKSetInstance.graph, SimpleGraph.fromRel_adj]

theorem degree_eq (E : List (ℕ × ℕ)) (i : KSetInstance) (v : Fin i.numGenes)
    (hF : Fintype ((ConnectedKSetInstance.graph (E, i)).neighborSet v)) :
    @SimpleGraph.degree _ (ConnectedKSetInstance.graph (E, i)) v hF =
      (univ.filter fun w => v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ E ∨ ((w : ℕ), (v : ℕ)) ∈ E)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_eq]

theorem four_rpow_half : (4 : ℝ) ^ (1 / (2 : ℝ)) = 2 := by
  rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The path `0 - 1 - 2` on four genes, gene `3` isolated. -/
abbrev pathInst : ConnectedKSetInstance := ([(0, 1), (1, 2)], kInst 2)

/-- The complete graph on four genes. -/
abbrev denseInst : ConnectedKSetInstance := (completeEdges 4, kInst 2)

theorem kInst_numGenes : ((kInst 2).numGenes : ℝ) = 4 := by
  rw [show (kInst 2).numGenes = 4 from rfl]
  norm_num

/-- Gene `0` of the path has degree `1 ≤ 2 = 1 · 4^{1/2}`. -/
example : pathInst.HasVertexOfDegreeLe 2 1 := by
  refine ⟨⟨0, by decide⟩, ?_⟩
  have hc : (univ.filter fun w : Fin (kInst 2).numGenes => (⟨0, by decide⟩ : Fin _) ≠ w ∧
      ((((⟨0, by decide⟩ : Fin (kInst 2).numGenes) : ℕ), (w : ℕ)) ∈ [(0, 1), (1, 2)] ∨
        ((w : ℕ), ((⟨0, by decide⟩ : Fin (kInst 2).numGenes) : ℕ)) ∈ [(0, 1), (1, 2)])).card =
      1 := by
    decide
  rw [degree_eq, hc, kInst_numGenes, four_rpow_half, one_mul]
  norm_num

/-- With `C = 0` the condition holds for the path through its isolated gene `3`, of degree `0`:
it bounds the degree of one gene, not of every gene. -/
example (γ : ℝ) : pathInst.HasVertexOfDegreeLe γ 0 := by
  refine ⟨⟨3, by decide⟩, ?_⟩
  have hc : (univ.filter fun w : Fin (kInst 2).numGenes => (⟨3, by decide⟩ : Fin _) ≠ w ∧
      ((((⟨3, by decide⟩ : Fin (kInst 2).numGenes) : ℕ), (w : ℕ)) ∈ [(0, 1), (1, 2)] ∨
        ((w : ℕ), ((⟨3, by decide⟩ : Fin (kInst 2).numGenes) : ℕ)) ∈ [(0, 1), (1, 2)])).card =
      0 := by
    decide
  rw [degree_eq, hc, zero_mul]
  norm_num

/-- Every gene of the complete graph on four genes has degree `3 > 2 = 1 · 4^{1/2}`. -/
example : ¬ denseInst.HasVertexOfDegreeLe 2 1 := by
  rintro ⟨v, hv⟩
  have hc : ∀ v : Fin (kInst 2).numGenes, (univ.filter fun w => v ≠ w ∧
      (((v : ℕ), (w : ℕ)) ∈ completeEdges 4 ∨ ((w : ℕ), (v : ℕ)) ∈ completeEdges 4)).card =
      3 := by
    decide
  rw [degree_eq, hc, kInst_numGenes, four_rpow_half, one_mul] at hv
  norm_num at hv

/-- Gene `0` of `pairEdgeInst` has degree `1 ≤ 1 · 3^{1/γ}` for every `γ > 0`. -/
theorem pairEdgeInst_hasVertexOfDegreeLe {γ : ℝ} (hγ : 0 < γ) :
    pairEdgeInst.HasVertexOfDegreeLe γ 1 := by
  refine ⟨pairGene0, ?_⟩
  have h : ∀ v : Fin pairInst.numGenes,
      (univ.filter fun w => v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ [(0, 1)] ∨
        ((w : ℕ), (v : ℕ)) ∈ [(0, 1)])).card ≤ 1 := by decide
  rw [degree_eq _ _ pairGene0, one_mul]
  have h1 : (1 : ℝ) ≤ (pairInst.numGenes : ℝ) ^ (1 / γ) :=
    Real.one_le_rpow (by rw [show pairInst.numGenes = 3 from rfl]; norm_num) (by positivity)
  exact le_trans (by exact_mod_cast h pairGene0) h1

-- So it is a yes-instance of the restricted problem of Theorem 2 with `γ = 2` and `C = 1`.
example : maxConnectedKSetLogRankVertexDegreeDec 2 1
    (BitstringEncoding.bitEncode pairEdgeInst) = true :=
  (maxConnectedKSetLogRankVertexDegreeDec_bitEncode _ _ _).2
    ⟨pairEdgeInst_wellFormed, pairEdgeInst_hasVertexOfDegreeLe (by norm_num),
      pairEdgeInst_feasible⟩

end DomainsTest.Biology.CancerGenomics.ConnectedKSetLogRank

end
