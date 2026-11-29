/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.PlantedCliqueData
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.NormNum

/-!
# Planted clique model, search and detection problems

The graph law plants a fixed vertex set in Mathlib's binomial random graph. An arbitrary
prior on sets of a fixed size gives the hidden set for search and the alternative for detection.

## References

* Noga Alon, Michael Krivelevich and Benny Sudakov, *Finding a large hidden clique in a random
  graph*, Random Structures & Algorithms 13(3–4), 1998, Section 1 (model and recovery) and
  Section 2.1 (ordinary adjacency matrix), <https://www.math.tau.ac.il/~nogaa/PDFS/clique3.pdf>.
  The signed matrices, deterministic perturbation bound and detection experiment here use the
  conventions of the planted-clique model page.
-/

open MeasureTheory unitInterval
open scoped ENNReal Matrix.Norms.L2Operator

namespace SimpleGraph

variable {n : ℕ}

private noncomputable def fairCoin : I := ⟨1 / 2, by norm_num, by norm_num⟩

private local instance : MeasurableSingletonClass (SimpleGraph (Fin n)) where
  measurableSet_singleton G := by
    have h : edgeSet ⁻¹' {G.edgeSet} = {G} := by
      ext H
      simp [edgeSet_injective.eq_iff]
    rw [← h]
    exact measurable_edgeSet (measurableSet_singleton G.edgeSet)

private noncomputable def null (n : ℕ) : PMF (SimpleGraph (Fin n)) :=
  (binomialRandom (Fin n) fairCoin).toPMF

private def plant (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  G ⊔ (⊤ : SimpleGraph (S : Set (Fin n))).spanningCoe

private lemma plant_adj (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) (i j : Fin n) :
    (plant S G).Adj i j ↔ G.Adj i j ∨ (i ∈ S ∧ j ∈ S ∧ i ≠ j) := by
  rw [plant, sup_adj, map_adj']
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨hne, u, v, -, rfl, rfl⟩
    exact ⟨u.2, v.2, hne⟩
  · rintro ⟨hi, hj, hne⟩
    exact ⟨hne, ⟨i, hi⟩, ⟨j, hj⟩, (top_adj ..).2 (fun h => hne (congrArg Subtype.val h)), rfl, rfl⟩

private noncomputable def signedAdj (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  open scoped Classical in G.adjMatrix ℝ - Gᶜ.adjMatrix ℝ

open scoped Classical in
private lemma signedAdj_apply (G : SimpleGraph (Fin n)) (i j : Fin n) :
    signedAdj G i j = if i = j then 0 else if G.Adj i j then 1 else -1 := by
  by_cases h : i = j
  · subst j
    simp [signedAdj]
  · by_cases ha : G.Adj i j <;> simp [signedAdj, adjMatrix_apply, compl_adj, h, ha]

private noncomputable def noise (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i ∈ S ∧ j ∈ S then 0 else signedAdj G i j

private lemma decompose (S : Finset (Fin n)) (G : SimpleGraph (Fin n))
    (hS : G.IsNClique S.card S) :
    let v := (S : Set (Fin n)).indicator fun _ => (1 : ℝ)
    signedAdj G = Matrix.vecMulVec v v - Matrix.diagonal v + noise S G := by
  dsimp only
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S <;>
      simp [noise, signedAdj_apply, Matrix.vecMulVec_apply, hi]
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · have ha := hS.1 hi hj hij
      simp [noise, signedAdj_apply, Matrix.vecMulVec_apply, hi, hj, hij, ha]
    all_goals simp [noise, Matrix.vecMulVec_apply, hi, hj, hij]

private lemma perturbation (S : Finset (Fin n)) (G : SimpleGraph (Fin n))
    (hS : G.IsNClique S.card S) :
    let v := (S : Set (Fin n)).indicator fun _ => (1 : ℝ)
    ‖signedAdj G - Matrix.vecMulVec v v‖ ≤ ‖noise S G‖ + 1 := by
  let v := (S : Set (Fin n)).indicator fun _ => (1 : ℝ)
  change ‖signedAdj G - Matrix.vecMulVec v v‖ ≤ _
  have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    by_cases hi : i ∈ S <;> simp [v, hi]
  have h : signedAdj G - Matrix.vecMulVec v v = noise S G - Matrix.diagonal v := by
    have hd : signedAdj G = Matrix.vecMulVec v v - Matrix.diagonal v + noise S G := decompose S G hS
    rw [hd]
    abel
  calc
    _ = ‖noise S G - Matrix.diagonal v‖ := congrArg norm h
    _ ≤ ‖noise S G‖ + ‖Matrix.diagonal v‖ := norm_sub_le _ _
    _ ≤ ‖noise S G‖ + 1 := by rw [Matrix.l2_opNorm_diagonal]; exact add_le_add_right hv _

public section

/-- **Planted clique model, search and detection problems.** For $n \ge 1$ and any fixed
$S \subseteq \mathrm{Fin}(n)$, draw a graph from $G(n,1/2)$ and add every edge between distinct
vertices of $S$. All other unordered pairs retain their independent fair-coin edges. The real
signed adjacency matrix $M$ has zero diagonal and entries $+1$ on edges and $-1$ on nonedges
elsewhere. The symmetric noise matrix $W$ masks $S \times S$ to zero and keeps the other
entries of $M$. Whenever $S$ is a clique, $M = vv^\top - \operatorname{diag}(v) + W$ and
$\|M - vv^\top\|_{\mathrm{op}} \le \|W\|_{\mathrm{op}} + 1$ for its indicator $v$, in the
Euclidean operator norm.

For any prior on $k$-sets (including the uniform prior), draw $S$ from the prior, then the
graph conditional on $S$. Search succeeds exactly when its output equals $S$. Detection
compares the resulting graph marginal with $G(n,1/2)$ and records the false-positive and
false-negative probabilities, in that order, with `true` meaning planted. The search rule and
detection test see only the graph, with $k$ fixed; they may randomize via their output PMFs.
The empty planted set forces no edges, and the full set forces the complete graph.

Source for the random graph and recovery setup: Noga Alon, Michael Krivelevich and Benny Sudakov,
*Finding a large hidden clique in a random graph*, Section 1. -/
noncomputable def plantedCliqueModel (n : ℕ) (_hn : 0 < n) : PlantedCliqueData n where
  nullLaw := null n
  conditionalLaw S := (null n).map (plant S)
  signedAdj := signedAdj
  noise := noise
  alternativeLaw prior := prior.bind fun S => (null n).map (plant S.1)
  searchSuccess prior rule := (prior.bind fun S =>
    (((null n).map (plant S.1)).bind rule).map fun T => T == S.1) true
  detectionErrors prior test :=
    (((null n).bind test) true,
      ((prior.bind fun S => (null n).map (plant S.1)).bind test) false)
  signedAdj_decomposition := decompose
  norm_signedAdj_sub_le := perturbation

/-- **Planted graph mass.** The conditional law assigns to a graph $H$ the null probability of
background graphs $G$ whose adjacency, after adding precisely the previously missing edges
between distinct vertices of $S$, is the adjacency of $H$. -/
lemma plantedCliqueModel_conditionalLaw_apply (hn : 0 < n) (S : Finset (Fin n))
    (H : SimpleGraph (Fin n)) :
    (plantedCliqueModel n hn).conditionalLaw S H = (plantedCliqueModel n hn).nullLaw.toOuterMeasure
      {G | ∀ i j, H.Adj i j ↔ G.Adj i j ∨ (i ∈ S ∧ j ∈ S ∧ i ≠ j)} := by
  change (PMF.map (plant S) (null n)) H = _
  rw [← PMF.toOuterMeasure_apply_singleton _ H, PMF.toOuterMeasure_map_apply]
  congr 1
  ext G
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro rfl i j
    exact plant_adj S G i j
  · intro h
    ext i j
    exact (plant_adj S G i j).trans (h i j).symm

/-- **Support is planted.** Every graph in the support of the conditional graph law for $S$
contains $S$ as a clique of size $|S|$. -/
lemma isNClique_of_mem_plantedCliqueModel_support (hn : 0 < n) {S : Finset (Fin n)}
    {G : SimpleGraph (Fin n)} (hG : G ∈ ((plantedCliqueModel n hn).conditionalLaw S).support) :
    G.IsNClique S.card S := by
  change G ∈ (PMF.map (plant S) (null n)).support at hG
  obtain ⟨H, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hG
  exact ⟨fun i hi j hj hij => (plant_adj S H i j).2 (.inr ⟨hi, hj, hij⟩), rfl⟩

/-- **Null graph mass.** On `Fin n`, any specified graph has unplanted probability
$2^{-\binom n2}$. -/
lemma plantedCliqueModel_nullLaw_apply (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    (plantedCliqueModel n hn).nullLaw G = (1 / 2 : ℝ≥0∞) ^ n.choose 2 := by
  classical
  change (binomialRandom (Fin n) fairCoin).toPMF G = _
  have h : G.edgeSet.ncard ≤ n.choose 2 := by
    rw [← Set.fintypeCard_eq_ncard, card_edgeSet]
    simpa using G.card_edgeFinset_le_card_choose_two
  have hcoin : (toNNReal fairCoin : ℝ≥0∞) = 1 / 2 := by
    calc
      _ = ((1 / 2 : NNReal) : ℝ≥0∞) := by
        congr 1
      _ = _ := by rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat]
  have hsymm : σ fairCoin = fairCoin := by
    apply Subtype.ext
    norm_num [unitInterval.symm, fairCoin]
  rw [Measure.toPMF_apply, binomialRandom_singleton, Nat.card_fin, hsymm, hcoin,
    ← pow_add, Nat.add_sub_of_le h]

/-- **Signed adjacency entries.** Signed adjacency is zero on the diagonal, $+1$ on edges
and $-1$ on distinct nonadjacent pairs. -/
lemma plantedCliqueModel_signedAdj_apply (hn : 0 < n) (G : SimpleGraph (Fin n)) (i j : Fin n)
    [Decidable (G.Adj i j)] :
    (plantedCliqueModel n hn).signedAdj G i j =
      if i = j then 0 else if G.Adj i j then 1 else -1 := by
  by_cases h : G.Adj i j <;> simpa [plantedCliqueModel, h] using signedAdj_apply G i j

/-- **Noise entries.** The planted block is zero, and every other entry is the corresponding
signed adjacency entry (in particular, all diagonal entries are zero). -/
lemma plantedCliqueModel_noise_apply (hn : 0 < n) (S : Finset (Fin n))
    (G : SimpleGraph (Fin n)) (i j : Fin n) [Decidable (G.Adj i j)] :
    (plantedCliqueModel n hn).noise S G i j =
      if i ∈ S ∧ j ∈ S then 0 else if i = j then 0 else if G.Adj i j then 1 else -1 := by
  change (if i ∈ S ∧ j ∈ S then 0 else (plantedCliqueModel n hn).signedAdj G i j) = _
  rw [plantedCliqueModel_signedAdj_apply]

/-- **Symmetry of the noise matrix.** For every graph and choice of planted set, reversing the
matrix indices leaves the noise entry unchanged. -/
lemma plantedCliqueModel_noise_isSymm (hn : 0 < n) (S : Finset (Fin n))
    (G : SimpleGraph (Fin n)) : ((plantedCliqueModel n hn).noise S G).IsSymm := by
  classical
  ext i j
  simp only [Matrix.transpose_apply, plantedCliqueModel_noise_apply hn]
  simp only [and_comm (a := j ∈ S), eq_comm (a := j), G.adj_comm j i]

/-- **Alternative point mass.** The chance of a specified observed graph under the alternative
is the prior-weighted sum of its conditional masses. -/
lemma plantedCliqueModel_alternativeLaw_apply (hn : 0 < n) {k : ℕ}
    (prior : PMF {S : Finset (Fin n) // S.card = k}) (G : SimpleGraph (Fin n)) :
    (plantedCliqueModel n hn).alternativeLaw prior G =
      ∑' S, prior S * (plantedCliqueModel n hn).conditionalLaw S.1 G := by
  exact PMF.bind_apply _ _ _

/-- **Exact search success.** The chance of search success is the prior-weighted sum of the
probability, conditional on each hidden set, that the graph-only rule outputs that set. -/
lemma plantedCliqueModel_searchSuccess_eq (hn : 0 < n) {k : ℕ}
    (prior : PMF {S : Finset (Fin n) // S.card = k})
    (rule : SimpleGraph (Fin n) → PMF (Finset (Fin n))) :
    (plantedCliqueModel n hn).searchSuccess prior rule =
      ∑' S, prior S * ((plantedCliqueModel n hn).conditionalLaw S.1).bind rule S.1 := by
  classical
  change (prior.bind fun S =>
    ((((plantedCliqueModel n hn).conditionalLaw S.1).bind rule).map fun T => T == S.1)) true = _
  rw [PMF.bind_apply]
  refine tsum_congr fun S => congrArg (prior S * ·) ?_
  rw [PMF.map_apply, tsum_eq_single S.1]
  · simp
  · intro T hT
    simp [hT]

/-- **Detection error probabilities.** False positives use the null law and output `true`;
false negatives use the alternative graph law and output `false`. Each probability averages
the conditional output probability of the graph-only test over the appropriate graph law. -/
lemma plantedCliqueModel_detectionErrors_eq (hn : 0 < n) {k : ℕ}
    (prior : PMF {S : Finset (Fin n) // S.card = k}) (test : SimpleGraph (Fin n) → PMF Bool) :
    (plantedCliqueModel n hn).detectionErrors prior test =
      (∑' G, (plantedCliqueModel n hn).nullLaw G * test G true,
       ∑' G, (plantedCliqueModel n hn).alternativeLaw prior G * test G false) := by
  exact Prod.ext (PMF.bind_apply _ _ _) (PMF.bind_apply _ _ _)

end

end SimpleGraph
