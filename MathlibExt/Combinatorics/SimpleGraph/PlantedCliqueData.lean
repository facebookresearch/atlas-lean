/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.NormNum

/-!
# Data for planted-clique experiments

The data certify the null and conditional graph laws. The graph marginal and the search and
detection probabilities for a prior on sets of a fixed size are derived from those laws.
The signed and masked matrices are determined by the graph and the specified set.
-/

public section

open scoped ENNReal Matrix.Norms.L2Operator

namespace SimpleGraph

variable {n : ℕ}

/-- **Signed adjacency matrix.** For a graph on `Fin n`, the adjacency matrix over $\mathbb R$
minus the adjacency matrix of the complement. By `signedAdjMatrix_apply`, it is zero on the
diagonal, $+1$ on edges and $-1$ on distinct nonadjacent pairs. -/
noncomputable def signedAdjMatrix (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  open scoped Classical in G.adjMatrix ℝ - Gᶜ.adjMatrix ℝ

/-- **Signed adjacency entries.** For a graph on `Fin n`, signed adjacency is zero on the
diagonal, $+1$ on edges and $-1$ on distinct nonadjacent pairs. -/
lemma signedAdjMatrix_apply (G : SimpleGraph (Fin n)) (i j : Fin n) [Decidable (G.Adj i j)] :
    G.signedAdjMatrix i j = if i = j then 0 else if G.Adj i j then 1 else -1 := by
  by_cases h : i = j
  · subst j
    simp [signedAdjMatrix]
  · by_cases ha : G.Adj i j <;> simp [signedAdjMatrix, adjMatrix_apply, compl_adj, h, ha]

/-- **Planted-clique noise matrix.** For a graph on `Fin n` and a specified set $S$,
zero out the $S \times S$ block and retain all other entries of the signed adjacency matrix. -/
noncomputable def plantedCliqueNoiseMatrix (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i ∈ S ∧ j ∈ S then 0 else G.signedAdjMatrix i j

/-- **Noise entries.** For a graph on `Fin n`, the specified block is zero, and every other
entry is the corresponding signed adjacency entry (so all diagonal entries are zero). -/
lemma plantedCliqueNoiseMatrix_apply (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (i j : Fin n) [Decidable (G.Adj i j)] :
    G.plantedCliqueNoiseMatrix S i j =
      if i ∈ S ∧ j ∈ S then 0 else if i = j then 0 else if G.Adj i j then 1 else -1 := by
  change (if i ∈ S ∧ j ∈ S then 0 else G.signedAdjMatrix i j) = _
  rw [signedAdjMatrix_apply]

/-- **Symmetry of the noise matrix.** For any graph on `Fin n` and specified set, reversing the
matrix indices leaves the noise entry unchanged. -/
lemma plantedCliqueNoiseMatrix_isSymm (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (G.plantedCliqueNoiseMatrix S).IsSymm := by
  classical
  ext i j
  simp only [Matrix.transpose_apply, plantedCliqueNoiseMatrix_apply]
  simp only [and_comm (a := j ∈ S), eq_comm (a := j), G.adj_comm j i]

/-- **Data for planted-clique experiments.** On `Fin n`, this certifies a null graph PMF with
law $G(n,1/2)$, and for each specified set $S$, a conditional graph PMF obtained by forcing the
edges inside $S$ in a null draw. It also certifies the decomposition of the signed adjacency
matrix into the indicator outer product minus its diagonal correction plus noise, and the
Euclidean operator-norm bound by the noise norm plus one, whenever $S$ is a clique. The
marginal, recovery probability and detection errors for priors on sets of a fixed size are
derived from the two graph laws. -/
structure PlantedCliqueData (n : ℕ) where
  /-- **Null law.** The unplanted graph PMF on `Fin n`. -/
  nullLaw : PMF (SimpleGraph (Fin n))
  /-- **Conditional law.** The graph PMF on `Fin n` for each fixed planted set. -/
  conditionalLaw : Finset (Fin n) → PMF (SimpleGraph (Fin n))
  /-- **Null law identity.** The unplanted PMF has Mathlib's binomial law with parameter $1/2$.
  -/
  nullLaw_toMeasure : nullLaw.toMeasure = binomialRandom (Fin n) ⟨1 / 2, by norm_num, by norm_num⟩
  /-- **Conditional law identity.** For every $S$, take a null draw and add the edges of the
  complete graph on $S$, with no other changes. -/
  conditionalLaw_eq_map (S : Finset (Fin n)) : conditionalLaw S =
    nullLaw.map (fun G => G ⊔ (⊤ : SimpleGraph (S : Set (Fin n))).spanningCoe)
  /-- **Matrix decomposition.** When $S$ is a clique, signed adjacency is the outer product of
  its indicator vector, minus the diagonal of the indicator, plus noise. -/
  signedAdj_decomposition (S : Finset (Fin n)) (G : SimpleGraph (Fin n))
      (hS : G.IsNClique S.card S) :
      let v := (S : Set (Fin n)).indicator fun _ => (1 : ℝ)
      G.signedAdjMatrix = Matrix.vecMulVec v v - Matrix.diagonal v + G.plantedCliqueNoiseMatrix S
  /-- **Operator-norm bound.** When $S$ is a clique, subtracting its indicator outer product
  from signed adjacency leaves a matrix of Euclidean operator norm at most the noise norm
  plus one. -/
  norm_signedAdj_sub_le (S : Finset (Fin n)) (G : SimpleGraph (Fin n))
      (hS : G.IsNClique S.card S) :
      let v := (S : Set (Fin n)).indicator fun _ => (1 : ℝ)
      ‖G.signedAdjMatrix - Matrix.vecMulVec v v‖ ≤ ‖G.plantedCliqueNoiseMatrix S‖ + 1

namespace PlantedCliqueData

variable (model : PlantedCliqueData n) {k : ℕ}

/-- **Alternative law.** Given a prior on the $k$-subsets of `Fin n` for a fixed $k$, draw the
hidden set from the prior and then draw the graph from its conditional law. This is the law of
just the graph. -/
noncomputable def alternativeLaw (prior : PMF {S : Finset (Fin n) // S.card = k}) :
    PMF (SimpleGraph (Fin n)) :=
  prior.bind fun S => model.conditionalLaw S.1

/-- **Alternative point mass.** Given a prior on the $k$-subsets of `Fin n` for a fixed $k$,
the probability of a specified graph under the alternative is the prior-weighted sum of its
conditional masses. -/
lemma alternativeLaw_apply (prior : PMF {S : Finset (Fin n) // S.card = k})
    (G : SimpleGraph (Fin n)) :
    model.alternativeLaw prior G = ∑' S, prior S * model.conditionalLaw S.1 G := by
  exact PMF.bind_apply _ _ _

/-- **Search success probability.** For a prior on the $k$-subsets of `Fin n` with $k$ fixed,
the probability that a rule seeing only the observed graph outputs exactly the hidden set.
The rule may randomize via an output PMF. -/
noncomputable def searchSuccess (prior : PMF {S : Finset (Fin n) // S.card = k})
    (rule : SimpleGraph (Fin n) → PMF (Finset (Fin n))) : ℝ≥0∞ :=
  (prior.bind fun S => ((model.conditionalLaw S.1).bind rule).map fun T => T == S.1) true

/-- **Exact search success.** For a prior on the $k$-subsets of `Fin n` with $k$ fixed, search
success is the prior-weighted sum of the probability, conditional on each hidden set, that the
graph-only rule outputs that set. -/
lemma searchSuccess_eq (prior : PMF {S : Finset (Fin n) // S.card = k})
    (rule : SimpleGraph (Fin n) → PMF (Finset (Fin n))) :
    model.searchSuccess prior rule =
      ∑' S, prior S * ((model.conditionalLaw S.1).bind rule) S.1 := by
  classical
  unfold searchSuccess
  rw [PMF.bind_apply]
  refine tsum_congr fun S => congrArg (prior S * ·) ?_
  rw [PMF.map_apply, tsum_eq_single S.1]
  · simp
  · intro T hT
    simp [hT]

/-- **Detection errors.** Given a prior on the $k$-subsets of `Fin n` for a fixed $k$, the
false-positive and false-negative probabilities, in that order, for a graph-only test with
Boolean output PMF. Output `true` means planted. -/
noncomputable def detectionErrors (prior : PMF {S : Finset (Fin n) // S.card = k})
    (test : SimpleGraph (Fin n) → PMF Bool) : ℝ≥0∞ × ℝ≥0∞ :=
  ((model.nullLaw.bind test) true, ((model.alternativeLaw prior).bind test) false)

/-- **Detection error probabilities.** For a prior on the $k$-subsets of `Fin n` with $k$ fixed,
false positives use the null law and output `true`; false negatives use the alternative graph
law and output `false`. Each probability averages the graph-only test's conditional output
probability over the corresponding graph law. -/
lemma detectionErrors_eq (prior : PMF {S : Finset (Fin n) // S.card = k})
    (test : SimpleGraph (Fin n) → PMF Bool) :
    model.detectionErrors prior test =
      (∑' G, model.nullLaw G * test G true, ∑' G, model.alternativeLaw prior G * test G false) := by
  exact Prod.ext (PMF.bind_apply _ _ _) (PMF.bind_apply _ _ _)

end PlantedCliqueData

end SimpleGraph
