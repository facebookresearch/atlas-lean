/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Data for planted-clique experiments

This module gives the interface for a conditional graph law, its signed matrices, and the
search and detection experiments built from a prior on the planted set.
-/

public section

open scoped ENNReal Matrix.Norms.L2Operator

namespace SimpleGraph

/-- **Data for planted-clique experiments.** On `Fin n`, this bundles graph PMFs, two
real matrix assignments, and extended nonnegative scores for search and detection at each
prior on $k$-sets. The matrix assignments obey the decomposition and operator-norm bound
for every specified clique. The record itself imposes no probability bounds or identities
on the scores; `plantedCliqueModel` supplies their probability semantics. -/
structure PlantedCliqueData (n : ℕ) where
  /-- **Null law.** A graph PMF, used as the unplanted law by `plantedCliqueModel`. -/
  nullLaw : PMF (SimpleGraph (Fin n))
  /-- **Conditional law.** A graph PMF for each specified subset, without a support condition. -/
  conditionalLaw : Finset (Fin n) → PMF (SimpleGraph (Fin n))
  /-- **Signed adjacency.** A real matrix for each graph. -/
  signedAdj : SimpleGraph (Fin n) → Matrix (Fin n) (Fin n) ℝ
  /-- **Noise.** A real matrix for each graph and planted set. -/
  noise : Finset (Fin n) → SimpleGraph (Fin n) → Matrix (Fin n) (Fin n) ℝ
  /-- **Alternative law.** A graph PMF for each prior on $k$-sets, not required by this
  record to be the mixture of the conditional laws. -/
  alternativeLaw : {k : ℕ} → PMF {S : Finset (Fin n) // S.card = k} → PMF (SimpleGraph (Fin n))
  /-- **Search score.** An extended nonnegative score for each prior and graph-only output kernel.
  The value is exact-recovery probability for `plantedCliqueModel`, not for an arbitrary record. -/
  searchSuccess : {k : ℕ} → PMF {S : Finset (Fin n) // S.card = k} →
    (SimpleGraph (Fin n) → PMF (Finset (Fin n))) → ℝ≥0∞
  /-- **Detection scores.** Two extended nonnegative scores for each prior and graph-only
  Boolean output kernel. In `plantedCliqueModel` these are the false-positive and false-negative
  probabilities, in that order. -/
  detectionErrors : {k : ℕ} → PMF {S : Finset (Fin n) // S.card = k} →
    (SimpleGraph (Fin n) → PMF Bool) → ℝ≥0∞ × ℝ≥0∞
  /-- **Matrix decomposition.** When $S$ is a clique, signed adjacency is the outer product of
  its indicator vector, minus the diagonal of the indicator, plus noise. -/
  signedAdj_decomposition (S : Finset (Fin n)) (G : SimpleGraph (Fin n))
      (hS : G.IsNClique S.card S) :
      let v := (S : Set (Fin n)).indicator fun _ => (1 : ℝ)
      signedAdj G = Matrix.vecMulVec v v - Matrix.diagonal v + noise S G
  /-- **Operator-norm bound.** When $S$ is a clique, subtracting its indicator outer product
  from signed adjacency leaves a matrix of operator norm at most the noise norm plus one. -/
  norm_signedAdj_sub_le (S : Finset (Fin n)) (G : SimpleGraph (Fin n))
      (hS : G.IsNClique S.card S) :
      let v := (S : Set (Fin n)).indicator fun _ => (1 : ℝ)
      ‖signedAdj G - Matrix.vecMulVec v v‖ ≤ ‖noise S G‖ + 1

end SimpleGraph
