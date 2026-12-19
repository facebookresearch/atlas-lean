/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.CartesianGraphCPCompletionCartesianLapMatrixAndCpEnergy

/-!
# Tests for Cartesian Laplacian and CP energy identities

Both conjuncts of `CartesianGraphCPCompletion.cartesian_lapMatrix_and_cp_energy` on the
two-vertex complete graph (a single edge) with two dense CP components, plus the corollary
splitting the energy into one double sum per axis. An asymmetric instance uses a two-vertex
edge, a three-vertex path, and a single-vertex path. Its energy is computed independently
from adjacent vertices and then used to evaluate the component-pair sum. A further instance has
three nontrivial axes of different sizes: a four-vertex path, a three-vertex path and an edge.
Its energy is computed from adjacent vertices, and its component-pair sum is computed
separately from the axis Laplacians, with every axis term nonzero; the two values agree.

The asymmetric checks are
`MathlibExtTest.LinearAlgebra.CartesianGraphCPCompletionCartesianLapMatrixAndCpEnergy.energy_asymmetric_paths`
and
`MathlibExtTest.LinearAlgebra.CartesianGraphCPCompletionCartesianLapMatrixAndCpEnergy.component_pairs_asymmetric_paths`.

Source: Z. Li, T. Song, J. Yong and R. Kuang, *Imputation of spatially-resolved transcriptomes
by graph-regularized tensor completion*, PLOS Computational Biology 17 (2021), e1008218,
Proposition 1, equations (1)–(13), and S1 File.
-/

@[expose] public section

namespace MathlibExtTest.LinearAlgebra.CartesianGraphCPCompletionCartesianLapMatrixAndCpEnergy

open CartesianGraphCPCompletion Matrix
open scoped BigOperators Kronecker

/-- The two-vertex complete graph: a single edge. -/
def edgeGraph : SimpleGraph (Fin 2) := ⊤

/-- A dense first-mode factor. -/
def testA : Factor 2 2 := !![1, 2; 3, 4]

/-- A dense second-mode factor. -/
def testB : Factor 2 2 := !![0, 1; 1, 1]

/-- A dense third-mode factor. -/
def testC : Factor 2 2 := !![2, 0; 1, 3]

open Classical in
theorem lapMatrix_single_edge :
    (edgeGraph □ (edgeGraph □ edgeGraph)).lapMatrix ℝ
      = edgeGraph.lapMatrix ℝ ⊗ₖ ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℝ))
        + (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
          (edgeGraph.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        + (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ edgeGraph.lapMatrix ℝ) :=
  (cartesian_lapMatrix_and_cp_energy edgeGraph edgeGraph edgeGraph testA testB testC).1

open Classical in
theorem energy_single_edge :
    energy (edgeGraph □ (edgeGraph □ edgeGraph)) (fit testA testB testC)
      = ∑ s, ∑ t, ((testAᵀ * (edgeGraph.lapMatrix ℝ * testA)) ⊙ (testBᵀ * testB) ⊙
          (testCᵀ * testC)
        + (testAᵀ * testA) ⊙ (testBᵀ * (edgeGraph.lapMatrix ℝ * testB)) ⊙ (testCᵀ * testC)
        + (testAᵀ * testA) ⊙ (testBᵀ * testB) ⊙
          (testCᵀ * (edgeGraph.lapMatrix ℝ * testC))) s t :=
  (cartesian_lapMatrix_and_cp_energy edgeGraph edgeGraph edgeGraph testA testB testC).2

open Classical in
theorem energy_single_edge_split :
    energy (edgeGraph □ (edgeGraph □ edgeGraph)) (fit testA testB testC)
      = (∑ s, ∑ t, ((testAᵀ * (edgeGraph.lapMatrix ℝ * testA)) ⊙ (testBᵀ * testB) ⊙
          (testCᵀ * testC)) s t)
        + (∑ s, ∑ t, ((testAᵀ * testA) ⊙ (testBᵀ * (edgeGraph.lapMatrix ℝ * testB)) ⊙
          (testCᵀ * testC)) s t)
        + (∑ s, ∑ t, ((testAᵀ * testA) ⊙ (testBᵀ * testB) ⊙
          (testCᵀ * (edgeGraph.lapMatrix ℝ * testC))) s t) := by
  rw [energy_single_edge]
  simp only [Matrix.add_apply]
  simp only [Finset.sum_add_distrib]

private def pathGraph : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3

private def singletonGraph : SimpleGraph (Fin 1) := SimpleGraph.pathGraph 1

private def pathB : Factor 3 2 := !![0, 1; 1, 1; 2, 3]

private def singletonC : Factor 1 2 := !![2, 1]

open Classical in
private theorem energy_asymmetric_paths :
    energy (singletonGraph □ (pathGraph □ edgeGraph))
      (fit testA pathB singletonC) = 508 := by
  rw [energy_eq_sum_adj]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, SimpleGraph.boxProd_adj,
    SimpleGraph.pathGraph_adj, pathGraph, singletonGraph, edgeGraph, SimpleGraph.top_adj,
    fit, testA, pathB, singletonC]

open Classical in
private theorem component_pairs_asymmetric_paths :
    (∑ s : Fin 2, ∑ t : Fin 2,
      ((testAᵀ * (edgeGraph.lapMatrix ℝ * testA)) ⊙ (pathBᵀ * pathB) ⊙
          (singletonCᵀ * singletonC)
        + (testAᵀ * testA) ⊙ (pathBᵀ * (pathGraph.lapMatrix ℝ * pathB)) ⊙
          (singletonCᵀ * singletonC)
        + (testAᵀ * testA) ⊙ (pathBᵀ * pathB) ⊙
          (singletonCᵀ * (singletonGraph.lapMatrix ℝ * singletonC))) s t) = 508 := by
  exact (cartesian_lapMatrix_and_cp_energy edgeGraph pathGraph
    singletonGraph testA pathB singletonC).2.symm.trans energy_asymmetric_paths

private def pathGraph4 : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4

private def pathC : Factor 4 2 := !![1, 0; 0, 1; 2, 1; 1, 3]

private theorem top_two_lapMatrix :
    (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ = !![1, -1; -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
      SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, Finset.card_filter,
      Fin.sum_univ_succ, SimpleGraph.top_adj, -Finset.sum_boole]

private theorem pathGraph_three_lapMatrix :
    (SimpleGraph.pathGraph 3).lapMatrix ℝ = !![1, -1, 0; -1, 2, -1; 0, -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
      SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, Finset.card_filter,
      Fin.sum_univ_succ, SimpleGraph.pathGraph_adj, -Finset.sum_boole]

private theorem pathGraph_four_lapMatrix :
    (SimpleGraph.pathGraph 4).lapMatrix ℝ =
      !![1, -1, 0, 0; -1, 2, -1, 0; 0, -1, 2, -1; 0, 0, -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
      SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, Finset.card_filter,
      Fin.sum_univ_succ, SimpleGraph.pathGraph_adj, -Finset.sum_boole]

open Classical in
private theorem edgeGraph_lapMatrix : edgeGraph.lapMatrix ℝ = !![1, -1; -1, 1] := by
  convert top_two_lapMatrix
  rfl

open Classical in
private theorem pathGraph_lapMatrix :
    pathGraph.lapMatrix ℝ = !![1, -1, 0; -1, 2, -1; 0, -1, 1] := by
  convert pathGraph_three_lapMatrix
  rfl

open Classical in
private theorem pathGraph4_lapMatrix :
    pathGraph4.lapMatrix ℝ = !![1, -1, 0, 0; -1, 2, -1, 0; 0, -1, 2, -1; 0, 0, -1, 1] := by
  convert pathGraph_four_lapMatrix
  rfl

open Classical in
private theorem energy_distinct_axes :
    energy (pathGraph4 □ (pathGraph □ edgeGraph)) (fit testA pathB pathC) = 2976 := by
  rw [energy_eq_sum_adj]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, SimpleGraph.boxProd_adj,
    SimpleGraph.pathGraph_adj, pathGraph, pathGraph4, edgeGraph, SimpleGraph.top_adj,
    fit, testA, pathB, pathC]

open Classical in
private theorem p_term_distinct_axes :
    (∑ s : Fin 2, ∑ t : Fin 2, ((testAᵀ * (edgeGraph.lapMatrix ℝ * testA)) ⊙
      (pathBᵀ * pathB) ⊙ (pathCᵀ * pathC)) s t) = 884 := by
  rw [edgeGraph_lapMatrix]
  norm_num [Fin.sum_univ_succ, Matrix.hadamard_apply, Matrix.mul_apply,
    Matrix.transpose_apply, testA, pathB, pathC]

open Classical in
private theorem y_term_distinct_axes :
    (∑ s : Fin 2, ∑ t : Fin 2, ((testAᵀ * testA) ⊙
      (pathBᵀ * (pathGraph.lapMatrix ℝ * pathB)) ⊙ (pathCᵀ * pathC)) s t) = 1280 := by
  rw [pathGraph_lapMatrix]
  norm_num [Fin.sum_univ_succ, Matrix.hadamard_apply, Matrix.mul_apply,
    Matrix.transpose_apply, testA, pathB, pathC]

open Classical in
private theorem x_term_distinct_axes :
    (∑ s : Fin 2, ∑ t : Fin 2, ((testAᵀ * testA) ⊙ (pathBᵀ * pathB) ⊙
      (pathCᵀ * (pathGraph4.lapMatrix ℝ * pathC))) s t) = 812 := by
  rw [pathGraph4_lapMatrix]
  norm_num [Fin.sum_univ_succ, Matrix.hadamard_apply, Matrix.mul_apply,
    Matrix.transpose_apply, testA, pathB, pathC]

open Classical in
private theorem component_pairs_distinct_axes :
    (∑ s : Fin 2, ∑ t : Fin 2,
      ((testAᵀ * (edgeGraph.lapMatrix ℝ * testA)) ⊙ (pathBᵀ * pathB) ⊙ (pathCᵀ * pathC)
        + (testAᵀ * testA) ⊙ (pathBᵀ * (pathGraph.lapMatrix ℝ * pathB)) ⊙ (pathCᵀ * pathC)
        + (testAᵀ * testA) ⊙ (pathBᵀ * pathB) ⊙
          (pathCᵀ * (pathGraph4.lapMatrix ℝ * pathC))) s t) = 2976 := by
  simp only [Matrix.add_apply, Finset.sum_add_distrib]
  rw [p_term_distinct_axes, y_term_distinct_axes, x_term_distinct_axes]
  norm_num

open Classical in
private theorem energy_eq_component_pairs_distinct_axes :
    energy (pathGraph4 □ (pathGraph □ edgeGraph)) (fit testA pathB pathC)
      = ∑ s : Fin 2, ∑ t : Fin 2,
        ((testAᵀ * (edgeGraph.lapMatrix ℝ * testA)) ⊙ (pathBᵀ * pathB) ⊙ (pathCᵀ * pathC)
          + (testAᵀ * testA) ⊙ (pathBᵀ * (pathGraph.lapMatrix ℝ * pathB)) ⊙ (pathCᵀ * pathC)
          + (testAᵀ * testA) ⊙ (pathBᵀ * pathB) ⊙
            (pathCᵀ * (pathGraph4.lapMatrix ℝ * pathC))) s t := by
  rw [energy_distinct_axes, component_pairs_distinct_axes]

end MathlibExtTest.LinearAlgebra.CartesianGraphCPCompletionCartesianLapMatrixAndCpEnergy
