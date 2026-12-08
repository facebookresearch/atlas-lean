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
splitting the energy into one double sum per axis.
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

end MathlibExtTest.LinearAlgebra.CartesianGraphCPCompletionCartesianLapMatrixAndCpEnergy
