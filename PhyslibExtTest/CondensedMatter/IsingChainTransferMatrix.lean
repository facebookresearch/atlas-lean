/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingChainTransferMatrix

/-!
# Tests for the periodic Ising chain

Concrete consequences of
`WantedExt.Analysis.IsingChainTransferMatrixWanted.ising_chain_transfer_matrix_solution`
cover small rings, negative coupling, a nonzero field, separated correlations,
the cycle-graph bridge, and the thermodynamic and analytic conclusions.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingChainTransferMatrix

open Filter Topology
open WantedExt.Analysis.IsingChainTransferMatrixWanted

example : chainEnergy 1 2 3 (fun _ => true) = -5 := by
  norm_num [chainEnergy, StatMech.Ising.spin]

example : chainEnergy 2 2 3 (fun i => decide (i = 0)) = 4 := by
  change -(2 : ℝ) * ∑ i : Fin 2, StatMech.Ising.spin (fun i => decide (i = 0)) i *
    StatMech.Ising.spin (fun i => decide (i = 0)) (i + 1) -
    3 * ∑ i : Fin 2, StatMech.Ising.spin (fun i => decide (i = 0)) i = 4
  norm_num [StatMech.Ising.spin, Fin.sum_univ_two]

example : chainZ 2 (-1) 1 1 =
    lambdaPlus 1 (-1) 1 ^ 2 + lambdaMinus 1 (-1) 1 ^ 2 := by
  have h := ising_chain_transfer_matrix_solution.1 2 (by decide) (-1) 1 1 (by norm_num)
  exact h.1.trans h.2.1

example : chainZ 4 2 1 1 = Matrix.trace (transferMatrix 1 2 1 ^ 4) := by
  exact (ising_chain_transfer_matrix_solution.1 4 (by decide) 2 1 1 (by norm_num)).1

example : Matrix.trace (transferMatrix 1 2 1 ^ 4) =
    lambdaPlus 1 2 1 ^ 4 + lambdaMinus 1 2 1 ^ 4 := by
  exact (ising_chain_transfer_matrix_solution.1 4 (by decide) 2 1 1 (by norm_num)).2.1

example : transferMatrix 1 (-1) 1 true false = transferMatrix 1 (-1) 1 false true := by
  exact (ising_chain_transfer_matrix_solution.1 4 (by decide) (-1) 1 1
    (by norm_num)).2.2.1 true false

example : |lambdaMinus 1 (-1) 1| < lambdaPlus 1 (-1) 1 := by
  exact (ising_chain_transfer_matrix_solution.1 4 (by decide) (-1) 1 1
    (by norm_num)).2.2.2.1

example : 0 ≤ |lambdaMinus 1 (-1) 1| := by
  exact (ising_chain_transfer_matrix_solution.1 4 (by decide) (-1) 1 1
    (by norm_num)).2.2.2.2.1

example : gibbsAvg 5 (-1) 1 0 (fun σ => StatMech.Ising.spin σ 1 *
    StatMech.Ising.spin σ 3) =
    (reducedCoupling (-1) 1 ^ 2 + reducedCoupling (-1) 1 ^ 3) /
      (1 + reducedCoupling (-1) 1 ^ 5) := by
  exact (ising_chain_transfer_matrix_solution.1 5 (by decide) (-1) 0 1
    (by norm_num)).2.2.2.2.2 1 2 (by decide)

example : chainEnergy 5 1 1 (fun i => decide (i = 0 ∨ i = 2)) =
    StatMech.Ising.hamiltonian (SimpleGraph.cycleGraph 5) 1
      (fun i => decide (i = 0 ∨ i = 2)) := by
  exact (ising_chain_transfer_matrix_solution.2.1 2 1 1).1 _

example : chainZ 5 1 1 1 =
    StatMech.Ising.isingZ (SimpleGraph.cycleGraph 5) 1 1 := by
  exact (ising_chain_transfer_matrix_solution.2.1 2 1 1).2

example : Tendsto (fun n : ℕ => -(((n : ℝ) + 1)⁻¹ *
    Real.log (chainZ (n + 1) (-1) 1 1))) atTop (𝓝 (freeEnergy (-1) (1, 1))) := by
  simpa only [one_mul] using
    (ising_chain_transfer_matrix_solution.2.2 (-1) 1 1 (by norm_num)).1

example : AnalyticAt ℝ (freeEnergy (-1)) (1, 1) := by
  have ha := (ising_chain_transfer_matrix_solution.2.2 (-1) 1 1 (by norm_num)).2.1
  exact ha.analyticAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
    ⟨by norm_num, Set.mem_univ _⟩)

example : HasDerivAt (fun h => freeEnergy 1 (2, h)) (-(magnetization 1 2 1)) 1 := by
  exact (ising_chain_transfer_matrix_solution.2.2 1 1 2 (by norm_num)).2.2.1

example : Continuous (magnetization (-1) 2) ∧ magnetization (-1) 2 0 = 0 := by
  have h := ising_chain_transfer_matrix_solution.2.2 (-1) 1 2 (by norm_num)
  exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

example : Tendsto (fun n : ℕ => gibbsAvg (n + 1) (-1) 1 0 (fun σ =>
    StatMech.Ising.spin σ 0 * StatMech.Ising.spin σ (0 + (2 : ZMod (n + 1)))))
    atTop (𝓝 (reducedCoupling (-1) 1 ^ 2)) := by
  exact (ising_chain_transfer_matrix_solution.2.2 (-1) 1 1 (by norm_num)).2.2.2.2.2.1 2

example : 0 < corrLength (-1) 1 := by
  exact (ising_chain_transfer_matrix_solution.2.2 (-1) 1 1
    (by norm_num)).2.2.2.2.2.2 (by norm_num)

end PhyslibExtTest.CondensedMatter.IsingChainTransferMatrix
