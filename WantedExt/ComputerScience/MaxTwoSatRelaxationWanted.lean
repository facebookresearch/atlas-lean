/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Approximation.MaxTwoSatRelaxation

/-!
# The optimal value of the MAX-2SAT semidefinite relaxation

From Goemans and Williamson, "Improved approximation algorithms for maximum cut and
satisfiability problems using semidefinite programming", *J. ACM* 42(6) (1995), §7.2.1,
pp. 1133–1135. This file states the relationship between the signed Boolean program and
its relaxation, not the guarantee for the subsequent hyperplane rounding algorithm.
-/

namespace Cslib.Algorithms.SAT.MaxSAT.GoemansWilliamson.Instance

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- At signed rank-one matrices, the quadratic objective is the satisfied clause weight.
The Boolean assignment reads a variable as true exactly when its sign equals the reference. -/
public theorem_wanted sdpObjective_sign_eq_satisfiedWeight (F : Instance n ι)
    (y : Option (Fin n) → ℝ) (a : Fin n → Bool) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (ha : ∀ i, a i = true ↔ y (some i) = y none) :
    F.sdpObjective (fun i j => y i * y j) = F.satisfiedWeight a

/-- The relaxation attains its optimal value over unit families in dimension `n + 1`, and
this value upper-bounds the total satisfied weight of every Boolean assignment. -/
public theorem_wanted relaxationValue_isGreatest_and_upper_bound (F : Instance n ι) :
    IsGreatest F.relaxationValues F.relaxationValue ∧
      ∀ a : Fin n → Bool, F.satisfiedWeight a ≤ F.relaxationValue

/-- A matrix is feasible for the relaxation if and only if it is the Gram matrix of a family
of unit vectors in dimension `n + 1`. Consequently the two formulations have the same
feasible objective values. -/
public theorem_wanted sdpFeasible_iff_exists_unit_vectors
    (Y : Matrix (Option (Fin n)) (Option (Fin n)) ℝ) :
    MathlibExt.Combinatorics.Optimization.GoemansWilliamson.SDPFeasible Y ↔
      ∃ v : Option (Fin n) → EuclideanSpace ℝ (Fin (n + 1)),
        (∀ i, ‖v i‖ = 1) ∧ Matrix.gram ℝ v = Y

end Cslib.Algorithms.SAT.MaxSAT.GoemansWilliamson.Instance
