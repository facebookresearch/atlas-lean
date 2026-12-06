/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.MatrixExponentialProblem

@[expose] public section

namespace Cslib.MatrixExponentialProblemWanted

open Cslib.Decidability

/-- **The matrix-exponential problem and its commutative restriction.** For `k` square
coefficient matrices and a target of common dimension `n`, valid real algebraic input
codes denote the displayed real matrices. Each code specifies a minimal polynomial and
an open rational interval isolating its unique real root. The instance is solvable exactly
when nonnegative real durations give the target as the ordered product of matrix
exponentials. The commutative restriction requires pairwise commutation of the coefficient
matrices. Both `n` and `k` are arbitrary input parameters, including zero; an empty product
is the identity. `NormedSpace.exp` is the usual power-series matrix exponential.

Source: Joël Ouaknine, Amaury Pouly, João Sousa-Pinto and James Worrell,
"Solvability of Matrix-Exponential Equations", LICS 2016, pp. 798–806,
arXiv:1601.05002v2, §1.2 (matrix-exponential problem) and §2.1 (algebraic inputs).
<https://doi.org/10.1145/2933575.2934538> -/
public theorem_wanted matrixExponentialProblem_wanted
    (n k : ℕ)
    (A : Fin k → Matrix (Fin n) (Fin n) RealAlgebraicCode)
    (C : Matrix (Fin n) (Fin n) RealAlgebraicCode)
    (R : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j l, (A i j l).Denotes (R i j l))
    (hC : ∀ j l, (C j l).Denotes (S j l)) :
    (MatrixExponentialProblem A C ↔
      ∃ t : Fin k → ℝ, (∀ i, 0 ≤ t i) ∧
        (List.ofFn fun i ↦ NormedSpace.exp (t i • R i)).prod = S) ∧
    (MatrixExponentialCommutative A C ↔ Pairwise (fun i j ↦ Commute (R i) (R j)))

end Cslib.MatrixExponentialProblemWanted
