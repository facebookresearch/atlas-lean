/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.Spectrum
public import MathlibExt.Analysis.InnerProductSpace.CourantFischer

/-!
# Residual bound on an eigenvalue-free interval around a Rayleigh quotient

For a finite Hermitian complex matrix and a unit vector, the product of the distances
from its Rayleigh quotient to the endpoints of an open eigenvalue-free interval containing
it is bounded by the squared Euclidean norm of the residual.

## References

* Yousef Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition, SIAM, 2011,
  §3.2.2, Lemma 3.2 and its proof, p. 62.
  <https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf>
-/

@[expose] public section

open MathlibExt.Analysis.InnerProductSpace.CourantFischer (rayleighForm)

namespace WantedExt.Analysis.RayleighResidualGapWanted

/-- **Residual bound on an eigenvalue-free interval around a Rayleigh quotient.**
Let `A` be a Hermitian complex matrix indexed by a finite type with decidable equality,
let `u` be a unit vector, let `ρ` be its Rayleigh form (its Rayleigh quotient at unit norm),
and let `r = A u - ρ • u` be its residual. If `ρ` belongs to the open real interval `(α, β)`
and no eigenvalue of `A` lies in `(α, β)`, then `(β - ρ) * (ρ - α) ≤ ‖r‖ ^ 2`,
where the norm is Euclidean. The endpoints may be eigenvalues.

Source: Yousef Saad, *Numerical Methods for Large Eigenvalue Problems*, revised
edition, SIAM, 2011, §3.2.2, Lemma 3.2, p. 62. -/
theorem_wanted rayleigh_residual_gap {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (u : EuclideanSpace ℂ n) (hu : ‖u‖ = 1)
    (α β : ℝ) :
    let T : Module.End ℂ (EuclideanSpace ℂ n) := A.toEuclideanLin
    let ρ := rayleighForm T u
    let r := T u - (ρ : ℂ) • u
    ρ ∈ Set.Ioo α β → (∀ t ∈ Set.Ioo α β, ¬ T.HasEigenvalue (t : ℂ)) →
      (β - ρ) * (ρ - α) ≤ ‖r‖ ^ 2

end WantedExt.Analysis.RayleighResidualGapWanted
