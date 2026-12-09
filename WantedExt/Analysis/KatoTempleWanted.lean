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
public import MathlibExt.Analysis.Matrix.RayleighResidualGap

namespace WantedExt.Analysis.KatoTempleWanted

open MathlibExt.Analysis.InnerProductSpace.CourantFischer (rayleighForm)

/--
**Kato–Temple inequality.** Let `A` be a Hermitian `n × n` complex matrix over a
finite index type, let `u` be a unit vector, let `ρ = rayleighForm A.toEuclideanLin u`
be its Rayleigh quotient, and let `r = A.toEuclideanLin u - ρ • u` be its residual.
Suppose the open real interval `(α, β)` contains `ρ` and exactly one eigenvalue `lam`
of `A`. Then the Rayleigh-quotient error satisfies

`-(‖r‖ ^ 2 / (ρ - α)) ≤ ρ - lam ∧ ρ - lam ≤ ‖r‖ ^ 2 / (β - ρ)`,

so it is of order the squared residual divided by the gap to the rest of the
spectrum. Eigenvalues are stated via `Module.End.HasEigenvalue` of `A.toEuclideanLin`,
as in `Matrix.IsHermitian.rayleigh_residual_gap`.

Source: Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition,
SIAM, 2011, Section 3.2.2, Theorem 3.8 (Kato and Temple) and its proof.
<https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf>
-/
theorem_wanted kato_temple {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (u : EuclideanSpace ℂ n) (hu : ‖u‖ = 1)
    (α β lam : ℝ) :
    let T : Module.End ℂ (EuclideanSpace ℂ n) := A.toEuclideanLin
    let ρ := rayleighForm T u
    let r := T u - (ρ : ℂ) • u
    ρ ∈ Set.Ioo α β → lam ∈ Set.Ioo α β → T.HasEigenvalue (lam : ℂ) →
      (∀ μ ∈ Set.Ioo α β, T.HasEigenvalue (μ : ℂ) → μ = lam) →
      -(‖r‖ ^ 2 / (ρ - α)) ≤ ρ - lam ∧ ρ - lam ≤ ‖r‖ ^ 2 / (β - ρ)

end WantedExt.Analysis.KatoTempleWanted
