/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.LinearAlgebra.Matrix.Factorizations.Schur
public import MathlibExt.LinearAlgebra.Matrix.SpectralProjectors

@[expose] public section

namespace WantedExt.Analysis.SubspaceIterationWanted

open scoped BigOperators

/-- For a square complex matrix `A`, write each vector `v` as the sum of its components in the
maximal generalized eigenspaces of `A`. The spectral projector at `μ` is the matrix sending `v`
to its `μ`-component, or to zero if `μ` is not an eigenvalue. -/
noncomputable def spectralProjector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    Matrix (Fin n) (Fin n) ℂ := by
  classical
  let f : Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv' A
  let h : DirectSum.IsInternal f.maxGenEigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      f.independent_maxGenEigenspace (Module.End.iSup_maxGenEigenspace_eq_top f)
  exact Matrix.toLinAlgEquiv'.symm
    (MathlibExt.LinearAlgebra.SpectralProjectors.projector f id h μ)

/-- **Essential convergence of subspace iteration.** Enumerate the eigenvalues with algebraic
multiplicity in decreasing modulus, with strict gaps through the first `m` eigenvalues and
between the `m`-th and the next. For an ordered Schur decomposition, suppose each prefix of
the initial columns has full rank after projection onto its dominant generalized eigenspaces.
Gram–Schmidt applied to the columns of `A ^ k * X₀` then converges columnwise to the first
`m` Schur vectors after multiplication by column-dependent unit-modulus phases.

The projectors use the internal direct sum of maximal generalized eigenspaces over ℂ;
they need not be orthogonal. Indices are zero-based, and the rank condition includes the
empty prefix, whose rank is automatically zero.

Source: Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition,
SIAM, 2011, §5.1, Algorithms 5.1–5.2, essential convergence, and Theorem 5.1 through
equations (5.2)–(5.3). -/
theorem_wanted subspace_iteration_convergence
    {n m : ℕ} (hm : m < n) (A : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ)
    (h_spectrum : (List.ofFn μ : Multiset ℂ) = A.charpoly.roots)
    (h_order : Antitone (fun j ↦ ‖μ j‖))
    (h_gap : ∀ (j : Fin n) (hj : j.val < m),
      ‖μ ⟨j.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj) hm⟩‖ < ‖μ j‖)
    (Q T : Matrix (Fin n) (Fin n) ℂ)
    (h_unitary : Q ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (h_triangular : T.IsUpperTriangular) (h_schur : A = Q * T * star Q)
    (h_diagonal : ∀ j : Fin m,
      T (Fin.castLE hm.le j) (Fin.castLE hm.le j) = μ (Fin.castLE hm.le j))
    (X₀ : Matrix (Fin n) (Fin m) ℂ) :
    let P : ℕ → Matrix (Fin n) (Fin n) ℂ := fun i ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < i), spectralProjector A (μ j)
    (∀ (i : ℕ) (hi : i ≤ m), (P i * X₀.submatrix id (Fin.castLE hi)).rank = i) →
    let X : ℕ → Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦
      InnerProductSpace.gramSchmidtNormed ℂ
        (fun j ↦ WithLp.toLp 2 (fun r ↦ (A ^ k * X₀) r j))
    ∀ j : Fin m, ∃ c : ℕ → ℂ,
      (∀ k, ‖c k‖ = 1) ∧
      Filter.Tendsto (fun k ↦ c k • X k j) Filter.atTop
        (nhds (WithLp.toLp 2 (fun r ↦ Q r (Fin.castLE hm.le j))))

end WantedExt.Analysis.SubspaceIterationWanted
