/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import MathlibExt.LinearAlgebra.Matrix.JordanNormalForm
import MathlibExt.LinearAlgebra.Matrix.SpectralProjectors

/-! # Spectral projectors of a square matrix -/

namespace WantedExt.Analysis.SpectralProjectorsWanted

open MathlibExt.LinearAlgebra.SpectralProjectors
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted (jordanBlock)

/-- **Spectral projectors of a complex square matrix.** Let `A` act by column multiplication.
Index the summands by the distinct roots of its characteristic polynomial. For an eigenvalue
`λ`, its maximal generalized eigenspace is the kernel of `(A - λ I)^l`, where `l` is the
size of the largest Jordan block at `λ`. These subspaces form an internal direct sum, and
`P λ` is the projector onto its summand along the sum of the other summands.

The projectors are the unique family of idempotents with these ranges, pairwise zero products
and sum the identity. In any Jordan basis, `P λ` becomes the diagonal mask for all the
columns in Jordan blocks at `λ`. At a simple eigenvalue one can normalize right and left
eigenvectors so that `w* u = 1`; then `P λ = u w*` for every such normalized pair. The
matrix `(A - λ I) P λ` is nilpotent of index `l`, the least positive exponent killing it.

Source: Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition, SIAM,
2011, §1.8.2, equations (1.16)–(1.19) and the uniqueness remark after (1.18). -/
theorem_wanted spectral_projectors {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    let _ : DecidableEq ℂ := Classical.decEq ℂ
    let ι := A.charpoly.roots.toFinset
    let f : Module.End ℂ (n → ℂ) := Matrix.toLinAlgEquiv' A
    let E : ι → Submodule ℂ (n → ℂ) := fun i ↦ f.maxGenEigenspace (i : ℂ)
    let index : ι → ℕ := fun i ↦ f.maxGenEigenspaceIndex (i : ℂ)
    ∃ h : DirectSum.IsInternal E,
      let P : ι → Matrix n n ℂ := fun i ↦
        Matrix.toLinAlgEquiv'.symm (projector f (fun j : ι ↦ (j : ℂ)) h i)
      (∀ i : ι, E i = f.genEigenspace (i : ℂ) (index i)) ∧
      (∀ i, LinearMap.range (Matrix.toLinAlgEquiv' (P i)) = E i ∧ P i * P i = P i) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧
      (∑ i, P i) = 1 ∧
      (∀ Q : ι → Matrix n n ℂ,
        (∀ i, LinearMap.range (Matrix.toLinAlgEquiv' (Q i)) = E i ∧ Q i * Q i = Q i) →
        (∀ i j, i ≠ j → Q i * Q j = 0) → (∑ i, Q i) = 1 → Q = P) ∧
      (∀ (k : ℕ) (s : Fin k → ℕ) (ρ : Fin k → ℂ) (X : Matrix n n ℂ)
          (e : (Σ j, Fin (s j)) ≃ n),
        (∀ j, 0 < s j) → IsUnit X →
        A = X * Matrix.reindex e e (Matrix.blockDiagonal' (fun j ↦ jordanBlock (s j) (ρ j))) *
          X⁻¹ →
        ∀ i : ι, index i = Finset.univ.sup (fun j ↦ if ρ j = (i : ℂ) then s j else 0) ∧
          P i = X * Matrix.diagonal (fun r ↦ if ρ (e.symm r).1 = (i : ℂ) then 1 else 0) * X⁻¹) ∧
      (∀ i : ι, A.charpoly.roots.count (i : ℂ) = 1 →
        let normalized (u w : n → ℂ) :=
          A.mulVec u = (i : ℂ) • u ∧
            Matrix.vecMul (fun j ↦ star (w j)) A = (i : ℂ) • (fun j ↦ star (w j)) ∧
            dotProduct (fun j ↦ star (w j)) u = 1
        (∃ u w, normalized u w) ∧
          (∀ u w, normalized u w → P i = Matrix.vecMulVec u (fun j ↦ star (w j)))) ∧
      (∀ i : ι, IsLeast {k : ℕ | 0 < k ∧ ((A - (i : ℂ) • 1) * P i) ^ k = 0} (index i))

end WantedExt.Analysis.SpectralProjectorsWanted
