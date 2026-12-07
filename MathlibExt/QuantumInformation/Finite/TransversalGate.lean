/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Transversal gates

A unitary is transversal for a fixed grouping of the physical subsystems when it is a tensor
product of unitaries on the groups. For `m` blocks of `n` qubits, the groups are the `n` sites,
each with one qubit from each block. `Equiv.piComm (fun _ : Fin m ↦ fun _ : Fin n ↦ Fin 2)`
reindexes the block-major bitstrings as site-major bitstrings. This reindexing is not a physical
permutation gate: in particular the definition does not allow factoring up to a permutation of
qubits within a block. As usual, applying the same unitary `V` at all sites gives `V^{⊗ n}`,
but the factors may differ. Preserving a code subspace is a separate condition.

## References

* Daniel Gottesman, *Stabilizer Codes and Quantum Error Correction*, PhD thesis,
  California Institute of Technology (1997), §5.1. https://arxiv.org/abs/quant-ph/9705052
* Daniel Gottesman, *An Introduction to Quantum Error Correction and Fault-Tolerant Quantum
  Computation*, Proc. Sympos. Appl. Math. 68 (2010), 13–58, §4.3.
  https://arxiv.org/abs/0904.2557
* Bryan Eastin and Emanuel Knill, *Restrictions on Transversal Encoded Quantum Gate Sets*,
  Phys. Rev. Lett. 102 (2009), 110502, p. 110502-1, definition of transversal operators.
  https://doi.org/10.1103/PhysRevLett.102.110502
-/

open Matrix Module
open scoped BigOperators Matrix

namespace MathlibExt.QuantumInformation.Finite

variable {ι σ : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
  [∀ i, DecidableEq (κ i)]

private noncomputable def tensorMatrix (M : ∀ i, Matrix (κ i) (κ i) ℂ) :
    Matrix (∀ i, κ i) (∀ i, κ i) ℂ :=
  let b := Basis.piTensorProduct fun i ↦ Pi.basisFun ℂ (κ i)
  (PiTensorProduct.map fun i ↦ (M i).mulVecLin).toMatrix b b

private theorem tensorMatrix_apply (M : ∀ i, Matrix (κ i) (κ i) ℂ) (a b : ∀ i, κ i) :
    tensorMatrix M a b = ∏ i, M i (a i) (b i) := by
  simp only [tensorMatrix, LinearMap.toMatrix_apply, Basis.piTensorProduct_apply,
    PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr,
    Matrix.mulVecLin_apply, Pi.basisFun_apply, Matrix.mulVec_single_one, Matrix.col_apply]

private theorem reindex_eq_tensorMatrix_iff (e : σ ≃ (∀ i, κ i)) (A : Matrix σ σ ℂ)
    (M : ∀ i, Matrix (κ i) (κ i) ℂ) :
    reindex e e A = tensorMatrix M ↔ ∀ a b, A a b = ∏ i, M i (e a i) (e b i) := by
  constructor
  · intro h a b
    simpa [reindex_apply, tensorMatrix_apply] using
      congrArg (fun N : Matrix (∀ i, κ i) (∀ i, κ i) ℂ ↦ N (e a) (e b)) h
  · intro h
    ext a b
    simpa [reindex_apply, tensorMatrix_apply] using h (e.symm a) (e.symm b)

private theorem tensorMatrix_mul (A B : ∀ i, Matrix (κ i) (κ i) ℂ) :
    tensorMatrix (fun i ↦ A i * B i) = tensorMatrix A * tensorMatrix B := by
  classical
  simp only [tensorMatrix, Matrix.mulVecLin_mul, PiTensorProduct.map_comp]
  rw [← Module.End.mul_eq_comp, LinearMap.toMatrix_mul]

private theorem tensorMatrix_conjTranspose (A : ∀ i, Matrix (κ i) (κ i) ℂ) :
    (tensorMatrix A)ᴴ = tensorMatrix (fun i ↦ (A i)ᴴ) := by
  ext a b
  simp [tensorMatrix_apply, Matrix.conjTranspose_apply]

public section

variable [Fintype σ] [DecidableEq σ]

/-- **Transversal gate.** Let `σ` index a finite physical basis and `κ i` the finite basis of
subsystem group `i`, all with decidable equality. Fix a finite group index with decidable equality
and a product-basis labeling `e : σ ≃ (∀ i, κ i)` for the grouping. A complex unitary `U` is
transversal for `e` if its matrix in that product basis is the tensor product of one unitary on
each `κ i`. The factors may differ. For `m` blocks of `n` qubits, `e` transposes the block and
site indices, and each group has basis `Fin m → Fin 2`. Factorization must hold in the given
labeling, not up to a permutation between groups. Code-subspace preservation is a separate
condition. With no groups, the tensor product is the scalar `1`; if a group has an empty basis,
the physical matrix has no entries.

This is the unitary case of Eastin and Knill (2009), p. 110502-1, definition of transversal
operators; for the corresponding sites of qubit blocks, see Gottesman (2010), §4.3. -/
def IsTransversalGate (e : σ ≃ (∀ i, κ i)) (U : Matrix.unitaryGroup σ ℂ) : Prop :=
  ∃ V : ∀ i, Matrix.unitaryGroup (κ i) ℂ,
    reindex e e (U : Matrix σ σ ℂ) = tensorMatrix (fun i ↦ V i)

/-- **Entrywise test for transversality.** For the fixed product-basis labeling `e` of a finite
complex system, `U` is transversal exactly when one family of unitary factors gives every entry
`U a b` as the product of the entries at `e a i, e b i` in those factors. -/
theorem isTransversalGate_iff_entries (e : σ ≃ (∀ i, κ i)) (U : Matrix.unitaryGroup σ ℂ) :
    IsTransversalGate e U ↔ ∃ V : ∀ i, Matrix.unitaryGroup (κ i) ℂ,
      ∀ a b, (U : Matrix σ σ ℂ) a b = ∏ i, (V i : Matrix (κ i) (κ i) ℂ) (e a i) (e b i) :=
  exists_congr fun V ↦ reindex_eq_tensorMatrix_iff e _ (fun i ↦ V i)

/-- **A transversal gate keeps a local error in its group.** In a finite complex system with
fixed product-basis labeling `e`, suppose `U` is transversal and `E` is the tensor product of
`A` on group `j` and identities on all other groups. Then `U * E * Uᴴ` is the tensor product
of some operator `B` on group `j` and identities elsewhere. For a transversal partition with
one subsystem from each code block per group, this allows at most one affected subsystem in
each block. -/
theorem IsTransversalGate.conjTranspose_preserves_group
    {e : σ ≃ (∀ i, κ i)} {U : Matrix.unitaryGroup σ ℂ} (hU : IsTransversalGate e U)
    (j : ι) (A : Matrix (κ j) (κ j) ℂ) {E : Matrix σ σ ℂ}
    (hE : ∀ a b, E a b = ∏ i,
      (Function.update (fun i ↦ (1 : Matrix (κ i) (κ i) ℂ)) j A i) (e a i) (e b i)) :
    ∃ B : Matrix (κ j) (κ j) ℂ, ∀ a b, ((U : Matrix σ σ ℂ) * E * (U : Matrix σ σ ℂ)ᴴ) a b =
      ∏ i, (Function.update (fun i ↦ (1 : Matrix (κ i) (κ i) ℂ)) j B i) (e a i) (e b i) := by
  obtain ⟨V, hV⟩ := hU
  let M (i : ι) : Matrix (κ i) (κ i) ℂ := V i
  let L (D : Matrix (κ j) (κ j) ℂ) :=
    Function.update (fun i ↦ (1 : Matrix (κ i) (κ i) ℂ)) j D
  have hA : reindex e e E = tensorMatrix (L A) := (reindex_eq_tensorMatrix_iff e E _).2 hE
  refine ⟨M j * A * (M j)ᴴ, (reindex_eq_tensorMatrix_iff e _ _).1 ?_⟩
  let R := Matrix.reindexStarAlgEquiv ℂ ℂ e
  change R ((U : Matrix σ σ ℂ) * E * star (U : Matrix σ σ ℂ)) =
    tensorMatrix (L (M j * A * (M j)ᴴ))
  change R (U : Matrix σ σ ℂ) = tensorMatrix M at hV
  change R E = tensorMatrix (L A) at hA
  rw [map_mul, map_mul, map_star, hV, hA]
  change tensorMatrix M * tensorMatrix (L A) * (tensorMatrix M)ᴴ = _
  rw [tensorMatrix_conjTranspose, ← tensorMatrix_mul, ← tensorMatrix_mul]
  congr 1
  funext i
  by_cases hij : i = j
  · subst i
    simp [L]
  · have hi : M i * (M i)ᴴ = 1 := Unitary.coe_mul_star_self (V i)
    simp [L, Function.update_of_ne hij, hi]

end

end MathlibExt.QuantumInformation.Finite
