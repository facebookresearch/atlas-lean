/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Qubitization and invariant two-dimensional walk subspaces — wishlist
This file records the qubitization walk theorem as a `theorem_wanted` declaration.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Quantum.BlockEncoding
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Polynomial.Chebyshev

@[expose] public section

open scoped Matrix Kronecker

namespace MathlibExt.QuantumInformation.QubitizationWanted

open MathlibExt.Quantum.BlockEncoding

set_option autoImplicit false

/-- The walk projector `Π = |o⟩⟨o| ⊗ I` onto the reference ancilla basis state indexed by `o`. -/
def walkProj {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (o : κ) : Matrix (κ × ι) (κ × ι) ℂ :=
  Matrix.single o o 1 ⊗ₖ (1 : Matrix ι ι ℂ)

/-- For a matrix `U` on the finite ancilla and system registers and a reference ancilla basis
state `|o⟩`, put `Π = |o⟩⟨o| ⊗ I`. The walk operator is `W = (2 * Π - 1) * U`. -/
def walkOp {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (o : κ) (U : Matrix (κ × ι) (κ × ι) ℂ) : Matrix (κ × ι) (κ × ι) ℂ :=
  (2 • walkProj o - 1) * U

/-- The embedded vector `|o⟩ ⊗ v`: `v` in the ancilla block indexed by `o`, `0` elsewhere. -/
def embedVec {ι κ : Type*} [DecidableEq κ] (o : κ) (v : ι → ℂ) : (κ × ι) → ℂ :=
  fun p => if p.1 = o then v p.2 else 0

/-- Let `U` be a matrix on the finite ancilla and system registers, `v` a system vector, `|o⟩`
a reference ancilla basis state, and `a` a real number. With `Π = |o⟩⟨o| ⊗ I`, the vector is
`((1 - Π) * U) *ᵥ (|o⟩ ⊗ v) / √(1 - a ^ 2)`. The square root is real and division by zero
gives the zero vector. -/
noncomputable def orthVec {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (o : κ) (U : Matrix (κ × ι) (κ × ι) ℂ) (v : ι → ℂ) (a : ℝ) : (κ × ι) → ℂ :=
  (√(1 - a ^ 2))⁻¹ • ((1 - walkProj o) * U) *ᵥ (embedVec o v)

/--
**Qubitization and invariant two-dimensional walk subspaces.** Let `H` be a Hermitian matrix on
a finite system register, `|o⟩` a distinguished basis state of a finite ancilla register,
`α > 0` a ratio, and `U` a unitary exact block encoding of `H` with ratio `α`
(`MathlibExt.Quantum.BlockEncoding.IsBlockEncoding` with `ε = 0`), satisfying `U * U = 1`.
Let `Π = |o⟩⟨o| ⊗ I` be the projector onto the reference basis vector `|o⟩` (`walkProj`) and
`W = (2 * Π - 1) * U` the qubitized walk operator (`walkOp`). For each normalized eigenstate
`H *ᵥ v = lam • v` with `|lam| ≤ α` and normalized `v`, set `a = lam / α`,
`s = √(1 - a ^ 2)`, `θ = arccos a`, `w0 = |o⟩ ⊗ v` (`embedVec`) and
`w1 = ((1 - Π) * U) *ᵥ w0 / s` (`orthVec`). Then: if `|a| = 1`, `W *ᵥ w0 = a • w0`
(a one-dimensional invariant subspace); if `|a| < 1`, `W` preserves `span {w0, w1}` with
`W *ᵥ w0 = a • w0 - s • w1` and `W *ᵥ w1 = s • w0 + a • w1`, `(w0, w1)` is orthonormal,
the block matrix is `!![a, s; -s, a] = exp (i * θ • Y)` where `Y = !![0, -I; I, 0]` is the
Pauli matrix in the displayed basis (a planar rotation by `-θ` in the ordered basis `(w0, w1)`),
`W` has eigenvalues `exp (± i * θ)`, and for every nonnegative integer `k`, `⟨w0|W ^ k|w0⟩`
is the `k`-th Chebyshev polynomial `T k` evaluated at `a`. For any two mutually orthogonal
normalized eigenstates, including ones with the same eigenvalue, their invariant subspaces are
orthogonal: for a second normalized eigenpair `(mu, u)` with `|mu| ≤ α` and
`(star v) ⬝ᵥ u = 0`, each of `w0, w1` is orthogonal to each of the corresponding second-pair
vectors.

The ancilla register is a general finite index type `κ` with `|o⟩` the reference ancilla basis
state indexed by `o`. For a register of `m` ancilla qubits one may take `κ = Fin (2 ^ m)`
and `o = 0`.

Source: G. H. Low and I. L. Chuang, *Hamiltonian simulation by qubitization*,
Quantum 3 (2019), 163, Theorem 2 and Corollary 9 (numbered as in arXiv:1610.06546).
https://doi.org/10.22331/q-2019-07-12-163
-/
public theorem_wanted qubitization {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (α : ℝ) (hα : 0 < α) (o : κ) (U : Matrix (κ × ι) (κ × ι) ℂ)
    (hU : IsBlockEncoding H α 0 o U) (hUsq : U * U = 1)
    (lam : ℝ) (hlam : |lam| ≤ α) (v : ι → ℂ)
    (hv : H *ᵥ v = (lam : ℂ) • v) (hvn : (star v) ⬝ᵥ v = 1) :
    let a := lam / α
    let s := √(1 - a ^ 2)
    let θ := Real.arccos a
    let W := walkOp o U
    let w0 := embedVec o v
    let w1 := orthVec o U v a
    (|a| = 1 → W *ᵥ w0 = (a : ℂ) • w0) ∧
      (|a| < 1 → W *ᵥ w0 = (a : ℂ) • w0 - (s : ℂ) • w1) ∧
      (|a| < 1 → W *ᵥ w1 = (s : ℂ) • w0 + (a : ℂ) • w1) ∧
      (star w0) ⬝ᵥ w0 = 1 ∧
      (|a| < 1 → (star w1) ⬝ᵥ w1 = 1) ∧
      (|a| < 1 → (star w0) ⬝ᵥ w1 = 0) ∧
      (|a| < 1 →
        !![(a : ℂ), (s : ℂ); -(s : ℂ), (a : ℂ)] =
          NormedSpace.exp ((Complex.I * (θ : ℂ)) • !![(0 : ℂ), -Complex.I; Complex.I, 0])) ∧
      (|a| < 1 →
        Module.End.HasEigenvalue (Matrix.toLin' W) (Complex.exp (Complex.I * (θ : ℂ))) ∧
          Module.End.HasEigenvalue (Matrix.toLin' W) (Complex.exp (-(Complex.I * (θ : ℂ))))) ∧
      (|a| < 1 →
        ∀ k : ℕ, (star w0) ⬝ᵥ ((W ^ k) *ᵥ w0) = (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (a : ℂ)) ∧
      ∀ (mu : ℝ) (u : ι → ℂ),
        |mu| ≤ α →
          H *ᵥ u = (mu : ℂ) • u →
            (star u) ⬝ᵥ u = 1 →
              (star v) ⬝ᵥ u = 0 →
                (star w0) ⬝ᵥ (embedVec o u) = 0 ∧
                  (star w0) ⬝ᵥ (orthVec o U u (mu / α)) = 0 ∧
                  (star w1) ⬝ᵥ (embedVec o u) = 0 ∧
                  (star w1) ⬝ᵥ (orthVec o U u (mu / α)) = 0

end MathlibExt.QuantumInformation.QubitizationWanted
