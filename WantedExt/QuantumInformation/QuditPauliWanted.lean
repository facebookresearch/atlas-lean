/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.PauliGroup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Trace.Basic

/-!
# Qudit Pauli operators over a finite field — wishlist

For a finite field `F` of characteristic `p`, with trace `tr : F → ZMod p` and
`ω = exp (2 π i / p)`, the operators `X(a) |x⟩ = |x + a⟩` and `Z(b) |x⟩ = ω ^ tr (b x) |x⟩` on
`ℂ ^ F`, and their tensor products `X(a) Z(b)` on `n` qudits: they form a nice error basis, the
error group commutes by the trace-symplectic form, for `F = ZMod 2` they agree with the qubit
Pauli group `Cslib.CodingTheory.PauliGroup` up to phase, and in characteristic `2` the lifts of
`(1, 1)` square to `-I`.
-/

@[expose] public section

open scoped Matrix

namespace MathlibExt.QuantumInformation.QuditPauliWanted

open Cslib.CodingTheory

/-- The complex number `ω = exp (2 π i / p)`, a primitive `p`-th root of unity for `p ≥ 1`. -/
noncomputable def omega (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / p)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The shift `X(a)` on `ℂ ^ F`: `X(a) |x⟩ = |x + a⟩`. The entry in row `y` and column `x` is the
coefficient of `|y⟩` in `X(a) |x⟩`. -/
noncomputable def quditX (a : F) : Matrix F F ℂ :=
  Matrix.of fun y x => if y = x + a then 1 else 0

/-- The clock operator `Z(b)` on `ℂ ^ F`: `Z(b) |x⟩ = ω ^ tr (b x) |x⟩`, where
`tr = Algebra.trace (ZMod p) F` is the field trace and `ω = omega p`; the exponent is read in
`ℕ` through `ZMod.val`. -/
noncomputable def quditZ (p : ℕ) [Algebra (ZMod p) F] (b : F) : Matrix F F ℂ :=
  Matrix.diagonal fun x => omega p ^ (Algebra.trace (ZMod p) F (b * x)).val

/-- The `n`-qudit operator `X(a) Z(b) = X(a₁) Z(b₁) ⊗ ⋯ ⊗ X(aₙ) Z(bₙ)` on
`(ℂ ^ F) ^ ⊗ n = ℂ ^ (Fin n → F)`: its entry at `(y, x)` is the product over the sites `i` of
the entries of `X(aᵢ) Z(bᵢ)` at `(yᵢ, xᵢ)`. -/
noncomputable def quditPauli (p : ℕ) [Algebra (ZMod p) F] {n : ℕ} (a b : Fin n → F) :
    Matrix (Fin n → F) (Fin n → F) ℂ :=
  Matrix.of fun y x => ∏ i, (quditX (a i) * quditZ p (b i)) (y i) (x i)

/-- **Qudit Pauli operators form a nice error basis.**
Let `p` be a prime, `F` a finite field with `q = p ^ m` elements (an algebra over `ZMod p`),
`tr : F → ZMod p` its trace, `ω = e ^ (2 π i / p)`, and for `a, b ∈ F ^ n` let
`X(a) Z(b) = X(a₁) Z(b₁) ⊗ ⋯ ⊗ X(aₙ) Z(bₙ)` on `(ℂ ^ q) ^ ⊗ n` (`quditPauli`), where
`X(a) |x⟩ = |x + a⟩` and `Z(b) |x⟩ = ω ^ tr (b x) |x⟩`. Then the `q ^ (2 n)` operators
`X(a) Z(b)` form a nice error basis: each is unitary, `X(0) Z(0) = I`,
`X(a) Z(b) X(a') Z(b') = ω ^ tr (b · a') X(a + a') Z(b + b')`, and `Tr (A^* B) = 0` for distinct
`A = X(a) Z(b)`, `B = X(a') Z(b')`; hence they are linearly independent and span all
`q ^ n × q ^ n` matrices. Unitarity is part of the source's definition of a nice error basis.

Source: A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over
finite fields*, IEEE Trans. Inform. Theory 52 (2006), 4892–4914, arXiv:quant-ph/0508070,
Section II, the definitions of `X(a)` and `Z(b)` and Lemma 1. -/
public theorem_wanted qudit_pauli_nice_error_basis (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] (n : ℕ) :
    (∀ a b : Fin n → F, quditPauli p a b ∈ Matrix.unitaryGroup (Fin n → F) ℂ) ∧
      quditPauli p (0 : Fin n → F) 0 = 1 ∧
      (∀ a b a' b' : Fin n → F, quditPauli p a b * quditPauli p a' b' =
        omega p ^ (Algebra.trace (ZMod p) F (b ⬝ᵥ a')).val • quditPauli p (a + a') (b + b')) ∧
      (∀ a b a' b' : Fin n → F, (a, b) ≠ (a', b') →
        ((quditPauli p a b)ᴴ * quditPauli p a' b').trace = 0) ∧
      LinearIndependent ℂ (fun ab : (Fin n → F) × (Fin n → F) => quditPauli p ab.1 ab.2) ∧
      Submodule.span ℂ
          (Set.range fun ab : (Fin n → F) × (Fin n → F) => quditPauli p ab.1 ab.2) = ⊤

/-- **Commutation in the qudit error group.**
Let `p` be a prime, `F` a finite field with `q = p ^ m` elements (an algebra over `ZMod p`),
`tr : F → ZMod p` its trace, `ω = e ^ (2 π i / p)`, and for `a, b ∈ F ^ n` let
`X(a) Z(b) = X(a₁) Z(b₁) ⊗ ⋯ ⊗ X(aₙ) Z(bₙ)` on `(ℂ ^ q) ^ ⊗ n` (`quditPauli`), where
`X(a) |x⟩ = |x + a⟩` and `Z(b) |x⟩ = ω ^ tr (b x) |x⟩`. Two elements `ω ^ c X(a) Z(b)` and
`ω ^ c' X(a') Z(b')` of the error group `G_n` commute exactly when the trace-symplectic form
`tr (b · a' - b' · a)` vanishes.

Source: A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over
finite fields*, IEEE Trans. Inform. Theory 52 (2006), 4892–4914, arXiv:quant-ph/0508070,
Section II, Corollary 4. -/
public theorem_wanted qudit_pauli_commute_iff (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] (n : ℕ)
    (c c' : ZMod p) (a b a' b' : Fin n → F) :
    Commute (omega p ^ c.val • quditPauli p a b) (omega p ^ c'.val • quditPauli p a' b') ↔
      Algebra.trace (ZMod p) F (b ⬝ᵥ a' - b' ⬝ᵥ a) = 0

/-- **Qubit Pauli operators as qudit Pauli operators.** For `q = 2` the qudit operators
`X(x) Z(z)` (`quditPauli 2`) are the qubit Pauli operators up to phase: every element
`i ^ k X^x Z^z` of the Pauli group `Cslib.CodingTheory.PauliGroup n` has matrix `i ^ k` times
`X(x) Z(z)`.

Source: A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over
finite fields*, IEEE Trans. Inform. Theory 52 (2006), 4892–4914, arXiv:quant-ph/0508070,
Section II, the definitions of `X(a)` and `Z(b)`. -/
public theorem_wanted pauliGroup_toMatrix_eq_quditPauli (n : ℕ) (P : PauliGroup n) :
    P.toMatrix = Complex.I ^ P.phase.val • quditPauli 2 P.x P.z

/-- **Squares of the qubit lifts of `(1, 1)`.** For `p = 2`, `n = 1` and `q = 2`, both lifts
`± X(1) Z(1)` of the vector `(1, 1)` to `G_1` square to `-I`, while `i X(1) Z(1) = Y` squares to
`I`.

Source: A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over
finite fields*, IEEE Trans. Inform. Theory 52 (2006), 4892–4914, arXiv:quant-ph/0508070,
Section II, Lemma 5. -/
public theorem_wanted qudit_pauli_char_two_squares :
    (∀ c : ZMod 2, (omega 2 ^ c.val • quditPauli 2 (1 : Fin 1 → ZMod 2) 1) ^ 2 = -1) ∧
      (Complex.I • quditPauli 2 (1 : Fin 1 → ZMod 2) 1) ^ 2 = 1

end MathlibExt.QuantumInformation.QuditPauliWanted
