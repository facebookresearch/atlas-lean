/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.QuantumInformation.QuditPauli
public import CSLibExt.Coding.PauliGroup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Trace.Basic
public import CSLibExt.QuantumInformation.QuditPauliPauliGroupToMatrixEqQuditPauli
public import CSLibExt.QuantumInformation.QuditPauliQuditPauliNiceErrorBasis

/-!
# Qudit Pauli operators over a finite field — wishlist

For a finite field `F` of characteristic `p`, with trace `tr : F → ZMod p` and
`ω = exp (2 π i / p)`, the operators `X(a) |x⟩ = |x + a⟩` and `Z(b) |x⟩ = ω ^ tr (b x) |x⟩` on
`ℂ ^ F`, and their tensor products `X(a) Z(b)` on `n` qudits: they form a nice error basis, and the
error group commutes by the trace-symplectic form. `pauliGroup_toMatrix_eq_quditPauli` is proved in
`CSLibExt.QuantumInformation.QuditPauliPauliGroupToMatrixEqQuditPauli`.
-/

@[expose] public section

open scoped Matrix

namespace MathlibExt.QuantumInformation.QuditPauliWanted

open Cslib.CodingTheory MathlibExt.QuantumInformation.QuditPauli

/-- **Commutation in the qudit error group.**
Let `p` be a prime, `F` a finite field with `q = p ^ m` elements (an algebra over `ZMod p`),
`tr : F → ZMod p` its trace, `ω = e ^ (2 π i / p)`, and for `a, b ∈ F ^ n` let
`X(a) Z(b) = X(a₁) Z(b₁) ⊗ ⋯ ⊗ X(aₙ) Z(bₙ)` on `(ℂ ^ q) ^ ⊗ n` (`quditPauli`), where
`X(a) |x⟩ = |x + a⟩` and `Z(b) |x⟩ = ω ^ tr (b x) |x⟩`. Two elements `ω ^ c X(a) Z(b)` and
`ω ^ c' X(a') Z(b')` of the error group `G_n` commute exactly when the trace-symplectic form
`tr (b · a' - b' · a)` vanishes.

Source: A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over
finite fields*, IEEE Trans. Inform. Theory 52 (2006), 4892–4914, arXiv:quant-ph/0508070v2,
Section II, Lemma 5. -/
public theorem_wanted qudit_pauli_commute_iff (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] (n : ℕ)
    (c c' : ZMod p) (a b a' b' : Fin n → F) :
    Commute (omega p ^ c.val • quditPauli p a b) (omega p ^ c'.val • quditPauli p a' b') ↔
      Algebra.trace (ZMod p) F (b ⬝ᵥ a' - b' ⬝ᵥ a) = 0

end MathlibExt.QuantumInformation.QuditPauliWanted
