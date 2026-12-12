/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Basic
public import MathlibExt.NumberTheory.Recurrences.CircuitArray
public import MathlibExt.NumberTheory.Recurrences.CircuitArrayM
public import MathlibExt.NumberTheory.Recurrences.CircuitArrayMRowZero
public import MathlibExt.NumberTheory.Recurrences.CircuitArrayRecursionsCircuitArrayMRowTwo
public import MathlibExt.NumberTheory.Recurrences.CircuitArrayXRowOne
public import MathlibExt.NumberTheory.Recurrences.CircuitArrayXColumnRecursion
public import MathlibExt.NumberTheory.Recurrences.CircuitArrayXSmallEntries
public import MathlibExt.NumberTheory.Recurrences.CircuitArrayRecursionsAnnihilatesSeqSumProdAndMul
public import MathlibExt.NumberTheory.Recurrences.GeometricAnnihilator

/-!
Statements from Evans and Hendel on recursions of the rows of the circuit array: Section 3
(annihilators). A polynomial `p = ∑ aᵢ Xⁱ` acts on a sequence `G : ℕ → K` through the translation
operator `E(G_s) = G_{s+1}` as `(p(E) G)_s = ∑ aᵢ G_{s+i}`.
-/

namespace MetaMathlibExt

@[expose] public section

open Polynomial

/-! ### Section 4 -/

end

end MetaMathlibExt
