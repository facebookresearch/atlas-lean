/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.ReedMuller
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Choose.Basic
import Batteries.Util.ProofWanted

/-!
# Parameters of binary Reed–Muller codes

Each coordinate is an evaluation point in the binary cube. The existing evaluation code uses
bounded total degree without a multilinearity restriction. Over the binary field, replacing
any positive power of a variable by that variable preserves its values and never increases
its degree. The squarefree monomials of degree at most `r` therefore give the usual
multilinear evaluation model.

## References

* V. Guruswami, A. Rudra, and M. Sudan, *Essential Coding Theory* (August 26, 2025),
  Definition 9.1.3 and Theorem 9.3.3.
-/

public section

namespace Cslib.CodingTheory.ReedMuller

/-- Length, dimension and minimum Hamming distance of the binary Reed–Muller code of
order $r$ in $m$ variables for $0 \le r \le m$. There is one coordinate for each point of
the binary cube and one basis monomial for each subset of at most $r$ variables. -/
theorem_wanted binary_parameters (m r : ℕ) (hr : r ≤ m) :
    Fintype.card (Fin m → ZMod 2) = 2 ^ m ∧
    (∀ w : (Fin m → ZMod 2) → ZMod 2, w ∈ code (ZMod 2) (Fin m) r ↔
      ∃ p : MvPolynomial (Fin m) (ZMod 2), p.totalDegree ≤ r ∧
        (∀ i, p.degreeOf i ≤ 1) ∧ ∀ x, MvPolynomial.eval x p = w x) ∧
    Module.finrank (ZMod 2) (code (ZMod 2) (Fin m) r) =
      ∑ i ∈ Finset.range (r + 1), m.choose i ∧
    (code (ZMod 2) (Fin m) r).minDist = ((2 ^ (m - r) : ℕ) : ℕ∞)

end Cslib.CodingTheory.ReedMuller
