/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.Algebra.Polynomial.FoldedWronskian

namespace Polynomial

/-- **Folded and classical Wronskian criteria.** Let $f_1,\ldots,f_r$ be polynomials of degree
less than $k$ over a finite field $F$, allowing the zero polynomial. For every nonzero $γ$ of
multiplicative order greater than $k$, the family is linearly independent over $F$ exactly when
the polynomial determinant with entries $f_j(γ^i X)$, $0 ≤ i < r$, is nonzero. If the
characteristic is at least $k$, the same criterion uses the ordinary derivatives of orders
$0,\ldots,r-1$ instead. Both empty determinants are one.

Sources: Guruswami and Kopparty, *Explicit subspace designs*, Lemmas 10 and 12 (large
characteristic and primitive fold); Forbes and Guruswami, *Dimension Expanders via Rank
Condensers*, Construction 2.7 and Proposition 6.2 (order bound). For the derivative criterion at
$k=\operatorname{char}(F)$, see the constants-field form discussed after Theorem 2 of Bostan
and Dumas, *Wronskians and linear independence*. -/
public theorem_wanted foldedWronskian_criterion {F : Type*} [Field F] [Finite F] {r k : ℕ}
    (f : Fin r → F[X]) (hd : ∀ j, (f j).degree < k) :
    (∀ γ : Fˣ, k < orderOf γ → (LinearIndependent F f ↔ foldedWronskian γ f ≠ 0)) ∧
      (k ≤ ringChar F → (LinearIndependent F f ↔ MetaMathlibExt.polynomialWronskian f ≠ 0))

end Polynomial
