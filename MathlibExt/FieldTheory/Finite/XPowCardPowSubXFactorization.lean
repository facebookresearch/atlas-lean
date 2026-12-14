/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The factorization of `X ^ p ^ n - X` over `𝔽_p`

A monic irreducible polynomial over `ZMod p` divides `X ^ p ^ n - X` exactly when its degree divides
`n` (`Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`), and for `n ≥ 1` the polynomial
`X ^ p ^ n - X` is separable (`galois_poly_separable`), hence squarefree, so no irreducible factor
occurs twice.

Source: Keith Conrad, *Finite fields*, expository notes, Section 2, the paragraph after
Example 2.6.
-/

namespace MetaMathlibExt

open Polynomial

@[expose] public section

/-- **Monic irreducible divisors of $X^{p^n} - X$ over $\mathbb F_p$.** Let $p$ be prime and
let $n \ge 1$. For every monic irreducible $f \in \mathbb F_p[X]$, $f$ divides $X^{p^n} - X$ if
and only if the degree of $f$ divides $n$, and $f^2$ does not divide $X^{p^n} - X$.

Source: Keith Conrad, *Finite fields*, expository notes,
<https://kconrad.math.uconn.edu/blurbs/galoistheory/finitefields.pdf>, Section 2, the paragraph
after Example 2.6, p. 4; for one factor, J. S. Milne, *Fields and Galois Theory*, version 5.10
(September 2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>, Chapter 4, Corollary 4.22,
p. 54. -/
public theorem dvd_X_pow_prime_pow_sub_X_iff_and_not_sq_dvd (p n : ℕ) [Fact p.Prime]
    (hn : 1 ≤ n) (f : (ZMod p)[X]) (_hmonic : f.Monic) (hirr : Irreducible f) :
    (f ∣ X ^ p ^ n - X ↔ f.natDegree ∣ n) ∧ ¬ f ^ 2 ∣ X ^ p ^ n - X := by
  refine ⟨?_, fun hsq => ?_⟩
  · have h := hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)
    rw [Nat.card_zmod] at h
    exact h.symm
  · have hsep : (X ^ p ^ n - X : (ZMod p)[X]).Separable :=
      galois_poly_separable p (p ^ n) (dvd_pow_self p (by omega))
    rw [pow_two] at hsq
    exact hirr.not_isUnit (hsep.squarefree f hsq)

end

end MetaMathlibExt
