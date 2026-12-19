/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Nullstellensatz

/-!
# Every proper ideal of a polynomial ring over an algebraically closed field has a zero

A proper ideal lies in a maximal ideal, and over an algebraically closed field the maximal ideals
of a polynomial ring in finitely many variables are the vanishing ideals of points
(`MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton`).

Source: J. S. Milne, *Algebraic Geometry*, version 6.10 (November 11, 2024), Theorem 2.11.
-/

namespace MetaMathlibExt

open MvPolynomial

@[expose] public section

/-- **Weak Nullstellensatz: every proper ideal of a polynomial ring over an algebraically closed
field has a zero.** Let $k$ be an algebraically closed field and $n$ a natural number. Every proper
ideal $\mathfrak a$ of the polynomial ring $k[X_1, \dots, X_n]$ has a zero in $k^n$: there is a
point $(a_1, \dots, a_n) \in k^n$ with $f(a_1, \dots, a_n) = 0$ for every $f \in \mathfrak a$.

Source: J. S. Milne, *Algebraic Geometry*, version 6.10 (November 11, 2024),
<https://www.jmilne.org/math/CourseNotes/AG.pdf>, Theorem 2.11, p. 39. -/
public theorem exists_eval_eq_zero_of_ne_top {k : Type*} [Field k] [IsAlgClosed k] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) k)) (hI : I ≠ ⊤) :
    ∃ a : Fin n → k, ∀ f ∈ I, eval a f = 0 := by
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨x, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hm
  refine ⟨x, fun f hf => ?_⟩
  have h := (mem_vanishingIdeal_singleton_iff x f).mp (hIm hf)
  simpa [MvPolynomial.coe_aeval_eq_eval] using h

end

end MetaMathlibExt
