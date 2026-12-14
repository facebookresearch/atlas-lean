/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Nullstellensatz

/-!
# Radical ideals correspond to algebraic subsets

Over an algebraically closed field `k`, the zero set map `V` and the vanishing ideal map `I` are
mutually inverse bijections between the radical ideals of `k[X₁, …, Xₙ]` and the algebraic subsets
of `kⁿ`. The strong Nullstellensatz `I (V 𝔞) = √𝔞`
(`MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`) gives both directions, with the Galois
connection between `V` and `I` for `V (I W) = W`.

Source: J. S. Milne, *Algebraic Geometry*, version 6.10 (November 11, 2024), Corollary 2.17.
-/

namespace MetaMathlibExt

open MvPolynomial

@[expose] public section

/-- The zero set of a set of polynomials is the zero set of the ideal it generates. -/
private theorem setOf_forall_eval_eq_zero_eq_zeroLocus {k : Type*} [Field k] {σ : Type*}
    (S : Set (MvPolynomial σ k)) :
    {x : σ → k | ∀ f ∈ S, eval x f = 0} = zeroLocus k (Ideal.span S) := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_zeroLocus_iff]
  constructor
  · intro h p hp
    exact (RingHom.mem_ker).mp
      ((Ideal.span_le.mpr fun f hf => (RingHom.mem_ker).mpr (h f hf)) hp)
  · intro h f hf
    exact h f (Ideal.subset_span hf)

/-- **Radical ideals correspond to algebraic subsets.** Let $k$ be an algebraically closed field,
$n$ a natural number and $A = k[X_1, \dots, X_n]$. For a set $S \subseteq A$ of polynomials let
$V(S) = \{(a_1, \dots, a_n) \in k^n : f(a_1, \dots, a_n) = 0 \text{ for all } f \in S\}$ be its
zero set; the subsets of $k^n$ of this form are the algebraic subsets of $k^n$. For a subset
$W \subseteq k^n$ let $I(W) = \{f \in A : f(P) = 0 \text{ for all } P \in W\}$, an ideal of $A$. An
ideal $\mathfrak a$ of $A$ is radical if it equals its radical $\sqrt{\mathfrak a}$. Then
$\mathfrak a \mapsto V(\mathfrak a)$ is a bijection from the set of radical ideals of $A$ onto the
set of algebraic subsets of $k^n$, and its inverse is $W \mapsto I(W)$.

Here `zeroLocus k 𝔞` is $V(\mathfrak a)$ and `vanishingIdeal k W` is $I(W)$: for a radical ideal
$\mathfrak a$, $V(\mathfrak a)$ is algebraic and $I(V(\mathfrak a)) = \mathfrak a$; for an algebraic
subset $W$, $I(W)$ is radical and $V(I(W)) = W$.

Source: J. S. Milne, *Algebraic Geometry*, version 6.10 (November 11, 2024),
<https://www.jmilne.org/math/CourseNotes/AG.pdf>, Corollary 2.17, p. 42. -/
public theorem zeroLocus_vanishingIdeal_bijection {k : Type*} [Field k] [IsAlgClosed k] (n : ℕ) :
    (∀ 𝔞 : Ideal (MvPolynomial (Fin n) k), 𝔞.IsRadical →
      (∃ S : Set (MvPolynomial (Fin n) k), zeroLocus k 𝔞 = {x | ∀ f ∈ S, eval x f = 0}) ∧
        vanishingIdeal k (zeroLocus k 𝔞) = 𝔞) ∧
    (∀ W : Set (Fin n → k),
      (∃ S : Set (MvPolynomial (Fin n) k), W = {x | ∀ f ∈ S, eval x f = 0}) →
        (vanishingIdeal k W).IsRadical ∧ zeroLocus k (vanishingIdeal k W) = W) := by
  refine ⟨fun 𝔞 h𝔞 => ⟨⟨𝔞, ?_⟩, ?_⟩, fun W ⟨S, hW⟩ => ?_⟩
  · rw [setOf_forall_eval_eq_zero_eq_zeroLocus, Ideal.span_eq]
  · rw [vanishingIdeal_zeroLocus_eq_radical, h𝔞.radical]
  · rw [setOf_forall_eval_eq_zero_eq_zeroLocus] at hW
    subst hW
    refine ⟨?_, ?_⟩
    · rw [vanishingIdeal_zeroLocus_eq_radical]
      exact Ideal.radical_isRadical _
    · refine le_antisymm ?_ (zeroLocus_vanishingIdeal_le _)
      intro x hx
      rw [mem_zeroLocus_iff] at hx ⊢
      exact fun p hp => hx p (le_zeroLocus_iff_le_vanishingIdeal.mp le_rfl hp)

end

end MetaMathlibExt
