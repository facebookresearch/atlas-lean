/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The Chinese remainder theorem for pairwise comaximal ideals

For pairwise comaximal ideals `𝔞₁, …, 𝔞ₙ` of a commutative ring, the intersection equals the
product (`Ideal.prod_eq_iInf_of_pairwise_isCoprime`), and the map from the quotient by the product
to the product of the quotients is a ring isomorphism (`Ideal.quotientInfRingEquivPiQuotient`).

Source: The Stacks Project, Lemma 10.15.4 (Tag 00DT).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Chinese remainder theorem for pairwise comaximal ideals.** Let $R$ be a commutative ring
with identity and let $\mathfrak a_1, \dots, \mathfrak a_n$ be pairwise comaximal ideals of $R$,
that is, $\mathfrak a_i + \mathfrak a_j = R$ whenever $i \neq j$. Then the intersection of the
ideals equals their product, and the ring map from $R/(\mathfrak a_1 \cdots \mathfrak a_n)$ to
$R/\mathfrak a_1 \times \cdots \times R/\mathfrak a_n$ that sends the residue class of $x \in R$
to the tuple of its residue classes is an isomorphism of rings.

Source: The Stacks Project, version ed88ff78, Lemma 10.15.4 (Tag 00DT), part (1),
<https://stacks.math.columbia.edu/tag/00DT>. -/
public theorem chineseRemainder_comaximal {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → Ideal R) (h : ∀ i j, i ≠ j → a i ⊔ a j = ⊤) :
    (⨅ i, a i) = ∏ i, a i ∧
      ∃ e : R ⧸ (∏ i, a i) ≃+* ((i : Fin n) → R ⧸ a i),
        ∀ x : R, e (Ideal.Quotient.mk _ x) = fun i => Ideal.Quotient.mk (a i) x := by
  have hcop : Pairwise (Function.onFun IsCoprime a) :=
    fun i j hij => Ideal.isCoprime_iff_sup_eq.mpr (h i j hij)
  have hprod : (∏ i, a i) = ⨅ i, a i := by
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) (J := a)
      (fun i _ j _ hij => hcop hij)
  refine ⟨hprod.symm, (Ideal.quotEquivOfEq hprod).trans
    (Ideal.quotientInfRingEquivPiQuotient a hcop), fun x => ?_⟩
  rfl

end

end MetaMathlibExt
