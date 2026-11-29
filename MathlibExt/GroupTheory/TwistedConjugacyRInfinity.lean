/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.NatCard
public import MathlibExt.GroupTheory.TwistedConjugacy

/-!
# Property R∞

The condition for an automorphism $\varphi$ is infinitude of the quotient by
$\varphi$-twisted conjugacy. A group in `Type` has property $R_\infty$ when this holds for
all its automorphisms. Pre- or postcomposing $\varphi$ by an inner automorphism preserves
the condition for $\varphi$.

## References

* Francesco Fournier-Facio, Harry Iveson, Armando Martino, Wagner Sgobbi and Peter Wong,
  "Property $R_\infty$ for groups with infinitely many ends", *Geometriae Dedicata* 220:25
  (2026), §2.1, Definitions 2.1.1 and 2.1.3 and Lemmas 2.1.2 and 2.1.4.
  https://doi.org/10.1007/s10711-026-01078-x
-/

@[expose] public section

namespace MathlibExt.GroupTheory.TwistedConjugacy

/-- **Property R∞.** A group $G$ in `Type` has property $R_\infty$ when, for every automorphism
$\varphi$ of $G$, the quotient by $\varphi$-twisted conjugacy is infinite. For a fixed $\varphi$,
this is the condition $R_\infty(\varphi)$, where $x \sim_\varphi y$ means
$\varphi(w)xw^{-1}=y$ for some $w\in G$.

Source: Fournier-Facio, Iveson, Martino, Sgobbi and Wong, Definitions 2.1.1 and 2.1.3.
-/
def HasRInfinity (G : Type) [Group G] : Prop :=
  ∀ φ : MulAut G, Infinite (Quotient (twistedConjugacySetoid φ))

variable {G : Type} [Group G]

/-- **Failure of property R∞.** A group in `Type` fails to have property $R_\infty$ exactly
when at least one automorphism has only finitely many twisted conjugacy classes. -/
theorem not_hasRInfinity_iff :
    ¬ HasRInfinity G ↔ ∃ φ : MulAut G, Finite (Quotient (twistedConjugacySetoid φ)) := by
  classical
  simp only [HasRInfinity, not_forall, not_infinite_iff_finite]

/-- **Inner postcomposition preserves R∞ for an automorphism.** The automorphisms $\varphi$
and $x\mapsto g\varphi(x)g^{-1}$ of a group in `Type` have infinitely many twisted conjugacy
classes at the same time (Fournier-Facio, Iveson, Martino, Sgobbi and Wong, Lemma 2.1.4). -/
theorem infinite_trans_conj_iff (φ : MulAut G) (g : G) :
    Infinite (Quotient (twistedConjugacySetoid (φ.trans (MulAut.conj g)))) ↔
      Infinite (Quotient (twistedConjugacySetoid φ)) :=
  (quotientEquivTransConj φ g).symm.infinite_iff

/-- **Inner precomposition preserves R∞ for an automorphism.** The automorphisms $\varphi$
and $x\mapsto \varphi(gxg^{-1})$ of a group in `Type` have infinitely many twisted conjugacy
classes at the same time. -/
theorem infinite_conj_trans_iff (φ : MulAut G) (g : G) :
    Infinite (Quotient (twistedConjugacySetoid ((MulAut.conj g).trans φ))) ↔
      Infinite (Quotient (twistedConjugacySetoid φ)) := by
  have h : (MulAut.conj g).trans φ = φ.trans (MulAut.conj (φ g)) := by
    ext x
    simp
  rw [h, infinite_trans_conj_iff]

end MathlibExt.GroupTheory.TwistedConjugacy
