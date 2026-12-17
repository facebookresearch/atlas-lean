/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SpectralSequence.SupportedIntegerInfinity
import Mathlib.Tactic

/-!
# Genuine integer infinity from a supported second page of a sequence starting at one

For the native shape $d_r:(p,q)\mapsto(p+r,q-r+1)$, an actual second page supported
in $p\ge0$ and $q\ge a$ gives the finite page at which the original infinity object
is read. The sequence starts at one. Its genuine restart isomorphism transports
infinity to the sequence starting at two, where the existing supported-pole result
applies. The original page objects and original infinity quotient are retained.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

/-- **The actual supported finite window page.**
For $a,p,q\in\mathbb Z$, set
$$R(a,p,q)=2+\max(p+q-a,0).$$
The natural-number expression below is exactly the page used by the native
supported-infinity comparison.

Source: derived here. -/
def integerSupportedWindowPage (a p q : ℤ) : ℤ :=
  2 + ((p + q - a).toNat : ℤ)

/-- **The supported window is at least the second page.**
For all $a,p,q\in\mathbb Z$, $2\le R(a,p,q)$.

Source: derived here. -/
lemma integerSupportedWindowPage_ge_two (a p q : ℤ) :
    2 ≤ integerSupportedWindowPage a p q := by
  dsimp only [integerSupportedWindowPage]
  omega

/-- **The supported page covers both actual endpoint depths.**
For $a,p,q\in\mathbb Z$ with $p\ge0$ and $q\ge a$, the same page satisfies
$$p+1\le R(a,p,q),\qquad p+q-a+2\le R(a,p,q).$$
These are the low full-tail and high homology-support depth inequalities.

Source: derived here. -/
lemma integerSupportedWindowPage_covers_depths (a p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    p + 1 ≤ integerSupportedWindowPage a p q ∧
      p + q - a + 2 ≤ integerSupportedWindowPage a p q := by
  dsimp only [integerSupportedWindowPage]
  omega

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]
  (E : SpectralSequence C integerCohomologicalShape 1) (a : ℤ)
  (hNeg : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((E.page 2 (by decide)).X pq))
  (hLow : ∀ pq : ℤ × ℤ, pq.2 < a → IsZero ((E.page 2 (by decide)).X pq))

/-- **The original genuine infinity is a finite supported page.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Assume $\mathrm{LocallySmall}_v(C)$, $\mathrm{WellPowered}_v(C)$,
$\mathrm{HasWidePullbacks}_v(C)$ and $\mathrm{HasCoproducts}_v(C)$.
Let $E$ be the native sequence with integer cohomological shape starting at one.
Let $a,p,q\in\mathbb Z$ with $p\ge0$ and $q\ge a$, and let $h_{\mathrm{Neg}}$
and $h_{\mathrm{Low}}$ be actual page-two vanishing at $p'<0$ and $q'<a$.
Put $R=2+\mathrm{Int.ofNat}(\mathrm{Int.toNat}(p+q-a))$.

Let $C$ be abelian with the stated native subobject and colimit structures, and let
$E$ be the integer cohomological spectral sequence starting at one. Suppose its
actual page two is zero at $p<0$ and at $q<a$. For $p\ge0$ and $q\ge a$,
$$E_\infty(p,q)\cong E_{R(a,p,q)}(p,q).$$
The comparison is the existing genuine finite-restart map followed by the native
supported second-page comparison. No infinity isomorphism is supplied as input.

Source: derived here. -/
def integerFirstStartSupportedInfinityIso (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    nativeInfinityPage E (p, q) ≅
      (E.page (integerSupportedWindowPage a p q)
        (by have h := integerSupportedWindowPage_ge_two a p q; omega)).X (p, q) := by
  let T : SpectralSequence C integerCohomologicalShape 2 :=
    E.restrictStart (r₁ := 2) (by decide)
  have hNegT : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((T.page 2 (by decide)).X pq) := hNeg
  have hLowT : ∀ pq : ℤ × ℤ, pq.2 < a → IsZero ((T.page 2 (by decide)).X pq) := hLow
  exact nativeInfinityRestrictStartIso E (p, q) 1 ≪≫
    supportedIntegerInfinityIso T a hNegT hLowT p q hp hq

end CategoryTheory.SpectralSequence
