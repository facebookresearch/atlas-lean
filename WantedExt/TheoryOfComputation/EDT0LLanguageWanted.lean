/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.EDT0L
public import Mathlib.Algebra.Star.Basic

@[expose] public section

set_option autoImplicit false

namespace Cslib.EDT0LLanguageWanted

open Cslib.Language.EDT0L

universe v

/-- **EDT0L languages and their generated-monoid refinements.** A language over a finite
alphabet is EDT0L precisely when a finite extended alphabet contains its terminals and a
rational set of endomorphisms sends one start letter only to terminal words, with exactly
those words forming the language. `RationalControl` has finite label and state types; the
finite set of endomorphism generators is the range of `control.label`, and the rational
set is `control.accepted`. A path labelled `h₁, …, hₘ` contributes `h₁ ∘ … ∘ hₘ`, so the
last endomorphism acts first and the empty path contributes the identity. The start letter
may be terminal, and ordinary language endomorphisms need not fix terminals.

For a monoid with a finite generating alphabet, the canonical surjective morphism maps
these terminal words into the monoid and the generating endomorphisms fix every terminal
letter. For a monoid with involution, use its finite involutive generating alphabet and
an interpretation preserving word involution; the extended alphabet involution restricts
to the terminal involution and the generating endomorphisms commute with word involution.

Sources: L. Ciobanu, V. Diekert, M. Elder, "Solution Sets for Equations over Free Groups
are EDT0L Languages", ICALP 2015, Definition 1 and Example 1, §1.3, and §1.2 for monoid
automata and path labels, https://arxiv.org/abs/1502.03426v2,
https://doi.org/10.1007/978-3-662-47666-6_11;
V. Diekert, A. Jeż, M. Kufleitner, A. Thumm, "Solutions of word equations over partially
commutative structures", IJAC (2026), Definition 3, §2.4.4,
https://arxiv.org/abs/1603.02966v4, https://doi.org/10.1142/S0218196726500402;
V. Diekert, "More Than 1700 Years of Word Equations", CAI 2015, "Rational sets of
endomorphisms", https://arxiv.org/abs/1507.03215v1,
https://doi.org/10.1007/978-3-319-23021-4_2. -/
public theorem_wanted edt0l_language_wanted :
    (∀ (A : Type) [Finite A] (L : Language A),
      IsEDT0L L ↔
        ∃ (C I Q : Type) (_ : Finite C) (e : A ↪ C) (start : C)
          (control : RationalControl (Monoid.End (FreeMonoid C)) I Q),
          (∀ φ ∈ control.accepted, ∃ w : List A,
            FreeMonoid.ofList (w.map e) = φ (FreeMonoid.of start)) ∧
          L = {w | ∃ φ ∈ control.accepted,
            FreeMonoid.ofList (w.map e) = φ (FreeMonoid.of start)}) ∧
    (∀ (A : Type) [Finite A] (M : Type v) [Monoid M]
        (π : FreeMonoid A →* M) (L : Set M),
      IsEDT0LSubset π L ↔
        Function.Surjective π ∧
        ∃ (C I Q : Type) (_ : Finite C) (e : A ↪ C) (start : C)
          (control : RationalControl (Monoid.End (FreeMonoid C)) I Q),
          (∀ i : I, ∀ a : A,
            control.label i (FreeMonoid.of (e a)) = FreeMonoid.of (e a)) ∧
          (∀ φ ∈ control.accepted, ∃ w : List A,
            FreeMonoid.ofList (w.map e) = φ (FreeMonoid.of start)) ∧
          L = (π ∘ FreeMonoid.ofList) '' {w | ∃ φ ∈ control.accepted,
            FreeMonoid.ofList (w.map e) = φ (FreeMonoid.of start)}) ∧
    (∀ (A : Type) [Finite A] [InvolutiveStar A]
        (M : Type v) [Monoid M] [StarMul M]
        (π : FreeMonoid A →* M) (L : Set M),
      IsInvolutiveEDT0LSubset star star π L ↔
        Function.Surjective π ∧
        (∀ w : FreeMonoid A, π (wordInvolution star w) = star (π w)) ∧
        ∃ (C I Q : Type) (_ : Finite C) (e : A ↪ C) (start : C)
          (control : RationalControl (Monoid.End (FreeMonoid C)) I Q) (bar : C → C),
          (∀ i : I, ∀ a : A,
            control.label i (FreeMonoid.of (e a)) = FreeMonoid.of (e a)) ∧
          Function.Involutive bar ∧
          (∀ a : A, bar (e a) = e (star a)) ∧
          (∀ i : I, Function.Commute (control.label i) (wordInvolution bar)) ∧
          (∀ φ ∈ control.accepted, ∃ w : List A,
            FreeMonoid.ofList (w.map e) = φ (FreeMonoid.of start)) ∧
          L = (π ∘ FreeMonoid.ofList) '' {w | ∃ φ ∈ control.accepted,
            FreeMonoid.ofList (w.map e) = φ (FreeMonoid.of start)})

end Cslib.EDT0LLanguageWanted
