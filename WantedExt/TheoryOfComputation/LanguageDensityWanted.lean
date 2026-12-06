/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.Density

@[expose] public section

namespace Cslib.LanguageDensityWanted

open Cslib.Language

/-- **Prefix-dense, suffix-dense and infix-dense languages.** For a language `L` over a finite
alphabet `α`, its prefix closure consists of words `w` with `w ++ x ∈ L` for some word `x`;
its suffix closure consists of words `w` with `x ++ w ∈ L` for some `x`; and its infix closure
consists of words `w` with `x ++ w ++ y ∈ L` for some words `x, y`. The prefix closure is the
existing right quotient `rightQuotientLang L ⊤`.

For any operation `ρ` on languages, `L` is `ρ`-dense exactly when `ρ L = ⊤`, the language of
all finite words. Prefix, suffix and infix density apply this definition to their respective
closures: every word extends on the right, on the left, or on both sides to a word of `L`.
Infix-dense is also called dense. Identity-density is universality. The finite-alphabet
hypothesis follows the source's preliminary conventions in Section 2.

Source: J. Eremondi, O. H. Ibarra and I. McQuillan, "On the Density of Context-Free and Counter
Languages", International Journal of Foundations of Computer Science 29(2):233–250, 2018,
doi:10.1142/S0129054118400051; Sections 1–2, Definitions 1–2 in arXiv:1903.03001v1. -/
public theorem_wanted prefix_suffix_infix_density {α : Type*} [Finite α] (L : Language α) :
    (∀ w : List α, w ∈ rightQuotientLang L ⊤ ↔ ∃ x : List α, w ++ x ∈ L) ∧
    (∀ w : List α, w ∈ suffixClosure L ↔ ∃ x : List α, x ++ w ∈ L) ∧
    (∀ w : List α, w ∈ infixClosure L ↔ ∃ x y : List α, x ++ w ++ y ∈ L) ∧
    (∀ ρ : Language α → Language α, IsDenseUnder ρ L ↔ ρ L = ⊤) ∧
    (IsPrefixDense L ↔ rightQuotientLang L ⊤ = ⊤) ∧
    (IsPrefixDense L ↔ ∀ w : List α, ∃ x : List α, w ++ x ∈ L) ∧
    (IsSuffixDense L ↔ suffixClosure L = ⊤) ∧
    (IsSuffixDense L ↔ ∀ w : List α, ∃ x : List α, x ++ w ∈ L) ∧
    (IsInfixDense L ↔ infixClosure L = ⊤) ∧
    (IsInfixDense L ↔ ∀ w : List α, ∃ x y : List α, x ++ w ++ y ∈ L) ∧
    (IsDenseUnder id L ↔ L = ⊤)

end Cslib.LanguageDensityWanted
