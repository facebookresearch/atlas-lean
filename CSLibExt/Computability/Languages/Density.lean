/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Computability.Languages.Language

/-!
# Prefix, suffix and infix density of languages

The closures collect all prefixes, suffixes and contiguous infixes of words in a language,
including the empty word exactly when the language is nonempty. Density under an operation
means its result contains every finite word, including the empty word. Applying this to the
three closures gives the respective notions of density, and applying it to the identity
gives universality. No finiteness assumption on the alphabet is needed for these definitions.

## References

* Joey Eremondi, Oscar H. Ibarra and Ian McQuillan, *On the Density of Context-Free and Counter
  Languages*, International Journal of Foundations of Computer Science 29(2), 2018, pp. 233–250,
  Sections 1–2 (Definitions 1–2 in arXiv:1903.03001v1).
-/

@[expose] public section

namespace Cslib.Language

variable {α : Type*}

/-- **Prefix closure.** The finite words that are prefixes of some word of `L`, including the
empty prefix if `L` is nonempty. See Eremondi, Ibarra and McQuillan, Section 2. -/
def prefixClosure (L : Language α) : Language α :=
  {w | ∃ v ∈ L, w <+: v}

/-- **Suffix closure.** The finite words that are suffixes of some word of `L`, including the
empty suffix if `L` is nonempty. See Eremondi, Ibarra and McQuillan, Section 2. -/
def suffixClosure (L : Language α) : Language α :=
  {w | ∃ v ∈ L, w <:+ v}

/-- **Infix closure.** The finite words that are contiguous infixes of some word of `L`, including
the empty infix if `L` is nonempty. See Eremondi, Ibarra and McQuillan, Section 2. -/
def infixClosure (L : Language α) : Language α :=
  {w | ∃ v ∈ L, w <:+: v}

/-- **Density under a language operation.** `L` is dense under `ρ` if `ρ L` is the language of
all finite words, including the empty word. With `ρ` the prefix, suffix or infix closure this is
prefix, suffix or infix density, respectively; with `ρ = id` this is universality.
See Eremondi, Ibarra and McQuillan, Sections 1–2. -/
def IsDenseUnder (ρ : Language α → Language α) (L : Language α) : Prop :=
  ρ L = ⊤

/-- **Prefix membership by right extension.** A word `w` lies in the prefix closure of `L`
exactly when `w ++ x` lies in `L` for some finite word `x`. -/
theorem mem_prefixClosure_iff {L : Language α} {w : List α} :
    w ∈ prefixClosure L ↔ ∃ x, w ++ x ∈ L := by
  constructor
  · rintro ⟨_, _, x, rfl⟩
    exact ⟨x, ‹_ ∈ L›⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, hx, List.prefix_append w x⟩

/-- **Suffix membership by left extension.** A word `w` lies in the suffix closure of `L`
exactly when `x ++ w` lies in `L` for some finite word `x`. -/
theorem mem_suffixClosure_iff {L : Language α} {w : List α} :
    w ∈ suffixClosure L ↔ ∃ x, x ++ w ∈ L := by
  constructor
  · rintro ⟨_, _, x, rfl⟩
    exact ⟨x, ‹_ ∈ L›⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, hx, List.suffix_append x w⟩

/-- **Infix membership by two-sided extension.** A word `w` lies in the infix closure of `L`
exactly when `x ++ w ++ y` lies in `L` for some finite words `x` and `y`. -/
theorem mem_infixClosure_iff {L : Language α} {w : List α} :
    w ∈ infixClosure L ↔ ∃ x y, x ++ w ++ y ∈ L := by
  constructor
  · rintro ⟨_, _, x, y, rfl⟩
    exact ⟨x, y, ‹_ ∈ L›⟩
  · rintro ⟨x, y, hxy⟩
    exact ⟨_, hxy, List.infix_append x w y⟩

/-- **Wordwise density.** A language is dense under `ρ` exactly when every finite word belongs
to `ρ L`. In particular, taking `ρ = id` asks that every finite word belong to `L` itself. -/
theorem isDenseUnder_iff {ρ : Language α → Language α} {L : Language α} :
    IsDenseUnder ρ L ↔ ∀ w, w ∈ ρ L := by
  constructor
  · intro h w
    rw [show ρ L = ⊤ from h]
    trivial
  · intro h
    exact _root_.Language.ext fun w => iff_true_intro (h w)

end Cslib.Language
