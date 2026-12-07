/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.Coding.PrefixFree

import Mathlib.Data.List.Basic

/-!
# Delimited codes

A delimited code writes a source symbol `(a, b)` as a body word `e a` followed by one delimiter
letter `d b`, and encodes a list of source symbols as the concatenation of the codewords of its
entries. When no letter of a body word is a delimiter letter, the codewords form a prefix-free
code in the sense of `InformationTheory.IsPrefixFree`, so the encoding of lists can be read back.
Decimal numerals each followed by a letter that is not a decimal digit are the motivating case.

## Main definitions

* `delimitedWord e d`: the codeword `e a ++ [d b]` of a symbol `(a, b)`.
* `delimitedEncode e d`: the concatenation of the codewords of the entries of a list.

## Main results

* `isPrefixFree_range_delimitedWord`: for a predicate `P` on letters that holds for every letter
  of every body word and for no delimiter letter, the set of codewords is prefix-free.
* `delimitedWord_injective`: for injective `e` and `d`, distinct symbols have distinct codewords.
* `delimitedEncode_injective`: for such a predicate `P` and injective `e` and `d`, distinct lists
  have distinct encodings.
* `mem_delimitedEncode`: the letters of an encoding are the letters of the body words and the
  delimiter letters of its entries.
* `decimalEncode_injective`: with the decimal numeral `Nat.toDigits 10` as body encoding and an
  injective delimiter map none of whose letters is a decimal digit, the encoding is injective.

Source: Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature
for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008),
doi:10.1371/journal.pcbi.1000147, Results, "A Flexible Code for Alternative Splicing Events"
(each site is written as its number followed by the symbol of its type).
-/

@[expose] public section

namespace MathlibExt.InformationTheory

variable {α β γ : Type*}

/-- **Delimited codeword.** For a body encoding `e : α → List γ` and a delimiter map `d : β → γ`,
the codeword of `x = (a, b)` is `e a ++ [d b]`: the body word of `a` followed by the single letter
`d b`.

Source: Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature
for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008),
doi:10.1371/journal.pcbi.1000147, Results, "A Flexible Code for Alternative Splicing Events". -/
def delimitedWord (e : α → List γ) (d : β → γ) (x : α × β) : List γ :=
  e x.1 ++ [d x.2]

/-- **Delimited encoding of a list.** For a list `[x₁, …, xₙ]` of symbols, the concatenation
of the codewords `delimitedWord e d xᵢ` in list order; the empty list has the empty encoding.

Source: Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature
for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008),
doi:10.1371/journal.pcbi.1000147, Results, "A Flexible Code for Alternative Splicing Events". -/
def delimitedEncode (e : α → List γ) (d : β → γ) (l : List (α × β)) : List γ :=
  (l.map (delimitedWord e d)).flatten

/-- **Delimited codewords form a prefix-free code.** Let `P` be a predicate on letters that holds
for every letter of every body word `e a` and for no delimiter letter `d b`. Then the set of
codewords `e a ++ [d b]` is prefix-free: a codeword that is a prefix of a codeword is equal to it.

Source: Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature
for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008),
doi:10.1371/journal.pcbi.1000147, Results, "A Flexible Code for Alternative Splicing Events". -/
theorem isPrefixFree_range_delimitedWord {e : α → List γ} {d : β → γ} {P : γ → Prop}
    (he : ∀ a, ∀ c ∈ e a, P c) (hd : ∀ b, ¬ P (d b)) :
    _root_.InformationTheory.IsPrefixFree (Set.range (delimitedWord e d)) := by
  rintro _ ⟨⟨a, b⟩, rfl⟩ _ ⟨⟨a', b'⟩, rfl⟩ ⟨t, ht⟩
  simp only [delimitedWord, List.append_assoc, List.singleton_append] at ht ⊢
  rcases List.append_eq_append_iff.mp ht with ⟨m, hm, hm'⟩ | ⟨m, hm, hm'⟩
  · cases m with
    | nil =>
      simp only [List.append_nil, List.nil_append, List.cons.injEq] at hm hm'
      rw [hm, hm'.1]
    | cons c m =>
      simp only [List.cons_append, List.cons.injEq] at hm'
      exact absurd (he a' c (by rw [hm]; simp)) (hm'.1 ▸ hd b)
  · cases m with
    | nil =>
      simp only [List.append_nil, List.nil_append, List.cons.injEq] at hm hm'
      rw [hm, hm'.1]
    | cons c m =>
      simp at hm'

/-- **Delimited codewords are injective.** If the body encoding `e` and the delimiter map `d` are
injective, then distinct symbols have distinct codewords.

Source: Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature
for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008),
doi:10.1371/journal.pcbi.1000147, Results, "A Flexible Code for Alternative Splicing Events". -/
theorem delimitedWord_injective {e : α → List γ} {d : β → γ} (he : Function.Injective e)
    (hd : Function.Injective d) : Function.Injective (delimitedWord e d) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [delimitedWord] at h
  obtain ⟨h₁, h₂⟩ := List.append_inj' h rfl
  simp only [List.cons.injEq, and_true] at h₂
  rw [he h₁, hd h₂]

/-- **Delimited encodings are injective.** Let `P` be a predicate on letters that holds for every
letter of every body word `e a` and for no delimiter letter `d b`, and let `e` and `d` be
injective. Then distinct lists of symbols have distinct encodings.

Source: Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature
for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008),
doi:10.1371/journal.pcbi.1000147, Results, "A Flexible Code for Alternative Splicing Events". -/
theorem delimitedEncode_injective {e : α → List γ} {d : β → γ} {P : γ → Prop}
    (hP : ∀ a, ∀ c ∈ e a, P c) (hdP : ∀ b, ¬ P (d b)) (he : Function.Injective e)
    (hd : Function.Injective d) : Function.Injective (delimitedEncode e d) := by
  intro l₁ l₂ h
  have hnil : [] ∉ Set.range (delimitedWord e d) := by
    rintro ⟨x, hx⟩
    simp [delimitedWord] at hx
  have hud := (isPrefixFree_range_delimitedWord hP hdP).isUniquelyDecodable hnil
  have hmap := hud (l₁.map (delimitedWord e d)) (l₂.map (delimitedWord e d))
    (fun _ hw => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp hw; exact ⟨x, rfl⟩)
    (fun _ hw => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp hw; exact ⟨x, rfl⟩) h
  exact List.map_injective_iff.mpr (delimitedWord_injective he hd) hmap

/-- **Letters of a delimited encoding.** A letter `c` occurs in the encoding of `l` exactly when
some entry `x` of `l` has `c` in its body word `e x.1` or has `c` as its delimiter letter
`d x.2`.

Source: Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature
for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008),
doi:10.1371/journal.pcbi.1000147, Results, "A Flexible Code for Alternative Splicing Events". -/
theorem mem_delimitedEncode {e : α → List γ} {d : β → γ} {l : List (α × β)} {c : γ} :
    c ∈ delimitedEncode e d l ↔ ∃ x ∈ l, c ∈ e x.1 ∨ c = d x.2 := by
  simp [delimitedEncode, delimitedWord, List.mem_flatten]

/-- **Decimal numerals with non-digit delimiters decode uniquely.** Encode each entry `(n, b)` of
a list as the decimal numeral `Nat.toDigits 10 n` followed by the letter `d b`. If the delimiter
map `d` is injective and no letter `d b` is a decimal digit, then distinct lists have distinct
encodings.

Source: Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature
for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008),
doi:10.1371/journal.pcbi.1000147, Results, "A Flexible Code for Alternative Splicing Events". -/
theorem decimalEncode_injective {d : β → Char} (hd : Function.Injective d)
    (hdig : ∀ b, (d b).isDigit = false) :
    Function.Injective (delimitedEncode (Nat.toDigits 10) d) :=
  delimitedEncode_injective (P := fun c => c.isDigit = true)
    (fun _ _ hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)
    (fun b h => by simp [hdig b] at h)
    (fun m n h => by
      have h' := congrArg (fun l => Nat.ofDigitChars 10 l 0) h
      simpa only [Nat.ofDigitChars_ten_toDigits] using h')
    hd

end MathlibExt.InformationTheory
