/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Pumping

/-!
# Gaps between word lengths in context-free languages
-/

public section

namespace Cslib.Language

variable {α : Type*} {L : Language α}

/-- **Bounded gaps below long context-free words.** For a context-free language $L$ there is a
positive integer $p$ such that each word $w\in L$ of length at least $p$ has a shorter word
$t\in L$ with $|w|-|t|\le p$. The shorter word need not be a prefix of $w$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Theorem 10.8, pp. 367–368, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>, for the
context-free pumping lemma; the length-gap consequence for arbitrary alphabets is proved here. -/
theorem IsContextFree.exists_shorter_length (h : L.IsContextFree) :
    ∃ p : ℕ, 0 < p ∧ ∀ w ∈ L, p ≤ w.length →
      ∃ t ∈ L, t.length < w.length ∧ w.length ≤ t.length + p := by
  obtain ⟨p, hp, pump⟩ := IsContextFree.pumping h
  refine ⟨p, hp, fun w hw hl => ?_⟩
  obtain ⟨u, v, x, y, z, he, hpos, hbound, hall⟩ := pump w hw hl
  refine ⟨u ++ x ++ z, by simpa using hall 0, ?_, ?_⟩ <;>
    have hv : 0 < (v ++ y).length := List.length_pos_iff.mpr hpos <;>
    simp only [he, List.length_append] at * <;> omega

/-- **Lengths that are powers of a fixed base are not context-free.** Over a nonempty
alphabet, for every natural base $b\ge2$, the words of length $b^k$ for some $k\ge0$ do not form
a context-free language.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 10.2, p. 373, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>, which asks for
the binary-alphabet, base-two case; the other bases and nonempty alphabets are covered here. -/
theorem not_isContextFree_length_powers [Nonempty α] {b : ℕ} (hb : 2 ≤ b) :
    ¬ Language.IsContextFree {w : List α | ∃ k : ℕ, w.length = b ^ k} := by
  intro h
  obtain ⟨p, _, shorter⟩ := IsContextFree.exists_shorter_length h
  have hp : p < b ^ p := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hb p)
  let w := List.replicate (b ^ (p + 1)) (Classical.arbitrary α)
  have hw : w.length = b ^ (p + 1) := List.length_replicate
  have hgap : b ^ p + p < b ^ (p + 1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (b ^ p) hb
    omega
  obtain ⟨t, ⟨k, hk⟩, hlt, hnear⟩ := shorter w ⟨p + 1, hw⟩ (by omega)
  have hk' : k ≤ p := by
    by_contra! hx
    have := Nat.pow_le_pow_right (by omega : 0 < b) (show p + 1 ≤ k by omega)
    omega
  have := Nat.pow_le_pow_right (by omega : 0 < b) hk'
  omega

end Cslib.Language
