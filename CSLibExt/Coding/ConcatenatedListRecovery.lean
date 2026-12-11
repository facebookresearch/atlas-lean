/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ListRecovery
public import MathlibExt.Combinatorics.Coding.ListDecoding
import Mathlib.Tactic

/-!
# List recovery on inner Hamming balls

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §14.4, Exercise 14.3(1), p. 299, asks for an efficient binary
decoder at radius $1/2-2\alpha$ and product rate. Here the block-list strategy is proved for
finite alphabets and integer budgets, without deriving the printed fractional guarantee or
efficiency.
-/

@[expose] public section
namespace Cslib.CodingTheory.ConcatenatedLists

open Finset MathlibExt.Combinatorics.Coding.ListDecoding

variable {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B] {N m : ℕ}

/-- **Inner list at a received block.** Fix a finite input alphabet $A$ and an inner map from
$A$ to length-$m$ words over an alphabet with decidable equality. Given $N$ received blocks,
a coordinate $i<N$ and a natural radius $e$, collect every input whose encoded word differs
from block $i$ at no more than $e$ positions.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §14.4, Exercise 14.3(1), p. 299 (inner decoding step). -/
def inner (f : A → Fin m → B) (z : Fin N → Fin m → B) (e : ℕ) (i : Fin N) :=
  univ.filter fun a ↦ hammingDist (z i) (f a) ≤ e

private def total (f : A → Fin m → B) (z : Fin N → Fin m → B) (c : Fin N → A) :=
  ∑ i, hammingDist (z i) (f (c i))

/-- **Concatenated block-list decoder.** Let $C$ be a finite outer code of length $N$ over a
finite alphabet $A$, and let $f$ send its symbols to length-$m$ inner words over $B$. Both
alphabets have decidable equality. For a received table and natural budgets $e,b,E$, form at
each block the list of symbols whose inner words have at most $e$ discrepancies there.
Retain outer words matching these lists except on at most $b$ blocks, and discard any whose
concatenated word has more than $E$ discrepancies in total. The output lists outer words.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §14.4, Exercise 14.3(1), p. 299, suggests passing inner block lists
to an efficient outer list-recovery routine. Enumerating finite outer words and filtering by
their total distance is the decoder defined here. -/
def decode (C : Finset (Fin N → A)) (f : A → Fin m → B) (z : Fin N → Fin m → B)
    (e b E : ℕ) : Finset (Fin N → A) :=
  (C.filter (fun c ↦ #{i | c i ∈ inner f z e i} + b ≥ N)).filter fun c ↦
    ∑ i, hammingDist (z i) (f (c i)) ≤ E

omit [Fintype A] [DecidableEq A] in
private theorem miss_bound (f : A → Fin m → B) (z : Fin N → Fin m → B) (e : ℕ) (c : Fin N → A) :
    (e + 1) * #{i | ¬ hammingDist (z i) (f (c i)) ≤ e} ≤ total f z c := by
  let S := univ.filter fun i ↦ ¬ hammingDist (z i) (f (c i)) ≤ e
  calc
    _ = ∑ _i ∈ S, (e + 1) := by simp [S, Nat.mul_comm]
    _ ≤ ∑ i ∈ S, hammingDist (z i) (f (c i)) := by
      apply sum_le_sum
      intro i hi
      have hh := (mem_filter.mp hi).2
      exact Nat.succ_le_of_lt (lt_of_not_ge hh)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)

/-- **Exact list decoding from outer list recovery.** Fix natural $N>0,m,e,b,E,\ell,L$ with
$E<(b+1)(e+1)$. The outer code $C$ consists of length-$N$ words over a finite
alphabet $A$. The inner encoder injects $A$ into words of length $m$. Both alphabets have
decidable equality. Every inner Hamming ball of radius $e$ contains at most $\ell$ encoded
symbols. For arbitrary lists of at most $\ell$ symbols per outer coordinate, assume at most
$L$ words of $C$ disagree with the lists in at most $b$ blocks. Equivalently, the permitted
fraction of missed lists is $b/N$.
For every received table, block-list decoding returns exactly the outer words whose encodings
have at most $E$ symbol discrepancies across all blocks. The list has size at most $L$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §14.4, Exercise 14.3(1), p. 299, asks for product rate and
efficient binary decoding from $1/2-2\alpha$ errors when $1-\beta>\alpha$. Here the separate
finite condition $E<(b+1)(e+1)$ proves exact membership and the list-size bound; no implication
from the printed parameter condition or runtime bound is proved. -/
theorem decode_spec (C : Finset (Fin N → A)) (f : A → Fin m → B) (hf : Function.Injective f)
    (z : Fin N → Fin m → B) {e b E ℓ L : ℕ} (hn : 0 < N)
    (hE : E < (b + 1) * (e + 1)) (hin : IsListDecodable (univ.image f) e ℓ)
    (hout : IsListRecoverable C ((b : ℝ) / N) ℓ L) :
    decode C f z e b E = C.filter (fun c ↦ ∑ i, hammingDist (z i) (f (c i)) ≤ E) ∧
      (decode C f z e b E).card ≤ L := by
  have hsum (c : Fin N → A) := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin N))) (fun i ↦ hammingDist (z i) (f (c i)) ≤ e)
  simp only [card_univ, Fintype.card_fin] at hsum
  constructor
  · ext c
    simp only [decode, inner, mem_filter, mem_univ, true_and, and_assoc, and_congr_right_iff]
    intro _
    constructor
    · exact And.right
    · intro h
      have hbad : #{i | ¬ hammingDist (z i) (f (c i)) ≤ e} ≤ b := by
        apply le_of_not_gt
        intro hh
        have hh' := Nat.mul_le_mul_left (e + 1) (Nat.succ_le_of_lt hh)
        rw [Nat.mul_comm] at hh'
        exact hE.not_ge ((hh'.trans (miss_bound f z e c)).trans h)
      exact ⟨by have := hsum c; omega, h⟩
  · have hlist (i : Fin N) : (inner f z e i).card ≤ ℓ := by
      have hsub : (inner f z e i).image f ⊆
          (univ.image f).filter (fun v ↦ hammingDist (z i) v ≤ e) := by
        rintro _ hw
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
        exact mem_filter.mpr ⟨mem_image_of_mem f (mem_univ a), (mem_filter.mp ha).2⟩
      simpa only [card_image_of_injective _ hf] using (card_le_card hsub).trans (hin (z i))
    apply (card_le_card (filter_subset _ _)).trans
    apply le_trans _ (hout (inner f z e) hlist)
    apply card_le_card
    intro c hc
    obtain ⟨hc,h⟩ := mem_filter.mp hc
    apply mem_filter.mpr ⟨hc, ?_⟩
    rw [Fintype.card_fin, sub_mul, one_mul, div_mul_cancel₀ _ (by exact_mod_cast hn.ne')]
    apply sub_le_iff_le_add.mpr
    exact_mod_cast h

end Cslib.CodingTheory.ConcatenatedLists
