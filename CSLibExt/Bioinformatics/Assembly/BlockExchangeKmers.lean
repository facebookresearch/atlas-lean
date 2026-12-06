/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DeBruijn
import Mathlib.Data.List.TakeDrop

/-!
# Exchanging blocks with equal borders preserves the `k`-mer multiset

For a word `s` over an alphabet `α` and a length `L`,
`Cslib.Bioinformatics.Assembly.DeBruijn.kmers L s` lists the `|s| + 1 - L` factors
`(s.drop i).take L` of `s`, read left to right. Two blocks of a word may be exchanged without
disturbing that list, up to order, as soon as the blocks agree on their first `L - 1` letters
and on their last `L - 1` letters: the `L`-mers inside a block move with it, and an `L`-mer
straddling a junction sees only the last `L - 1` letters on its left and the first `L - 1`
letters on its right, which such an exchange leaves unchanged.

Two instances are proved here. In the first, a word
`c₀ ++ A ++ x ++ B ++ c₁ ++ A ++ z ++ B ++ c₂` carries two interleaved repeated factors `A` and
`B`, and the gaps `x` and `z` are exchanged; it assumes `1 ≤ L`, `L - 1 ≤ |A|` and
`L - 1 ≤ |B|`. In the second, a word `c₀ ++ A ++ d₁ ++ A ++ d₂ ++ A ++ c₃` carries three copies
of `A`, and the two gaps `d₁` and `d₂` between consecutive copies are exchanged; it assumes
`1 ≤ L` and `L - 1 ≤ |A|`. Nothing is assumed about the gaps or about the flanks `c₀`, `c₁`,
`c₂`, `c₃`, which may be empty or shorter than `L - 1`.

These exchanges are the ones behind the lower bound on the read length in shotgun sequencing:
at read lengths where no read can reach across a repeated factor, the reads of the exchanged
word at all starting positions are those of the original one, with the same multiplicities.
-/

namespace Cslib.Bioinformatics.Assembly.BlockExchangeKmers

@[expose] public section

open Cslib.Bioinformatics.Assembly.DeBruijn (kmers kmers_cons)

variable {α : Type*} {L : ℕ} {A B p v : List α}

/-- The `L`-mers starting inside `q`, or straddling the junction, see only the last `L - 1`
letters of `p`. -/
private theorem kmers_append_right (hL : 1 ≤ L) (hp : L - 1 ≤ p.length) (q : List α) :
    kmers L (p ++ q) =
      kmers L p ++ kmers L (p.drop (p.length - (L - 1)) ++ q) := by
  induction p with
  | nil =>
      have hL1 : L = 1 := by simp only [List.length_nil] at hp; omega
      subst hL1
      simp [kmers]
  | cons a p ih =>
      rcases lt_or_ge (a :: p).length L with hlt | hge
      · have hdrop : (a :: p).length - (L - 1) = 0 := by
          simp only [List.length_cons] at hlt ⊢; omega
        have hnil : kmers L (a :: p) = [] := by
          have h : (a :: p).length + 1 - L = 0 := by omega
          simp only [kmers, h, List.range_zero, List.map_nil]
        rw [hnil, hdrop]
        simp
      · have hp' : L - 1 ≤ p.length := by simp only [List.length_cons] at hge; omega
        have hdrop : (a :: p).drop ((a :: p).length - (L - 1)) =
            p.drop (p.length - (L - 1)) := by
          have h : (a :: p).length - (L - 1) = (p.length - (L - 1)) + 1 := by
            simp only [List.length_cons]; omega
          rw [h, List.drop_succ_cons]
        have hhead : (a :: (p ++ q)).take L = (a :: p).take L := by
          have h₁ : a :: (p ++ q) = (a :: p) ++ q := rfl
          rw [h₁, List.take_append, Nat.sub_eq_zero_of_le hge, List.take_zero, List.append_nil]
        have hc₁ : L ≤ (p ++ q).length + 1 := by rw [List.length_append]; omega
        have hc₂ : L ≤ p.length + 1 := by omega
        simp only [List.cons_append]
        rw [kmers_cons L a (p ++ q) hc₁, kmers_cons L a p hc₂, ih hp', hhead, hdrop]
        simp

/-- The last `L - 1` letters of `u ++ v` are the last `L - 1` letters of `v` when `v` is long
enough. -/
private theorem drop_border_append (hv : L - 1 ≤ v.length) (u : List α) :
    (u ++ v).drop ((u ++ v).length - (L - 1)) = v.drop (v.length - (L - 1)) := by
  have h : (u ++ v).length - (L - 1) = u.length + (v.length - (L - 1)) := by
    rw [List.length_append]; omega
  have h₂ : u.length + (v.length - (L - 1)) - u.length = v.length - (L - 1) := by omega
  have h₃ : List.drop (u.length + (v.length - (L - 1))) u = [] :=
    List.drop_eq_nil_of_le (by omega)
  rw [h, List.drop_append, h₂, h₃, List.nil_append]

private theorem le_length_append_right (h : L - 1 ≤ v.length) (u : List α) :
    L - 1 ≤ (u ++ v).length := by
  rw [List.length_append]; omega

/-- The `L`-mers of four concatenated blocks, the first three at least `L - 1` letters long,
split into the `L`-mers of the first block and, at each junction, the `L`-mers of the last
`L - 1` letters of a block followed by the next block. -/
private theorem kmers_chain4 (hL : 1 ≤ L) {b₁ b₂ b₃ b₄ : List α}
    (h₁ : L - 1 ≤ b₁.length) (h₂ : L - 1 ≤ b₂.length) (h₃ : L - 1 ≤ b₃.length) :
    kmers L (b₁ ++ b₂ ++ b₃ ++ b₄) =
      kmers L b₁ ++ kmers L (b₁.drop (b₁.length - (L - 1)) ++ b₂) ++
        kmers L (b₂.drop (b₂.length - (L - 1)) ++ b₃) ++
          kmers L (b₃.drop (b₃.length - (L - 1)) ++ b₄) := by
  have e₁ : b₁ ++ b₂ ++ b₃ ++ b₄ = b₁ ++ (b₂ ++ b₃ ++ b₄) := by simp [List.append_assoc]
  rw [e₁, kmers_append_right hL h₁]
  have e₂ : b₁.drop (b₁.length - (L - 1)) ++ (b₂ ++ b₃ ++ b₄) =
      (b₁.drop (b₁.length - (L - 1)) ++ b₂) ++ (b₃ ++ b₄) := by simp [List.append_assoc]
  rw [e₂, kmers_append_right hL (le_length_append_right h₂ _), drop_border_append h₂]
  have e₃ : b₂.drop (b₂.length - (L - 1)) ++ (b₃ ++ b₄) =
      (b₂.drop (b₂.length - (L - 1)) ++ b₃) ++ b₄ := by simp [List.append_assoc]
  rw [e₃, kmers_append_right hL (le_length_append_right h₃ _), drop_border_append h₃]
  simp [List.append_assoc]

/-- The five-block form of `kmers_chain4`. -/
private theorem kmers_chain5 (hL : 1 ≤ L) {b₁ b₂ b₃ b₄ b₅ : List α}
    (h₁ : L - 1 ≤ b₁.length) (h₂ : L - 1 ≤ b₂.length) (h₃ : L - 1 ≤ b₃.length)
    (h₄ : L - 1 ≤ b₄.length) :
    kmers L (b₁ ++ b₂ ++ b₃ ++ b₄ ++ b₅) =
      kmers L b₁ ++ kmers L (b₁.drop (b₁.length - (L - 1)) ++ b₂) ++
        kmers L (b₂.drop (b₂.length - (L - 1)) ++ b₃) ++
          kmers L (b₃.drop (b₃.length - (L - 1)) ++ b₄) ++
            kmers L (b₄.drop (b₄.length - (L - 1)) ++ b₅) := by
  have e₁ : b₁ ++ b₂ ++ b₃ ++ b₄ ++ b₅ = b₁ ++ b₂ ++ b₃ ++ (b₄ ++ b₅) := by
    simp [List.append_assoc]
  rw [e₁, kmers_chain4 hL h₁ h₂ h₃]
  have e₂ : b₃.drop (b₃.length - (L - 1)) ++ (b₄ ++ b₅) =
      (b₃.drop (b₃.length - (L - 1)) ++ b₄) ++ b₅ := by simp [List.append_assoc]
  rw [e₂, kmers_append_right hL (le_length_append_right h₄ _), drop_border_append h₄]
  simp [List.append_assoc]

private theorem perm_swap_middle {β : Type*} (X P Q Z : List β) :
    (X ++ P ++ Q ++ Z).Perm (X ++ Q ++ P ++ Z) := by
  simp only [List.append_assoc]
  exact List.Perm.append_left X (List.perm_append_comm_assoc P Q Z)

private theorem perm_swap_blocks {β : Type*} (X P Y Q Z : List β) :
    (X ++ P ++ Y ++ Q ++ Z).Perm (X ++ Q ++ Y ++ P ++ Z) := by
  simp only [List.append_assoc]
  refine List.Perm.append_left X ?_
  refine (List.perm_append_comm_assoc P Y (Q ++ Z)).trans ?_
  exact (List.Perm.append_left Y (List.perm_append_comm_assoc P Q Z)).trans
    (List.perm_append_comm_assoc Q Y (P ++ Z)).symm

/-- **Exchanging the gaps of two interleaved repeats.** Let a word read
`c₀ ++ A ++ x ++ B ++ c₁ ++ A ++ z ++ B ++ c₂`, so that the factor `A` occurs once before each
of the two occurrences of the factor `B` and the two pairs of occurrences interleave, and let
`L` satisfy `1 ≤ L`, `L - 1 ≤ |A|` and `L - 1 ≤ |B|`. Exchanging the gap `x` between the first
occurrence of `A` and the first occurrence of `B` with the gap `z` between the second ones
permutes the list `kmers L` of length-`L` factors: the two words have the same `L`-mers with the
same multiplicities.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Figure 4 and Theorem 1, where the segments lying between two interleaved
repeats are swapped. -/
theorem kmers_exchange_interleaved (hL : 1 ≤ L) (hA : L - 1 ≤ A.length)
    (hB : L - 1 ≤ B.length) (c₀ x c₁ z c₂ : List α) :
    (kmers L (c₀ ++ A ++ x ++ B ++ c₁ ++ A ++ z ++ B ++ c₂)).Perm
      (kmers L (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂)) := by
  have key : ∀ y w : List α,
      kmers L (c₀ ++ A ++ y ++ B ++ c₁ ++ A ++ w ++ B ++ c₂) =
        kmers L (c₀ ++ A) ++
          kmers L (A.drop (A.length - (L - 1)) ++ (y ++ B)) ++
            kmers L (B.drop (B.length - (L - 1)) ++ (c₁ ++ A)) ++
              kmers L (A.drop (A.length - (L - 1)) ++ (w ++ B)) ++
                kmers L (B.drop (B.length - (L - 1)) ++ c₂) := by
    intro y w
    have ew : c₀ ++ A ++ y ++ B ++ c₁ ++ A ++ w ++ B ++ c₂ =
        (c₀ ++ A) ++ (y ++ B) ++ (c₁ ++ A) ++ (w ++ B) ++ c₂ := by simp [List.append_assoc]
    rw [ew, kmers_chain5 hL (le_length_append_right hA c₀) (le_length_append_right hB y)
      (le_length_append_right hA c₁) (le_length_append_right hB w)]
    simp only [drop_border_append hA, drop_border_append hB]
  rw [key x z, key z x]
  exact perm_swap_blocks _ _ _ _ _

/-- **Exchanging the gaps of a triple repeat.** Let a word read
`c₀ ++ A ++ d₁ ++ A ++ d₂ ++ A ++ c₃`, so that the factor `A` occurs three times, and let `L`
satisfy `1 ≤ L` and `L - 1 ≤ |A|`. Exchanging the gap `d₁` between the first two occurrences
with the gap `d₂` between the last two permutes the list `kmers L` of length-`L` factors: the
two words have the same `L`-mers with the same multiplicities.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Theorem 1 and the paragraph introducing triple repeats, where three
unbridged copies of a triple repeat allow the exchange analogous to that of Figure 4. -/
theorem kmers_exchange_triple (hL : 1 ≤ L) (hA : L - 1 ≤ A.length) (c₀ d₁ d₂ c₃ : List α) :
    (kmers L (c₀ ++ A ++ d₁ ++ A ++ d₂ ++ A ++ c₃)).Perm
      (kmers L (c₀ ++ A ++ d₂ ++ A ++ d₁ ++ A ++ c₃)) := by
  have key : ∀ y w : List α,
      kmers L (c₀ ++ A ++ y ++ A ++ w ++ A ++ c₃) =
        kmers L (c₀ ++ A) ++
          kmers L (A.drop (A.length - (L - 1)) ++ (y ++ A)) ++
            kmers L (A.drop (A.length - (L - 1)) ++ (w ++ A)) ++
              kmers L (A.drop (A.length - (L - 1)) ++ c₃) := by
    intro y w
    have ew : c₀ ++ A ++ y ++ A ++ w ++ A ++ c₃ =
        (c₀ ++ A) ++ (y ++ A) ++ (w ++ A) ++ c₃ := by simp [List.append_assoc]
    rw [ew, kmers_chain4 hL (le_length_append_right hA c₀) (le_length_append_right hA y)
      (le_length_append_right hA w)]
    simp only [drop_border_append hA]
  rw [key d₁ d₂, key d₂ d₁]
  exact perm_swap_middle _ _ _ _

end

end Cslib.Bioinformatics.Assembly.BlockExchangeKmers
