/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import CSLibExt.Bioinformatics.Indexing.MaximalRepeats
public import MathlibExt.Combinatorics.Words.BlockExchangeWindows
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Ukkonen's condition for shotgun sequencing, in its bridging form

A DNA sequence `s` of length `G` is read by reads of length `L`: the read starting at a
position `t` is the length-`L` subsequence `s_t^L`. A **repeat** of length `ℓ` is a subsequence
occurring at two positions `t₁ ≠ t₂` that is maximal, meaning the letters to the left of the two
occurrences differ and so do the letters to the right; this is
`Cslib.Bioinformatics.Indexing.MaximalRepeats.IsMaximalRepeatedPair`. A pair of repeats, one at
`t₁ < t₃` and one at `t₂ < t₄`, is **interleaved** when `t₁ < t₂ < t₃ < t₄`, and the length of
the pair is the length of the shorter repeat. A **triple repeat** is a subsequence occurring at
three positions whose three left letters are not all equal and whose three right letters are not
all equal. A read **bridges** a copy when it covers the copy together with at least one letter on
each side, that is, when the read starts in the interval of length `L - ℓ - 1` preceding the
copy.

The mechanism behind Ukkonen's condition is an exchange of the segments lying between the
repeats, carried out here by `MetaMathlibExt.windows_exchange_interleaved` and
`MetaMathlibExt.windows_exchange_triple` on the list of length-`L` windows, which is the list of
reads of the sequence at all starting positions and agrees with
`Cslib.Bioinformatics.Assembly.DeBruijn.kmers` (`kmers_eq_windows`).

At read lengths `L ≤ ℓ + 1`, no read can reach across a copy of a repeat of length `ℓ`, and the
exchange produces a second sequence of the same length with the same reads at every position,
with the same multiplicities: `exists_confusable_of_interleaved` for an interleaved pair whose
four copies are pairwise disjoint and lie inside the sequence, and
`exists_confusable_of_tripleRepeat` for a triple repeat with three pairwise disjoint copies whose
first two right letters differ. The likelihood of an observed read data set, under reads drawn
independently from the starting positions, is a function of that list of windows
(`readLikelihood`), so it is the same for the two sequences
(`exists_readLikelihood_eq_of_interleaved`) and no assembler can separate them. This is the
read-length bound `L > L_crit := max{ℓ_interleaved, ℓ_triple} + 1`.

For read lengths above that bound the same exchange still applies whenever every copy of the
repeats is unbridged, which is the bridging form of the condition recorded as a wanted statement
in `WantedExt.Biology.ComputationalBiology.ShotgunAssemblyBridgingWanted`. Its coverage
consequence is `reads_ge_of_error_prob_le`: when the longest interleaved pair stays unbridged
with probability `(p_ℓ^unbridged)²` and the error probability is then at least `1/2`, an error
probability at most `ε` forces `N ≥ G/(2 (L - ℓ - 1)) ln(1/(2ε))` reads.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsections
"Coverage bound" and "Ukkonen's condition".
-/

namespace Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen

@[expose] public section

open Cslib.Algorithms.Lean.StringMatching
open Cslib.Bioinformatics.Indexing.MaximalRepeats
open MetaMathlibExt (windows)

variable {α : Type*} {s A B : List α} {L t₁ t₂ t₃ t₄ : ℕ}

/-! ### Reads, bridging, and repeat patterns -/

/-- **Read of a sequence at a position.** The read of length `L` of the sequence `s` starting at
the zero-based position `t` is the length-`L` subsequence `s_t^L = (s.drop t).take L`; it is
shorter than `L` when fewer than `L` letters remain.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", where `s_t^ℓ` denotes the length-`ℓ` subsequence of `s` starting at the
position `t`. -/
def readAt (L t : ℕ) (s : List α) : List α := (s.drop t).take L

/-- **Bridged copy.** A copy of a length-`ℓ` subsequence at the zero-based position `c` is
bridged by the reads of length `L` starting at the positions listed in `T` when some read covers
the copy and at least one letter on each side of it: `t < c` and `c + ℓ < t + L` for some
`t ∈ T`, that is, `t` lies in the interval of length `L - ℓ - 1` that precedes the copy.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", Figure 5, where
a subsequence is bridged exactly when some read covers at least one base on both of its sides,
that is, arrives in the preceding interval of length `L - ℓ - 1`. -/
def IsBridged (L : ℕ) (T : List ℕ) (c ℓ : ℕ) : Prop := ∃ t ∈ T, t < c ∧ c + ℓ < t + L

/-- **Interleaved pair of maximal repeats.** The sequence `s` carries an interleaved pair of
maximal repeats `A` at `t₁, t₃` and `B` at `t₂, t₄` when `(t₁, t₃, A)` and `(t₂, t₄, B)` are
maximal repeated pairs of `s` and the four copies are pairwise disjoint and lie inside `s` in the
order `t₁ < t₂ < t₃ < t₄`, written here as `t₁ + |A| ≤ t₂`, `t₂ + |B| ≤ t₃`, `t₃ + |A| ≤ t₄` and
`t₄ + |B| ≤ |s|`.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", where a pair of repeats, one at `t₁ < t₃` and the second at `t₂ < t₄`, is
interleaved when `t₁ < t₂ < t₃ < t₄` or `t₂ < t₁ < t₄ < t₃`, drawn with disjoint copies in
Figure 4. -/
def IsInterleavedRepeatPair (s A B : List α) (t₁ t₂ t₃ t₄ : ℕ) : Prop :=
  IsMaximalRepeatedPair s t₁ t₃ A ∧ IsMaximalRepeatedPair s t₂ t₄ B ∧
    t₁ + A.length ≤ t₂ ∧ t₂ + B.length ≤ t₃ ∧ t₃ + A.length ≤ t₄ ∧ t₄ + B.length ≤ s.length

/-- **Triple repeat.** The sequence `s` carries a triple repeat `A` at `t₁, t₂, t₃` when `A`
occurs at the three positions, the three letters to the left of the occurrences are not all
equal, the three letters to the right are not all equal, and the three copies are pairwise
disjoint and lie inside `s` in the order `t₁ < t₂ < t₃`, written here as `t₁ + |A| ≤ t₂`,
`t₂ + |A| ≤ t₃` and `t₃ + |A| ≤ |s|`. A missing letter at either end of the sequence is the
virtual start or end character, `leftChar` and `rightChar` returning `none`.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", where a triple repeat of length `ℓ` occurs at `t₁, t₂, t₃` with
`s_{t₁}^ℓ = s_{t₂}^ℓ = s_{t₃}^ℓ` and neither `s(t₁-1) = s(t₂-1) = s(t₃-1)` nor
`s(t₁+ℓ) = s(t₂+ℓ) = s(t₃+ℓ)`. -/
def IsTripleRepeat (s A : List α) (t₁ t₂ t₃ : ℕ) : Prop :=
  MatchAt A s t₁ ∧ MatchAt A s t₂ ∧ MatchAt A s t₃ ∧
    ¬ (leftChar s t₁ = leftChar s t₂ ∧ leftChar s t₂ = leftChar s t₃) ∧
    ¬ (rightChar s A t₁ = rightChar s A t₂ ∧ rightChar s A t₂ = rightChar s A t₃) ∧
    t₁ + A.length ≤ t₂ ∧ t₂ + A.length ≤ t₃ ∧ t₃ + A.length ≤ s.length

section Decidable

-- Bridging quantifies over the listed read positions, so it is decidable.
instance decidableIsBridged (L : ℕ) (T : List ℕ) (c ℓ : ℕ) : Decidable (IsBridged L T c ℓ) := by
  unfold IsBridged
  infer_instance

variable [DecidableEq α]

-- Both repeat patterns are decidable conjunctions of matches, letter comparisons and bounds.
instance decidableIsInterleavedRepeatPair (s A B : List α) (t₁ t₂ t₃ t₄ : ℕ) :
    Decidable (IsInterleavedRepeatPair s A B t₁ t₂ t₃ t₄) := by
  unfold IsInterleavedRepeatPair
  infer_instance

instance decidableIsTripleRepeat (s A : List α) (t₁ t₂ t₃ : ℕ) :
    Decidable (IsTripleRepeat s A t₁ t₂ t₃) := by
  unfold IsTripleRepeat
  infer_instance

end Decidable

/-- **The reads of a sequence are its windows.** The list of the reads of length `L` of `s` at
every starting position, `Cslib.Bioinformatics.Assembly.DeBruijn.kmers L s`, is the list of
length-`L` windows `MetaMathlibExt.windows L s`.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", where the reads of a sequence are its length-`L` subsequences `s_t^L`. -/
theorem kmers_eq_windows (L : ℕ) (s : List α) :
    Cslib.Bioinformatics.Assembly.DeBruijn.kmers L s = windows L s := rfl

/-! ### Splitting a sequence at its repeated factors -/

private theorem exists_split {X : List α} {p : ℕ} (h : MatchAt X s p) :
    ∃ u v, s = u ++ (X ++ v) ∧ u.length = p ∧ v = s.drop (p + X.length) := by
  obtain ⟨hle, t, ht⟩ := h
  refine ⟨s.take p, t, ?_, ?_, ?_⟩
  · rw [ht, List.take_append_drop]
  · rw [List.length_take]; omega
  · rw [← List.drop_drop, ← ht, List.drop_left]

private theorem matchAt_drop {X : List α} {k r : ℕ} (h : MatchAt X s (k + r)) :
    MatchAt X (s.drop k) r := by
  obtain ⟨hle, hpre⟩ := h
  have hd : (s.drop k).drop r = s.drop (k + r) := by simp [List.drop_drop]
  exact ⟨by rw [List.length_drop]; omega, by rw [hd]; exact hpre⟩

private theorem head?_append_append {B : List α} (hB : B ≠ []) (y u v : List α) :
    (y ++ B ++ u).head? = (y ++ B ++ v).head? := by
  cases y with
  | nil =>
      cases B with
      | nil => exact absurd rfl hB
      | cons b bs => simp
  | cons a as => simp

private theorem getElem?_eq_head?_drop (s : List α) (n : ℕ) : s[n]? = (s.drop n).head? := by
  rw [List.head?_drop]

/-! ### Exchanging the segments between the repeats -/

/-- **A sequence with an interleaved pair of maximal repeats has a confusable partner.** Let the
sequence `s` carry an interleaved pair of maximal repeats `A` at `t₁, t₃` and `B` at `t₂, t₄`
with pairwise disjoint copies, and let the read length `L` satisfy `2 ≤ L`, `L ≤ |A| + 1` and
`L ≤ |B| + 1`, so that no read reaches across a copy. Then some sequence `s'` differs from `s`,
has the same length, and has the same reads at all starting positions with the same
multiplicities.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Figure 4 and Theorem 1, where the segments lying between two interleaved
repeats are swapped to produce another sequence of the same length. -/
theorem exists_confusable_of_interleaved (hL : 2 ≤ L) (hA : L ≤ A.length + 1)
    (hB : L ≤ B.length + 1) (h : IsInterleavedRepeatPair s A B t₁ t₂ t₃ t₄) :
    ∃ s' : List α, s' ≠ s ∧ s'.length = s.length ∧ (windows L s').Perm (windows L s) := by
  obtain ⟨⟨-, hA₁, hA₃, -, hrA⟩, ⟨-, hB₂, hB₄, -, -⟩, o₁, o₂, o₃, o₄⟩ := h
  have hBne : B ≠ [] := by
    intro hnil
    rw [hnil] at hB
    simp at hB
    omega
  obtain ⟨c₀, s₁, e₀, hc₀, hs₁⟩ := exists_split hA₁
  have hB₂' : MatchAt B s₁ (t₂ - (t₁ + A.length)) := by
    rw [hs₁]
    refine matchAt_drop ?_
    rwa [show t₁ + A.length + (t₂ - (t₁ + A.length)) = t₂ by omega]
  obtain ⟨x, s₂, e₁, hx, hs₂⟩ := exists_split hB₂'
  have hs₂' : s₂ = s.drop (t₂ + B.length) := by
    rw [hs₂, hs₁, List.drop_drop]
    congr 1
    omega
  have hA₃' : MatchAt A s₂ (t₃ - (t₂ + B.length)) := by
    rw [hs₂']
    refine matchAt_drop ?_
    rwa [show t₂ + B.length + (t₃ - (t₂ + B.length)) = t₃ by omega]
  obtain ⟨c₁, s₃, e₂, hc₁, hs₃⟩ := exists_split hA₃'
  have hs₃' : s₃ = s.drop (t₃ + A.length) := by
    rw [hs₃, hs₂', List.drop_drop]
    congr 1
    omega
  have hB₄' : MatchAt B s₃ (t₄ - (t₃ + A.length)) := by
    rw [hs₃']
    refine matchAt_drop ?_
    rwa [show t₃ + A.length + (t₄ - (t₃ + A.length)) = t₄ by omega]
  obtain ⟨z, c₂, e₃, hz, -⟩ := exists_split hB₄'
  have hdec : s = c₀ ++ A ++ x ++ B ++ c₁ ++ A ++ z ++ B ++ c₂ := by
    rw [e₀, e₁, e₂, e₃]
    simp [List.append_assoc]
  refine ⟨c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂, ?_, ?_, ?_⟩
  · -- the two sequences differ at the letter following the first copy of `A`
    intro heq
    have hlen : (c₀ ++ A).length = t₁ + A.length := by rw [List.length_append, hc₀]
    have hs : s.drop (t₁ + A.length) = x ++ B ++ (c₁ ++ A ++ z ++ B ++ c₂) := by
      rw [hdec, ← hlen]
      simp [List.append_assoc]
    have hs' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂).drop (t₁ + A.length) =
        z ++ B ++ (c₁ ++ A ++ x ++ B ++ c₂) := by
      rw [← hlen]
      simp [List.append_assoc]
    have hs₃'' : s.drop (t₃ + A.length) = z ++ B ++ c₂ := by
      rw [← hs₃', e₃]
      simp [List.append_assoc]
    have h₁ : rightChar s A t₁ = (x ++ B ++ (c₁ ++ A ++ z ++ B ++ c₂)).head? := by
      rw [rightChar, getElem?_eq_head?_drop, hs]
    have h₃ : rightChar s A t₃ = (z ++ B ++ c₂).head? := by
      rw [rightChar, getElem?_eq_head?_drop, hs₃'']
    rw [heq] at hs'
    rw [h₁, h₃] at hrA
    exact hrA (by rw [hs.symm.trans hs']; exact head?_append_append hBne z _ _)
  · rw [hdec]
    simp only [List.length_append]
    omega
  · rw [hdec]
    exact (MetaMathlibExt.windows_exchange_interleaved (by omega) (by omega) (by omega)
      c₀ x c₁ z c₂).symm

/-- **A sequence with a triple repeat has a confusable partner.** Let the sequence `s` carry a
triple repeat `A` at `t₁, t₂, t₃` with pairwise disjoint copies, let the letters following the
first two copies differ, and let the read length `L` satisfy `2 ≤ L` and `L ≤ |A| + 1`, so that
no read reaches across a copy. Then some sequence `s'` differs from `s`, has the same length, and
has the same reads at all starting positions with the same multiplicities.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Theorem 1 and the paragraph introducing triple repeats, where three
unbridged copies of a triple repeat allow the exchange analogous to that of Figure 4. -/
theorem exists_confusable_of_tripleRepeat (hL : 2 ≤ L) (hA : L ≤ A.length + 1)
    (h : IsTripleRepeat s A t₁ t₂ t₃) (hr : rightChar s A t₁ ≠ rightChar s A t₂) :
    ∃ s' : List α, s' ≠ s ∧ s'.length = s.length ∧ (windows L s').Perm (windows L s) := by
  obtain ⟨hA₁, hA₂, hA₃, -, -, o₁, o₂, o₃⟩ := h
  have hAne : A ≠ [] := by
    intro hnil
    rw [hnil] at hA
    simp at hA
    omega
  obtain ⟨c₀, s₁, e₀, hc₀, hs₁⟩ := exists_split hA₁
  have hA₂' : MatchAt A s₁ (t₂ - (t₁ + A.length)) := by
    rw [hs₁]
    refine matchAt_drop ?_
    rwa [show t₁ + A.length + (t₂ - (t₁ + A.length)) = t₂ by omega]
  obtain ⟨d₁, s₂, e₁, hd₁, hs₂⟩ := exists_split hA₂'
  have hs₂' : s₂ = s.drop (t₂ + A.length) := by
    rw [hs₂, hs₁, List.drop_drop]
    congr 1
    omega
  have hA₃' : MatchAt A s₂ (t₃ - (t₂ + A.length)) := by
    rw [hs₂']
    refine matchAt_drop ?_
    rwa [show t₂ + A.length + (t₃ - (t₂ + A.length)) = t₃ by omega]
  obtain ⟨d₂, c₃, e₂, hd₂, -⟩ := exists_split hA₃'
  have hdec : s = c₀ ++ A ++ d₁ ++ A ++ d₂ ++ A ++ c₃ := by
    rw [e₀, e₁, e₂]
    simp [List.append_assoc]
  refine ⟨c₀ ++ A ++ d₂ ++ A ++ d₁ ++ A ++ c₃, ?_, ?_, ?_⟩
  · -- the two sequences differ at the letter following the first copy of `A`
    intro heq
    have hlen : (c₀ ++ A).length = t₁ + A.length := by rw [List.length_append, hc₀]
    have hs : s.drop (t₁ + A.length) = d₁ ++ A ++ (d₂ ++ A ++ c₃) := by
      rw [hdec, ← hlen]
      simp [List.append_assoc]
    have hs' : (c₀ ++ A ++ d₂ ++ A ++ d₁ ++ A ++ c₃).drop (t₁ + A.length) =
        d₂ ++ A ++ (d₁ ++ A ++ c₃) := by
      rw [← hlen]
      simp [List.append_assoc]
    have hs₂'' : s.drop (t₂ + A.length) = d₂ ++ A ++ c₃ := by
      rw [← hs₂', e₂]
      simp [List.append_assoc]
    have h₁ : rightChar s A t₁ = (d₁ ++ A ++ (d₂ ++ A ++ c₃)).head? := by
      rw [rightChar, getElem?_eq_head?_drop, hs]
    have h₂ : rightChar s A t₂ = (d₂ ++ A ++ c₃).head? := by
      rw [rightChar, getElem?_eq_head?_drop, hs₂'']
    rw [heq] at hs'
    rw [h₁, h₂] at hr
    exact hr (by rw [hs.symm.trans hs']; exact head?_append_append hAne d₂ _ _)
  · rw [hdec]
    simp only [List.length_append]
    omega
  · rw [hdec]
    exact (MetaMathlibExt.windows_exchange_triple (by omega) (by omega) c₀ d₁ d₂ c₃).symm

/-! ### Likelihood of the observed reads -/

/-- **Likelihood of an observed read data set.** Reads of length `L` are drawn independently,
each from a starting position chosen uniformly among the `|s| + 1 - L` positions at which a
length-`L` read fits in the sequence `s`, so the likelihood of observing the reads listed in
`R`, in order, is the product over `r ∈ R` of the number of positions of `s` carrying the read
`r`, divided by `|s| + 1 - L`. The value is `0` when some read of `R` does not occur in `s`, and
the empty product `1` when `R` is empty.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Problem statement", where `N`
noiseless reads of a fixed length `L` are drawn uniformly and independently from the sequence,
and Section "Lower bounds", subsection "Ukkonen's condition", which compares the likelihood of
observing the reads under two sequences. -/
noncomputable def readLikelihood [DecidableEq α] (L : ℕ) (s : List α) (R : List (List α)) : ℝ :=
  (R.map fun r => ((windows L s).count r : ℝ) / ((s.length + 1 - L : ℕ) : ℝ)).prod

/-- **Sequences with the same windows have the same read likelihood.** If two sequences have the
same length and the same list of length-`L` windows up to order, every read data set has the same
likelihood under both.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Theorem 1, whose conclusion is that the likelihood of observing the reads
is the same under the two sequences. -/
theorem readLikelihood_eq_of_windows_perm [DecidableEq α] {s s' : List α}
    (hlen : s'.length = s.length) (hperm : (windows L s').Perm (windows L s))
    (R : List (List α)) : readLikelihood L s' R = readLikelihood L s R := by
  unfold readLikelihood
  congr 1
  refine List.map_congr_left fun r _ => ?_
  rw [hperm.count_eq, hlen]

/-- **Below the critical read length an interleaved pair makes two sequences equally likely.**
Under the hypotheses of `exists_confusable_of_interleaved`, the confusable sequence `s'` gives
every read data set exactly the likelihood it has under `s`, so no reconstruction can prefer one
sequence to the other, and a reconstruction that must choose between them errs with probability
at least `1/2`.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Theorem 1 and the sentence that reconstruction is not possible for read
lengths below `L_crit`. -/
theorem exists_readLikelihood_eq_of_interleaved [DecidableEq α] (hL : 2 ≤ L)
    (hA : L ≤ A.length + 1) (hB : L ≤ B.length + 1)
    (h : IsInterleavedRepeatPair s A B t₁ t₂ t₃ t₄) :
    ∃ s' : List α, s' ≠ s ∧ s'.length = s.length ∧
      ∀ R : List (List α), readLikelihood L s' R = readLikelihood L s R := by
  obtain ⟨s', hne, hlen, hperm⟩ := exists_confusable_of_interleaved hL hA hB h
  exact ⟨s', hne, hlen, fun R => readLikelihood_eq_of_windows_perm hlen hperm R⟩

/-! ### The coverage consequence -/

/-- **Probability that a copy is unbridged.** With `N` reads of length `L` whose starting points
form a Poisson process of rate `N / G` along a sequence of length `G`, a given copy of a
length-`ℓ` subsequence is unbridged exactly when no read starts in the preceding interval of
length `(L - ℓ - 1)⁺`, an event of probability `exp (-(N / G) (L - ℓ - 1)⁺)`.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Eq. (3) together with Figure 5. -/
noncomputable def unbridgedProb (N G L ℓ : ℝ) : ℝ := Real.exp (-(N / G) * max (L - ℓ - 1) 0)

/-- **Read-count lower bound from an unbridged interleaved pair.** Let the longest interleaved
pair have shorter repeat of length `ℓ`, let the read length satisfy `ℓ + 1 < L`, and let the
sequence length `G` and the tolerance `ε` be positive. The pair stays unbridged with probability
`(p_ℓ^unbridged)²`, and the error probability is then at least half of that, so an error
probability at most `ε` forces `G/(2 (L - ℓ - 1)) ln(1/(2ε)) ≤ N`.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Eq. (4) and the two sentences preceding it. -/
theorem reads_ge_of_error_prob_le {N G L ℓ ε : ℝ} (hG : 0 < G) (hd : 0 < L - ℓ - 1) (hε : 0 < ε)
    (h : (unbridgedProb N G L ℓ) ^ 2 / 2 ≤ ε) :
    G / (2 * (L - ℓ - 1)) * Real.log (1 / (2 * ε)) ≤ N := by
  have hsq : (unbridgedProb N G L ℓ) ^ 2 = Real.exp (2 * (-(N / G) * (L - ℓ - 1))) := by
    rw [unbridgedProb, max_eq_left hd.le, pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hsq] at h
  have h2 : (0 : ℝ) < 2 * ε := by linarith
  have hexp : Real.exp (2 * (-(N / G) * (L - ℓ - 1))) ≤ 2 * ε := by linarith
  have hlog : 2 * (-(N / G) * (L - ℓ - 1)) ≤ Real.log (2 * ε) := by
    rw [← Real.exp_log h2] at hexp
    exact Real.exp_le_exp.mp hexp
  have hd2 : (0 : ℝ) < 2 * (L - ℓ - 1) := by linarith
  have hkey : Real.log (1 / (2 * ε)) ≤ 2 * (N / G) * (L - ℓ - 1) := by
    rw [one_div, Real.log_inv]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hkey (le_of_lt (div_pos hG hd2))
  have heq : G / (2 * (L - ℓ - 1)) * (2 * (N / G) * (L - ℓ - 1)) = N := by
    have hGne : G ≠ 0 := hG.ne'
    have hdne : L - ℓ - 1 ≠ 0 := hd.ne'
    field_simp
  rwa [heq] at hmul

end

end Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
