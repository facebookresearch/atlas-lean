/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
public import Domains.Biology.ComputationalBiology.UniqueLmerAbundance

/-!
# An unbridged triple repeat leaves the observed reads unchanged

For a sequence `s` carrying a triple repeat `A` at the positions `t₁, t₂, t₃` with `A`
nonempty, pairwise disjoint copies inside `s`, and different letters following the first two
copies, and reads of length `L` with `2 ≤ L` starting at the positions listed in `T`, each
with its `L` letters inside `s` and none of the three copies bridged, exchanging the two gaps
between consecutive copies yields a sequence `s'` that differs from `s`, has the same length,
and carries the same reads in the same order: every read reappears at a mapped starting
position, each with its `L` letters inside `s'`.

The module holds the private read-start remapping `shiftT`, private block-drop lemmas, and
the proved wanted theorem `exists_confusable_of_unbridged_tripleRepeat`.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Theorem 1, for a triple repeat whose copies are all unbridged.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.ShotgunAssemblyBridgingExistsConfusableOfUnbridgedTripleRepeat

open Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
open Domains.Biology.ComputationalBiology.UniqueLmerAbundance (lmer)
open Cslib.Algorithms.Lean.StringMatching
open Cslib.Bioinformatics.Indexing.MaximalRepeats

/-- Read-start remapping for the gap exchange. Starts before the first copy and from the
third copy on are fixed; starts inside the first copy or gap move to the same offset inside
the second copy or gap of the exchanged sequence, and vice versa. Here `a` is the repeat
length and `e₂` the length of the second gap. -/
private def shiftT (t₁ t₂ t₃ a e₂ t : ℕ) : ℕ :=
  if t < t₁ then t
  else if t < t₁ + a then t₁ + a + e₂ + (t - t₁)
  else if t < t₂ then t₁ + a + e₂ + a + (t - (t₁ + a))
  else if t < t₂ + a then t₁ + (t - t₂)
  else if t < t₃ then t₁ + a + (t - (t₂ + a))
  else t

private theorem exists_split {α : Type*} {s X : List α} {p : ℕ} (h : MatchAt X s p) :
    ∃ u v, s = u ++ (X ++ v) ∧ u.length = p ∧ v = s.drop (p + X.length) := by
  obtain ⟨hle, t, ht⟩ := h
  refine ⟨s.take p, t, ?_, ?_, ?_⟩
  · rw [ht, List.take_append_drop]
  · rw [List.length_take]; omega
  · rw [← List.drop_drop, ← ht, List.drop_left]

private theorem matchAt_drop {α : Type*} {s X : List α} {k r : ℕ}
    (h : MatchAt X s (k + r)) : MatchAt X (s.drop k) r := by
  obtain ⟨hle, hpre⟩ := h
  have hd : (s.drop k).drop r = s.drop (k + r) := by simp [List.drop_drop]
  exact ⟨by rw [List.length_drop]; omega, by rw [hd]; exact hpre⟩

private theorem take_chain2 {α : Type*} (p q r : List α) {L : ℕ}
    (h : L ≤ (p ++ q).length) : (p ++ (q ++ r)).take L = (p ++ q).take L := by
  rw [← List.append_assoc p q r, List.take_append_of_le_length h]

private theorem take_chain3 {α : Type*} (p q w r : List α) {L : ℕ}
    (h : L ≤ (((p ++ q) ++ w)).length) :
    (p ++ (q ++ (w ++ r))).take L = (((p ++ q) ++ w)).take L := by
  rw [← List.append_assoc p q _, ← List.append_assoc (p ++ q) w _,
    List.take_append_of_le_length h]

private theorem le_of_not_bridged {T : List ℕ} {L c a t : ℕ}
    (hb : ¬ IsBridged L T c a) (ht : t ∈ T) (hlt : t < c) : t + L ≤ c + a := by
  by_contra hcon
  have hlt' : c + a < t + L := by omega
  exact hb ⟨t, ht, hlt, hlt'⟩

private theorem head?_append_right {α : Type*} {B : List α} (hB : B ≠ [])
    (y u v : List α) : (y ++ (B ++ u)).head? = (y ++ (B ++ v)).head? := by
  cases y with
  | nil =>
      cases B with
      | nil => exact absurd rfl hB
      | cons b bs => simp
  | cons a as => simp

/-- If dropping the first `n` letters of `l` leaves `X ++ R`, then for `j ≤ X.length`
dropping the first `n + j` letters leaves `X.drop j ++ R`. -/
private theorem drop_add_of_drop_eq {α : Type*} {l X R : List α} {n j : ℕ}
    (h : l.drop n = X ++ R) (hj : j ≤ X.length) : l.drop (n + j) = X.drop j ++ R := by
  rw [← List.drop_drop, h, List.drop_append_of_le_length hj]

/-- The reads of length `L` at position `i` of `S` and at position `j` of `s` are equal when
what remains of `S` after `i` letters is `P ++ (Q ++ R')`, what remains of `s` after `j`
letters is `P ++ (Q ++ R)`, and `L ≤ (P ++ Q).length`. -/
private theorem lmer_eq_of_drop_eq {α : Type*} {S s P Q R R' : List α} {L i j : ℕ}
    (h : S.drop i = P ++ (Q ++ R')) (h' : s.drop j = P ++ (Q ++ R))
    (hX : L ≤ (P ++ Q).length) : lmer L S i = lmer L s j := by
  unfold lmer
  rw [h, h', take_chain2 _ _ _ hX, take_chain2 _ _ _ hX]

/-- **An unbridged triple repeat leaves the observed reads unchanged (Theorem 1).** Let the
sequence `s` carry a triple repeat `A` at the positions `t₁, t₂, t₃`, with `A` nonempty, the
three copies pairwise disjoint and inside `s`, and the letters following the first two copies
different; let the reads have length `L` with `2 ≤ L`, start at the positions listed in `T`, and
each have its `L` letters inside `s`; and let none of the three copies be bridged by those
reads. Then some sequence `s'` differs from `s`, has the same length, and carries the same
reads: there are as many starting positions in `s'` as there are in `T`, each with its `L`
letters inside `s'`, at which the reads are exactly those observed in `s`, in the same order.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Theorem 1, for a triple repeat whose copies are all unbridged. -/
public theorem exists_confusable_of_unbridged_tripleRepeat {α : Type*} {s A : List α}
    {L t₁ t₂ t₃ : ℕ} (T : List ℕ) (hL : 2 ≤ L) (hT : ∀ t ∈ T, t + L ≤ s.length)
    (hA : A ≠ []) (h : IsTripleRepeat s A t₁ t₂ t₃)
    (hr : Cslib.Bioinformatics.Indexing.MaximalRepeats.rightChar s A t₁ ≠
      Cslib.Bioinformatics.Indexing.MaximalRepeats.rightChar s A t₂)
    (hb₁ : ¬ IsBridged L T t₁ A.length) (hb₂ : ¬ IsBridged L T t₂ A.length)
    (hb₃ : ¬ IsBridged L T t₃ A.length) :
    ∃ s' : List α, s' ≠ s ∧ s'.length = s.length ∧
      ∃ T' : List ℕ, T'.length = T.length ∧ (∀ t' ∈ T', t' + L ≤ s'.length) ∧
        T'.map (fun t => lmer L s' t) = T.map (fun t => lmer L s t) := by
  have _ := hL
  obtain ⟨hA₁, hA₂, hA₃, -, -, o₁, o₂, o₃⟩ := h
  have ha : 0 < A.length := by
    cases A with
    | nil => exact absurd rfl hA
    | cons _ _ => simp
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
  set S' : List α := c₀ ++ (A ++ (d₂ ++ (A ++ (d₁ ++ (A ++ c₃))))) with hS'
  have hlen : S'.length = s.length := by
    rw [hS', hdec]
    simp only [List.length_append]
    omega
  have e_drop_t₁ : s.drop t₁ = A ++ (d₁ ++ (A ++ (d₂ ++ (A ++ c₃)))) := by
    rw [e₀, ← hc₀, List.drop_left, e₁, e₂]
  have e_drop_q₁ : s.drop (t₁ + A.length) = d₁ ++ (A ++ (d₂ ++ (A ++ c₃))) := by
    simpa using drop_add_of_drop_eq e_drop_t₁ le_rfl
  have h2eq : t₂ = (t₁ + A.length) + d₁.length := by omega
  have e_drop_t₂ : s.drop t₂ = A ++ (d₂ ++ (A ++ c₃)) := by
    simpa [← h2eq] using drop_add_of_drop_eq e_drop_q₁ le_rfl
  have e_drop_q₂ : s.drop (t₂ + A.length) = d₂ ++ (A ++ c₃) := by
    simpa using drop_add_of_drop_eq e_drop_t₂ le_rfl
  have h3eq : t₃ = (t₂ + A.length) + d₂.length := by omega
  have e_drop_t₃ : s.drop t₃ = A ++ c₃ := by
    simpa [← h3eq] using drop_add_of_drop_eq e_drop_q₂ le_rfl
  have e'_drop_t₁ : S'.drop t₁ = A ++ (d₂ ++ (A ++ (d₁ ++ (A ++ c₃)))) := by
    rw [hS', ← hc₀, List.drop_left]
  have e'_drop_q₁ : S'.drop (t₁ + A.length) = d₂ ++ (A ++ (d₁ ++ (A ++ c₃))) := by
    simpa using drop_add_of_drop_eq e'_drop_t₁ le_rfl
  have e'_drop_t₂' : S'.drop (t₁ + A.length + d₂.length)
      = A ++ (d₁ ++ (A ++ c₃)) := by
    simpa using drop_add_of_drop_eq e'_drop_q₁ le_rfl
  have e'_drop_mid2 : S'.drop (t₁ + A.length + d₂.length + A.length)
      = d₁ ++ (A ++ c₃) := by
    simpa using drop_add_of_drop_eq e'_drop_t₂' le_rfl
  have ht₃' : t₃ = t₁ + A.length + d₂.length + A.length + d₁.length := by omega
  have e'_drop_t₃ : S'.drop t₃ = A ++ c₃ := by
    simpa [← ht₃'] using drop_add_of_drop_eq e'_drop_mid2 le_rfl
  refine ⟨S', ?_, hlen, ?_⟩
  · -- The exchanged sequence differs at the letter following the first copy.
    intro heq
    have h₂ : rightChar s A t₂ = ((d₂ ++ (A ++ c₃))).head? := by
      rw [rightChar, ← List.head?_drop, e_drop_q₂]
    have hS : S'[t₁ + A.length]? = ((d₂ ++ (A ++ (d₁ ++ (A ++ c₃))))).head? := by
      rw [← List.head?_drop, e'_drop_q₁]
    have hhead : ((d₂ ++ (A ++ (d₁ ++ (A ++ c₃))))).head?
        = ((d₂ ++ (A ++ c₃))).head? :=
      head?_append_right hA d₂ _ _
    have hiff : s[t₁ + A.length]? = rightChar s A t₁ := by rw [rightChar]
    rw [heq] at hS
    exact hr ((hiff.symm.trans (hS.trans hhead)).trans h₂.symm)
  · -- Every read reappears at its mapped starting position.
    have caseA : ∀ t ∈ T, t < t₁ →
        (shiftT t₁ t₂ t₃ A.length d₂.length t) + L ≤ S'.length ∧
          lmer L S' (shiftT t₁ t₂ t₃ A.length d₂.length t) = lmer L s t := by
      intro t ht ht1
      unfold shiftT
      rw [ite_eq_left ht1]
      have b1 : t + L ≤ t₁ + A.length := le_of_not_bridged hb₁ ht ht1
      have htle_c0 : t ≤ c₀.length := by omega
      have esR : s.drop t = (c₀.drop t) ++ (A ++ s₁) := by
        rw [e₀, List.drop_append_of_le_length htle_c0]
      have esR' : S'.drop t
          = (c₀.drop t) ++ (A ++ (d₂ ++ (A ++ (d₁ ++ (A ++ c₃))))) := by
        rw [hS', List.drop_append_of_le_length htle_c0]
      have hX : L ≤ (((c₀.drop t) ++ A)).length := by
        simp only [List.length_append, List.length_drop]
        omega
      have hbound : t + L ≤ S'.length := by
        rw [hlen]
        exact hT t ht
      exact ⟨hbound, lmer_eq_of_drop_eq esR' esR hX⟩
    have caseB : ∀ t ∈ T, ¬ t < t₁ → t < t₁ + A.length →
        (shiftT t₁ t₂ t₃ A.length d₂.length t) + L ≤ S'.length ∧
          lmer L S' (shiftT t₁ t₂ t₃ A.length d₂.length t) = lmer L s t := by
      intro t ht h1 h2
      unfold shiftT
      rw [ite_eq_right h1, ite_eq_left h2]
      have hjle : t - t₁ ≤ A.length := by omega
      have ht2 : t < t₂ := by omega
      have b2 : t + L ≤ t₂ + A.length := le_of_not_bridged hb₂ ht ht2
      have esR : s.drop t
          = ((A.drop (t - t₁)) ++ d₁) ++ (A ++ (d₂ ++ (A ++ c₃))) := by
        rw [List.append_assoc, ← drop_add_of_drop_eq e_drop_t₁ hjle,
          Nat.add_sub_cancel' (Nat.not_lt.mp h1)]
      have esR' : S'.drop (t₁ + A.length + d₂.length + (t - t₁))
          = ((A.drop (t - t₁)) ++ d₁) ++ (A ++ c₃) := by
        rw [List.append_assoc, drop_add_of_drop_eq e'_drop_t₂' hjle]
      have hX : L ≤ ((((A.drop (t - t₁)) ++ d₁) ++ A)).length := by
        simp only [List.length_append, List.length_drop]
        omega
      have hbound : (t₁ + A.length + d₂.length + (t - t₁)) + L ≤ S'.length := by
        rw [hlen]
        omega
      exact ⟨hbound, lmer_eq_of_drop_eq esR' esR hX⟩
    have caseC : ∀ t ∈ T, ¬ t < t₁ → ¬ t < t₁ + A.length → t < t₂ →
        (shiftT t₁ t₂ t₃ A.length d₂.length t) + L ≤ S'.length ∧
          lmer L S' (shiftT t₁ t₂ t₃ A.length d₂.length t) = lmer L s t := by
      intro t ht h1 h2 h3
      unfold shiftT
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
      have hkle : t - (t₁ + A.length) ≤ d₁.length := by omega
      have b2 : t + L ≤ t₂ + A.length := le_of_not_bridged hb₂ ht h3
      have esR : s.drop t
          = (d₁.drop (t - (t₁ + A.length))) ++ (A ++ (d₂ ++ (A ++ c₃))) := by
        rw [← drop_add_of_drop_eq e_drop_q₁ hkle, Nat.add_sub_cancel' (Nat.not_lt.mp h2)]
      have esR' : S'.drop (t₁ + A.length + d₂.length + A.length + (t - (t₁ + A.length)))
          = (d₁.drop (t - (t₁ + A.length))) ++ (A ++ c₃) :=
        drop_add_of_drop_eq e'_drop_mid2 hkle
      have hX : L ≤ (((d₁.drop (t - (t₁ + A.length))) ++ A)).length := by
        simp only [List.length_append, List.length_drop]
        omega
      have hbound : (t₁ + A.length + d₂.length + A.length + (t - (t₁ + A.length))) + L
          ≤ S'.length := by
        rw [hlen]
        omega
      exact ⟨hbound, lmer_eq_of_drop_eq esR' esR hX⟩
    have caseD : ∀ t ∈ T, ¬ t < t₁ → ¬ t < t₁ + A.length → ¬ t < t₂ → t < t₂ + A.length →
        (shiftT t₁ t₂ t₃ A.length d₂.length t) + L ≤ S'.length ∧
          lmer L S' (shiftT t₁ t₂ t₃ A.length d₂.length t) = lmer L s t := by
      intro t ht h1 h2 h3 h4
      unfold shiftT
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
      have hjle : t - t₂ ≤ A.length := by omega
      have ht3 : t < t₃ := by omega
      have b3 : t + L ≤ t₃ + A.length := le_of_not_bridged hb₃ ht ht3
      have esR : s.drop t
          = ((A.drop (t - t₂)) ++ d₂) ++ (A ++ c₃) := by
        rw [List.append_assoc, ← drop_add_of_drop_eq e_drop_t₂ hjle,
          Nat.add_sub_cancel' (Nat.not_lt.mp h3)]
      have esR' : S'.drop (t₁ + (t - t₂))
          = ((A.drop (t - t₂)) ++ d₂) ++ (A ++ (d₁ ++ (A ++ c₃))) := by
        rw [List.append_assoc, drop_add_of_drop_eq e'_drop_t₁ hjle]
      have hX : L ≤ ((((A.drop (t - t₂)) ++ d₂) ++ A)).length := by
        simp only [List.length_append, List.length_drop]
        omega
      have hbound : (t₁ + (t - t₂)) + L ≤ S'.length := by
        rw [hlen]
        omega
      exact ⟨hbound, lmer_eq_of_drop_eq esR' esR hX⟩
    have caseE : ∀ t ∈ T, ¬ t < t₁ → ¬ t < t₁ + A.length → ¬ t < t₂ → ¬ t < t₂ + A.length →
        t < t₃ →
        (shiftT t₁ t₂ t₃ A.length d₂.length t) + L ≤ S'.length ∧
          lmer L S' (shiftT t₁ t₂ t₃ A.length d₂.length t) = lmer L s t := by
      intro t ht h1 h2 h3 h4 h5
      unfold shiftT
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]
      have hkle : t - (t₂ + A.length) ≤ d₂.length := by omega
      have b3 : t + L ≤ t₃ + A.length := le_of_not_bridged hb₃ ht h5
      have esR : s.drop t
          = (d₂.drop (t - (t₂ + A.length))) ++ (A ++ c₃) := by
        rw [← drop_add_of_drop_eq e_drop_q₂ hkle, Nat.add_sub_cancel' (Nat.not_lt.mp h4)]
      have esR' : S'.drop (t₁ + A.length + (t - (t₂ + A.length)))
          = (d₂.drop (t - (t₂ + A.length))) ++ (A ++ (d₁ ++ (A ++ c₃))) :=
        drop_add_of_drop_eq e'_drop_q₁ hkle
      have hX : L ≤ (((d₂.drop (t - (t₂ + A.length))) ++ A)).length := by
        simp only [List.length_append, List.length_drop]
        omega
      have hbound : (t₁ + A.length + (t - (t₂ + A.length))) + L ≤ S'.length := by
        rw [hlen]
        omega
      exact ⟨hbound, lmer_eq_of_drop_eq esR' esR hX⟩
    have caseF : ∀ t ∈ T, ¬ t < t₁ → ¬ t < t₁ + A.length → ¬ t < t₂ → ¬ t < t₂ + A.length →
        ¬ t < t₃ →
        (shiftT t₁ t₂ t₃ A.length d₂.length t) + L ≤ S'.length ∧
          lmer L S' (shiftT t₁ t₂ t₃ A.length d₂.length t) = lmer L s t := by
      intro t ht h1 h2 h3 h4 h5
      unfold shiftT
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]
      have ht_eq : t = t₃ + (t - t₃) := by omega
      have es : S'.drop t = s.drop t := by
        rw [ht_eq, ← List.drop_drop, ← List.drop_drop, e_drop_t₃, e'_drop_t₃]
      have hbound : t + L ≤ S'.length := by
        rw [hlen]
        exact hT t ht
      constructor
      · exact hbound
      · unfold lmer
        rw [es]
    have key : ∀ t ∈ T, (shiftT t₁ t₂ t₃ A.length d₂.length t) + L ≤ S'.length ∧
        lmer L S' (shiftT t₁ t₂ t₃ A.length d₂.length t) = lmer L s t := by
      intro t ht
      by_cases h1 : t < t₁
      · exact caseA t ht h1
      · by_cases h2 : t < t₁ + A.length
        · exact caseB t ht h1 h2
        · by_cases h3 : t < t₂
          · exact caseC t ht h1 h2 h3
          · by_cases h4 : t < t₂ + A.length
            · exact caseD t ht h1 h2 h3 h4
            · by_cases h5 : t < t₃
              · exact caseE t ht h1 h2 h3 h4 h5
              · exact caseF t ht h1 h2 h3 h4 h5
    refine ⟨T.map (shiftT t₁ t₂ t₃ A.length d₂.length), List.length_map _, ?_, ?_⟩
    · intro t' ht'
      rw [List.mem_map] at ht'
      obtain ⟨t, htT, rfl⟩ := ht'
      exact (key t htT).1
    · rw [List.map_map]
      apply List.map_congr_left
      intro t htT
      exact (key t htT).2

end Domains.Biology.ComputationalBiology.ShotgunAssemblyBridgingExistsConfusableOfUnbridgedTripleRepeat

end
