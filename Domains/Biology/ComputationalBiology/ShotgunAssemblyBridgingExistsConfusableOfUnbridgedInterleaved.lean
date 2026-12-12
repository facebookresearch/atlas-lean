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
# Unbridged interleaved repeats leave the observed reads unchanged

Let the sequence `s` carry an interleaved pair of maximal repeats `A` at the positions `t₁, t₃`
and `B` at the positions `t₂, t₄`, with both factors nonempty and the four copies pairwise
disjoint and inside `s`; let the reads have length `L` with `2 ≤ L`, start at the positions
listed in `T`, and each have its `L` letters inside `s`; and let none of the four copies be
bridged by those reads. Then some sequence `s'` differs from `s`, has the same length, and
carries the same reads: there are as many starting positions in `s'` as there are in `T`, each
with its `L` letters inside `s'`, at which the reads are exactly those observed in `s`, in the
same order.

The proof exchanges the middle segments `x` (between the first copies of `A` and `B`) and `z`
(between the second copies), giving `s'`, which differs from `s` after the first copy of `A`
since the two right letters of `A` differ. Each read starts in one of the nine blocks of `s`;
where a copy lies strictly to its right, that copy stays unbridged, so the read ends no later
than the copy; in every case the read reappears, letter for letter, at the matching block of
`s'`. Choosing one image position per read gives the list `T'`.

This module proves `exists_confusable_of_unbridged_interleaved`, formerly stated as a wanted
theorem in `WantedExt.Biology.ComputationalBiology.ShotgunAssemblyBridgingWanted`, which
re-exports this module.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Theorem 1 with Figures 4 and 5.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.ShotgunAssemblyBridgingExistsConfusableOfUnbridgedInterleaved

open Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
open Domains.Biology.ComputationalBiology.UniqueLmerAbundance (lmer)
open Cslib.Algorithms.Lean.StringMatching
open Cslib.Bioinformatics.Indexing.MaximalRepeats

-- A match splits the sequence into the prefix before it, the pattern, and the rest.
private theorem exists_split {α : Type*} {s X : List α} {p : ℕ} (h : MatchAt X s p) :
    ∃ u v, s = u ++ (X ++ v) ∧ u.length = p ∧ v = s.drop (p + X.length) := by
  obtain ⟨hle, hpref⟩ := h
  obtain ⟨rest, hr⟩ := hpref
  refine ⟨s.take p, rest, ?_, ?_, ?_⟩
  · rw [hr, List.take_append_drop]
  · rw [List.length_take]
    omega
  · have h2 := congrArg (List.drop X.length) hr
    rw [List.drop_drop, List.drop_left] at h2
    exact h2

-- A match past a dropped prefix is a match in the dropped sequence.
private theorem matchAt_drop {α : Type*} {s X : List α} {k r : ℕ} (h : MatchAt X s (k + r)) :
    MatchAt X (s.drop k) r := by
  obtain ⟨hle, hpref⟩ := h
  have hd : (s.drop k).drop r = s.drop (k + r) := by rw [List.drop_drop]
  refine ⟨?_, ?_⟩
  · rw [List.length_drop]
    omega
  · rw [hd]
    exact hpref

-- Two lists sharing a nonempty head prefix have the same head.
private theorem head?_append_append {α : Type*} {B : List α} (hB : B ≠ []) (y u v : List α) :
    (y ++ B ++ u).head? = (y ++ B ++ v).head? := by
  rw [List.head?_append_of_ne_nil (y ++ B) (by simp [hB]),
    List.head?_append_of_ne_nil (y ++ B) (by simp [hB])]

-- Dropping `d` past a block boundary exposes the next block.
private theorem drop_of_concat {α : Type*} {s P Q₁ Q₂ : List α} {b d : ℕ}
    (hdec : s = P ++ (Q₁ ++ Q₂)) (hlen : P.length = b) (hd : d ≤ Q₁.length) :
    s.drop (b + d) = (Q₁.drop d) ++ Q₂ := by
  have h0 := List.drop_append_of_le_length (l₁ := P) (l₂ := Q₁ ++ Q₂) le_rfl
  have h1 : (P ++ (Q₁ ++ Q₂)).drop P.length = Q₁ ++ Q₂ := by
    rw [h0, List.drop_length, List.nil_append]
  rw [hdec, ← List.drop_drop, ← hlen, h1,
    List.drop_append_of_le_length (l₁ := Q₁) (l₂ := Q₂) hd]

-- Two lists sharing a prefix of length at least `L` have equal `L`-takes.
private theorem take_of_shared {α : Type*} {D D' U V₁ V₂ : List α} {L : ℕ}
    (hD : D = U ++ V₁) (hD' : D' = U ++ V₂) (hL : L ≤ U.length) :
    D.take L = D'.take L := by
  rw [hD, hD', List.take_append_of_le_length hL, List.take_append_of_le_length hL]

-- A read starting left of an unbridged copy ends no later than the copy.
private theorem unbridged_le {T : List ℕ} {L c ℓ t : ℕ}
    (hb : ¬ IsBridged L T c ℓ) (ht : t ∈ T) (hlt : t < c) : t + L ≤ c + ℓ := by
  by_contra hcon
  exact hb ⟨t, ht, hlt, not_le.mp hcon⟩

-- The frozen statement's hL and hA are not used by the proof; this keeps their unused-variable
-- warnings off.
set_option linter.unusedVariables false in
/-- **Unbridged interleaved repeats leave the observed reads unchanged (Theorem 1).** Let the
sequence `s` carry an interleaved pair of maximal repeats `A` at the positions `t₁, t₃` and `B`
at the positions `t₂, t₄`, with both factors nonempty and the four copies pairwise disjoint and
inside `s`; let the reads have length `L` with `2 ≤ L`, start at the positions listed in `T`,
and each have its `L` letters inside `s`; and let none of the four copies be bridged by those
reads. Then some sequence `s'` differs from `s`, has the same length, and carries the same
reads: there are as many starting positions in `s'` as there are in `T`, each with its `L`
letters inside `s'`, at which the reads are exactly those observed in `s`, in the same order.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Theorem 1, for a pair of interleaved repeats whose copies are all
unbridged. -/
public theorem exists_confusable_of_unbridged_interleaved {α : Type*} {s A B : List α}
    {L t₁ t₂ t₃ t₄ : ℕ} (T : List ℕ) (hL : 2 ≤ L) (hT : ∀ t ∈ T, t + L ≤ s.length)
    (hA : A ≠ []) (hB : B ≠ []) (h : IsInterleavedRepeatPair s A B t₁ t₂ t₃ t₄)
    (hb₁ : ¬ IsBridged L T t₁ A.length) (hb₃ : ¬ IsBridged L T t₃ A.length)
    (hb₂ : ¬ IsBridged L T t₂ B.length) (hb₄ : ¬ IsBridged L T t₄ B.length) :
    ∃ s' : List α, s' ≠ s ∧ s'.length = s.length ∧
      ∃ T' : List ℕ, T'.length = T.length ∧ (∀ t' ∈ T', t' + L ≤ s'.length) ∧
        T'.map (fun t => lmer L s' t) = T.map (fun t => lmer L s t) := by
  obtain ⟨⟨_, hA₁, hA₃, _, hrA⟩, ⟨_, hB₂, hB₄, _, _⟩, o₁, o₂, o₃, o₄⟩ := h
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
  have hlenS := congrArg List.length hdec
  simp only [List.length_append] at hlenS
  have hs'len : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂).length = s.length := by
    rw [hdec]
    simp only [List.length_append]
    omega
  -- the two sequences differ at the letter following the first copy of `A`
  have hne : c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂ ≠ s := by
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
      rw [rightChar, ← List.head?_drop, hs]
    have h₃ : rightChar s A t₃ = (z ++ B ++ c₂).head? := by
      rw [rightChar, ← List.head?_drop, hs₃'']
    rw [heq] at hs'
    rw [h₁, h₃] at hrA
    exact hrA (by rw [hs.symm.trans hs']; exact head?_append_append hB z _ _)
  have perRead : ∀ t ∈ T, ∃ t', t' + L ≤ (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂).length ∧
      lmer L (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂) t' = lmer L s t := by
    intro t ht
    have htL := hT t ht
    rcases lt_or_ge t t₁ with hc₀'|hc₀'
    · -- reads starting before the first copy see only the shared prefix
      have hbnd : t + L ≤ t₁ + A.length := unbridged_le hb₁ ht hc₀'
      refine ⟨t, ?_, ?_⟩
      · rw [hs'len]
        omega
      · simp only [lmer]
        have hle0 : t ≤ c₀.length := by omega
        have hdec0 : s = c₀ ++ (A ++ (x ++ B ++ c₁ ++ A ++ z ++ B ++ c₂)) := by
          rw [hdec]
          simp [List.append_assoc]
        have eS : s.drop t = (c₀.drop t) ++ (A ++ (x ++ B ++ c₁ ++ A ++ z ++ B ++ c₂)) := by
          rw [hdec0, List.drop_append_of_le_length hle0]
        have hdec0' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂)
            = c₀ ++ (A ++ (z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂)) := by
          simp [List.append_assoc]
        have eS' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂).drop t
            = (c₀.drop t) ++ (A ++ (z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂)) := by
          rw [hdec0', List.drop_append_of_le_length hle0]
        have hU : L ≤ ((c₀.drop t) ++ A).length := by
          simp only [List.length_append, List.length_drop]
          omega
        have eSU : s.drop t
            = ((c₀.drop t) ++ A) ++ (x ++ B ++ c₁ ++ A ++ z ++ B ++ c₂) := by
          rw [eS]
          simp [List.append_assoc]
        have eSU' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂).drop t
            = ((c₀.drop t) ++ A) ++ (z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂) := by
          rw [eS']
          simp [List.append_assoc]
        exact take_of_shared eSU' eSU hU
    · rcases lt_or_ge t (t₁ + A.length) with hc₁'|hc₁'
      · -- reads starting in the first copy of `A` reappear at the second copy
        obtain ⟨d, rfl⟩ : ∃ d, t = t₁ + d := ⟨t - t₁, by omega⟩
        have hbnd : t₁ + d + L ≤ t₂ + B.length := unbridged_le hb₂ ht (by omega)
        refine ⟨(t₁ + A.length + z.length + B.length + c₁.length) + d, ?_, ?_⟩
        · rw [hs'len]
          omega
        · simp only [lmer]
          have hdC : d ≤ A.length := by omega
          have hdecC : s = c₀ ++ (A ++ (x ++ B ++ c₁ ++ A ++ z ++ B ++ c₂)) := by
            rw [hdec]
            simp [List.append_assoc]
          have hlenC : c₀.length = t₁ := hc₀
          have eS := drop_of_concat hdecC hlenC hdC
          have hdecC' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂)
              = (c₀ ++ A ++ z ++ B ++ c₁) ++ (A ++ (x ++ B ++ c₂)) := by
            simp [List.append_assoc]
          have hlenC' : (c₀ ++ A ++ z ++ B ++ c₁).length
              = t₁ + A.length + z.length + B.length + c₁.length := by
            simp only [List.length_append]
            omega
          have eS' := drop_of_concat hdecC' hlenC' hdC
          have hU : L ≤ ((A.drop d) ++ x ++ B).length := by
            simp only [List.length_append, List.length_drop]
            omega
          have eSU : s.drop (t₁ + d)
              = ((A.drop d) ++ x ++ B) ++ (c₁ ++ A ++ z ++ B ++ c₂) := by
            rw [eS]
            simp [List.append_assoc]
          have eSU' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂).drop
              ((t₁ + A.length + z.length + B.length + c₁.length) + d)
              = ((A.drop d) ++ x ++ B) ++ c₂ := by
            rw [eS']
            simp [List.append_assoc]
          exact take_of_shared eSU' eSU hU
      · rcases lt_or_ge t t₂ with hc₂'|hc₂'
        · -- reads starting between the first copies reappear at the exchanged block
          obtain ⟨d, rfl⟩ : ∃ d, t = (t₁ + A.length) + d := ⟨t - (t₁ + A.length), by omega⟩
          have hbnd : t₁ + A.length + d + L ≤ t₂ + B.length := unbridged_le hb₂ ht (by omega)
          refine ⟨(t₁ + A.length + z.length + B.length + c₁.length + A.length) + d, ?_, ?_⟩
          · rw [hs'len]
            omega
          · simp only [lmer]
            have hdC : d ≤ x.length := by omega
            have hdecC : s
                = (c₀ ++ A) ++ (x ++ (B ++ c₁ ++ A ++ z ++ B ++ c₂)) := by
              rw [hdec]
              simp [List.append_assoc]
            have hlenC : (c₀ ++ A).length = t₁ + A.length := by
              simp only [List.length_append]
              omega
            have eS := drop_of_concat hdecC hlenC hdC
            have hdecC' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂)
                = (c₀ ++ A ++ z ++ B ++ c₁ ++ A) ++ (x ++ (B ++ c₂)) := by
              simp [List.append_assoc]
            have hlenC' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A).length
                = t₁ + A.length + z.length + B.length + c₁.length + A.length := by
              simp only [List.length_append]
              omega
            have eS' := drop_of_concat hdecC' hlenC' hdC
            have hU : L ≤ ((x.drop d) ++ B).length := by
              simp only [List.length_append, List.length_drop]
              omega
            have eSU : s.drop ((t₁ + A.length) + d)
                = ((x.drop d) ++ B) ++ (c₁ ++ A ++ z ++ B ++ c₂) := by
              rw [eS]
              simp [List.append_assoc]
            have eSU' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂).drop
                ((t₁ + A.length + z.length + B.length + c₁.length + A.length) + d)
                = ((x.drop d) ++ B) ++ c₂ := by
              rw [eS']
              simp [List.append_assoc]
            exact take_of_shared eSU' eSU hU
        · rcases lt_or_ge t (t₂ + B.length) with hc₃'|hc₃'
          · -- reads starting in the first copy of `B` reappear at its shifted copy
            obtain ⟨d, rfl⟩ : ∃ d, t = t₂ + d := ⟨t - t₂, by omega⟩
            have hbnd : t₂ + d + L ≤ t₃ + A.length := unbridged_le hb₃ ht (by omega)
            refine ⟨(t₁ + A.length + z.length) + d, ?_, ?_⟩
            · rw [hs'len]
              omega
            · simp only [lmer]
              have hdC : d ≤ B.length := by omega
              have hdecC : s = (c₀ ++ A ++ x) ++ (B ++ (c₁ ++ A ++ z ++ B ++ c₂)) := by
                rw [hdec]
                simp [List.append_assoc]
              have hlenC : (c₀ ++ A ++ x).length = t₂ := by
                simp only [List.length_append]
                omega
              have eS := drop_of_concat hdecC hlenC hdC
              have hdecC' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂)
                  = (c₀ ++ A ++ z) ++ (B ++ (c₁ ++ A ++ x ++ B ++ c₂)) := by
                simp [List.append_assoc]
              have hlenC' : (c₀ ++ A ++ z).length = t₁ + A.length + z.length := by
                simp only [List.length_append]
                omega
              have eS' := drop_of_concat hdecC' hlenC' hdC
              have hU : L ≤ ((B.drop d) ++ c₁ ++ A).length := by
                simp only [List.length_append, List.length_drop]
                omega
              have eSU : s.drop (t₂ + d)
                  = ((B.drop d) ++ c₁ ++ A) ++ (z ++ B ++ c₂) := by
                rw [eS]
                simp [List.append_assoc]
              have eSU' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂).drop
                  ((t₁ + A.length + z.length) + d)
                  = ((B.drop d) ++ c₁ ++ A) ++ (x ++ B ++ c₂) := by
                rw [eS']
                simp [List.append_assoc]
              exact take_of_shared eSU' eSU hU
          · rcases lt_or_ge t t₃ with hc₄'|hc₄'
            · -- reads starting between the middle copies reappear at the shifted block
              obtain ⟨d, rfl⟩ : ∃ d, t = (t₂ + B.length) + d := ⟨t - (t₂ + B.length), by omega⟩
              have hbnd : t₂ + B.length + d + L ≤ t₃ + A.length :=
                unbridged_le hb₃ ht hc₄'
              refine ⟨(t₁ + A.length + z.length + B.length) + d, ?_, ?_⟩
              · rw [hs'len]
                omega
              · simp only [lmer]
                have hdC : d ≤ c₁.length := by omega
                have hdecC : s = (c₀ ++ A ++ x ++ B) ++ (c₁ ++ (A ++ z ++ B ++ c₂)) := by
                  rw [hdec]
                  simp [List.append_assoc]
                have hlenC : (c₀ ++ A ++ x ++ B).length = t₂ + B.length := by
                  simp only [List.length_append]
                  omega
                have eS := drop_of_concat hdecC hlenC hdC
                have hdecC' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂)
                    = (c₀ ++ A ++ z ++ B) ++ (c₁ ++ (A ++ x ++ B ++ c₂)) := by
                  simp [List.append_assoc]
                have hlenC' : (c₀ ++ A ++ z ++ B).length
                    = t₁ + A.length + z.length + B.length := by
                  simp only [List.length_append]
                  omega
                have eS' := drop_of_concat hdecC' hlenC' hdC
                have hU : L ≤ ((c₁.drop d) ++ A).length := by
                  simp only [List.length_append, List.length_drop]
                  omega
                have eSU : s.drop ((t₂ + B.length) + d)
                    = ((c₁.drop d) ++ A) ++ (z ++ B ++ c₂) := by
                  rw [eS]
                  simp [List.append_assoc]
                have eSU' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂).drop
                    ((t₁ + A.length + z.length + B.length) + d)
                    = ((c₁.drop d) ++ A) ++ (x ++ B ++ c₂) := by
                  rw [eS']
                  simp [List.append_assoc]
                exact take_of_shared eSU' eSU hU
            · rcases lt_or_ge t (t₃ + A.length) with hc₅'|hc₅'
              · -- reads starting in the second copy of `A` reappear at the first copy
                obtain ⟨d, rfl⟩ : ∃ d, t = t₃ + d := ⟨t - t₃, by omega⟩
                have hbnd : t₃ + d + L ≤ t₄ + B.length := unbridged_le hb₄ ht (by omega)
                refine ⟨t₁ + d, ?_, ?_⟩
                · rw [hs'len]
                  omega
                · simp only [lmer]
                  have hdC : d ≤ A.length := by omega
                  have hdecC : s
                      = (c₀ ++ A ++ x ++ B ++ c₁) ++ (A ++ (z ++ B ++ c₂)) := by
                    rw [hdec]
                    simp [List.append_assoc]
                  have hlenC : (c₀ ++ A ++ x ++ B ++ c₁).length = t₃ := by
                    simp only [List.length_append]
                    omega
                  have eS := drop_of_concat hdecC hlenC hdC
                  have hdecC' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂)
                      = c₀ ++ (A ++ (z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂)) := by
                    simp [List.append_assoc]
                  have hlenC' : c₀.length = t₁ := hc₀
                  have eS' := drop_of_concat hdecC' hlenC' hdC
                  have hU : L ≤ ((A.drop d) ++ z ++ B).length := by
                    simp only [List.length_append, List.length_drop]
                    omega
                  have eSU : s.drop (t₃ + d) = ((A.drop d) ++ z ++ B) ++ c₂ := by
                    rw [eS]
                    simp [List.append_assoc]
                  have eSU' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂).drop (t₁ + d)
                      = ((A.drop d) ++ z ++ B) ++ (c₁ ++ A ++ x ++ B ++ c₂) := by
                    rw [eS']
                    simp [List.append_assoc]
                  exact take_of_shared eSU' eSU hU
              · rcases lt_or_ge t t₄ with hc₆'|hc₆'
                · -- reads starting between the second copies reappear at the exchanged block
                  obtain ⟨d, rfl⟩ : ∃ d, t = (t₃ + A.length) + d :=
                    ⟨t - (t₃ + A.length), by omega⟩
                  have hbnd : t₃ + A.length + d + L ≤ t₄ + B.length :=
                    unbridged_le hb₄ ht hc₆'
                  refine ⟨(t₁ + A.length) + d, ?_, ?_⟩
                  · rw [hs'len]
                    omega
                  · simp only [lmer]
                    have hdC : d ≤ z.length := by omega
                    have hdecC : s = (c₀ ++ A ++ x ++ B ++ c₁ ++ A) ++ (z ++ (B ++ c₂)) := by
                      rw [hdec]
                      simp [List.append_assoc]
                    have hlenC : (c₀ ++ A ++ x ++ B ++ c₁ ++ A).length = t₃ + A.length := by
                      simp only [List.length_append]
                      omega
                    have eS := drop_of_concat hdecC hlenC hdC
                    have hdecC' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂)
                        = (c₀ ++ A) ++ (z ++ (B ++ c₁ ++ A ++ x ++ B ++ c₂)) := by
                      simp [List.append_assoc]
                    have hlenC' : (c₀ ++ A).length = t₁ + A.length := by
                      simp only [List.length_append]
                      omega
                    have eS' := drop_of_concat hdecC' hlenC' hdC
                    have hU : L ≤ ((z.drop d) ++ B).length := by
                      simp only [List.length_append, List.length_drop]
                      omega
                    have eSU : s.drop ((t₃ + A.length) + d) = ((z.drop d) ++ B) ++ c₂ := by
                      rw [eS]
                      simp [List.append_assoc]
                    have eSU' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂).drop
                        ((t₁ + A.length) + d)
                        = ((z.drop d) ++ B) ++ (c₁ ++ A ++ x ++ B ++ c₂) := by
                      rw [eS']
                      simp [List.append_assoc]
                    exact take_of_shared eSU' eSU hU
                · rcases lt_or_ge t (t₄ + B.length) with hc₇'|hc₇'
                  · -- reads starting in the last copy see the same tail in both sequences
                    obtain ⟨d, rfl⟩ : ∃ d, t = t₄ + d := ⟨t - t₄, by omega⟩
                    refine ⟨(t₁ + A.length + z.length + B.length + c₁.length + A.length + x.length)
                      + d, ?_, ?_⟩
                    · rw [hs'len]
                      omega
                    · simp only [lmer]
                      have hdC : d ≤ B.length := by omega
                      have hdecC : s
                          = (c₀ ++ A ++ x ++ B ++ c₁ ++ A ++ z) ++ (B ++ c₂) := by
                        rw [hdec]
                        simp [List.append_assoc]
                      have hlenC : (c₀ ++ A ++ x ++ B ++ c₁ ++ A ++ z).length = t₄ := by
                        simp only [List.length_append]
                        omega
                      have eS := drop_of_concat hdecC hlenC hdC
                      have hdecC' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂)
                          = (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x) ++ (B ++ c₂) := by
                        simp [List.append_assoc]
                      have hlenC' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x).length
                          = t₁ + A.length + z.length + B.length + c₁.length + A.length
                            + x.length := by
                        simp only [List.length_append]
                        omega
                      have eS' := drop_of_concat hdecC' hlenC' hdC
                      rw [eS, eS']
                  · -- reads starting past the last copy see the same tail in both sequences
                    obtain ⟨d, rfl⟩ : ∃ d, t = (t₄ + B.length) + d :=
                      ⟨t - (t₄ + B.length), by omega⟩
                    refine ⟨(t₁ + A.length + z.length + B.length + c₁.length + A.length + x.length
                      + B.length) + d, ?_, ?_⟩
                    · rw [hs'len]
                      omega
                    · simp only [lmer]
                      have hdC : d ≤ c₂.length := by omega
                      have hdecC : s
                          = (c₀ ++ A ++ x ++ B ++ c₁ ++ A ++ z ++ B) ++ (c₂ ++ []) := by
                        rw [hdec]
                        simp [List.append_assoc, List.append_nil]
                      have hlenC : (c₀ ++ A ++ x ++ B ++ c₁ ++ A ++ z ++ B).length
                          = t₄ + B.length := by
                        simp only [List.length_append]
                        omega
                      have eS := drop_of_concat hdecC hlenC hdC
                      have hdecC' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂)
                          = (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B) ++ (c₂ ++ []) := by
                        simp [List.append_assoc, List.append_nil]
                      have hlenC' : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B).length
                          = t₁ + A.length + z.length + B.length + c₁.length + A.length + x.length
                            + B.length := by
                        simp only [List.length_append]
                        omega
                      have eS' := drop_of_concat hdecC' hlenC' hdC
                      rw [eS, eS']
  have spec : ∀ t : ℕ, ∃ t', t ∈ T →
      (t' + L ≤ (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂).length ∧
        lmer L (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂) t' = lmer L s t) := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨t', h1, h2⟩ := perRead t ht
      exact ⟨t', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  refine ⟨c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂, hne, hs'len, ?_⟩
  refine ⟨T.map (fun t => Classical.choose (spec t)), by simp, ?_, ?_⟩
  · intro t' ht'
    rw [List.mem_map] at ht'
    obtain ⟨t, htT, rfl⟩ := ht'
    exact (Classical.choose_spec (spec t) htT).1
  · rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    exact (Classical.choose_spec (spec t) ht).2

end Domains.Biology.ComputationalBiology.ShotgunAssemblyBridgingExistsConfusableOfUnbridgedInterleaved

end
