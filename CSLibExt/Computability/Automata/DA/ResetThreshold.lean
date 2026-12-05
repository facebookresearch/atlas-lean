/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Foundations.Semantics.FLTS.SyncTrace
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

/-!
# Reset thresholds of synchronizing automata

A reset word sends every state to the same state, with no distinguished start or accepting
states. Its minimum possible length is the reset threshold. The Černý function is the largest
such threshold on a given positive number of states; the finite nonempty alphabet may vary.

Source: M. V. Volkov, *List of results on the Černý conjecture and reset thresholds for
synchronizing automata*, [arXiv:2508.15655v4](https://arxiv.org/abs/2508.15655v4), §§1.1–1.3.
-/

public section

namespace Cslib.FLTS

variable {Q L : Type*}

/-- A word resets the automaton if it sends all states to one common state. -/
@[expose] def IsResetWord (A : FLTS Q L) (w : List L) : Prop :=
  ∃ s, ∀ q, A.mtr q w = s

instance (A : FLTS Q L) [Fintype Q] [DecidableEq Q] (w : List L) : Decidable (A.IsResetWord w) :=
  inferInstanceAs (Decidable (∃ s, ∀ q, A.mtr q w = s))

/-- A synchronizing automaton admits a reset word, possibly the empty word. -/
@[expose] def IsSynchronizing (A : FLTS Q L) : Prop := ∃ w, A.IsResetWord w

/-- On nonempty state spaces, a word has a common target exactly when every pair of states
agrees after reading it. Without a state, pairwise agreement does not supply a target. -/
theorem isResetWord_iff_isSyncTrace [Nonempty Q] (A : FLTS Q L) (w : List L) :
    A.IsResetWord w ↔ A.IsSyncTrace w := by
  constructor
  · rintro ⟨s, hs⟩ p q
    exact (hs p).trans (hs q).symm
  · intro h
    obtain ⟨q⟩ := ‹Nonempty Q›
    exact ⟨A.mtr q w, fun p ↦ h p q⟩

/-- For a nonempty state space, existence of a reset word agrees with CSLib's `HasSyncTrace`. -/
theorem isSynchronizing_iff_hasSyncTrace [Nonempty Q] (A : FLTS Q L) :
    A.IsSynchronizing ↔ A.HasSyncTrace :=
  exists_congr fun w ↦ A.isResetWord_iff_isSyncTrace w

/-- The lengths realized by reset words of `A`. -/
@[expose] def resetLengths (A : FLTS Q L) : Set ℕ := {k | ∃ w, A.IsResetWord w ∧ w.length = k}

private theorem resetLengths_nonempty (A : FLTS Q L) (h : A.IsSynchronizing) :
    A.resetLengths.Nonempty := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.length, w, hw, rfl⟩

open Classical in
/-- The least reset length, defined only for an automaton with a reset word. -/
noncomputable def resetThreshold (A : FLTS Q L) (h : A.IsSynchronizing) : ℕ :=
  Nat.find (resetLengths_nonempty A h)

/-- A word attains the reset threshold, and every reset word is at least that long. -/
theorem isLeast_resetThreshold (A : FLTS Q L) (h : A.IsSynchronizing) :
    IsLeast A.resetLengths (A.resetThreshold h) := by
  classical
  exact ⟨Nat.find_spec _, fun _ hk ↦ Nat.find_min' _ hk⟩

/-- The empty word attains threshold zero for a one-state automaton. -/
theorem resetThreshold_eq_zero_of_subsingleton [Subsingleton Q] [Nonempty Q]
    (A : FLTS Q L) (h : A.IsSynchronizing) : A.resetThreshold h = 0 :=
  Nat.eq_zero_of_le_zero ((A.isLeast_resetThreshold h).2
    (show 0 ∈ A.resetLengths from ⟨[], ⟨Classical.ofNonempty, fun _ ↦ Subsingleton.elim _ _⟩, rfl⟩))

section Relabel

variable {R K : Type*} {A : FLTS Q L} {B : FLTS R K}

private theorem mtr_map_of_relabel (e : Q ≃ R) (f : L → K)
    (step : ∀ q a, e (A.tr q a) = B.tr (e q) (f a)) (w : List L) (q : Q) :
    e (A.mtr q w) = B.mtr (e q) (w.map f) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    change e (A.mtr (A.tr q a) w) = B.mtr (B.tr (e q) (f a)) (w.map f)
    rw [ih, step]

/-- Renaming states and identifying letters with the same action preserves every reset length,
not just the least one. Surjectivity lets every word in the new alphabet lift letter for letter. -/
theorem resetLengths_eq_of_relabel (e : Q ≃ R) (f : L → K) (onto : Function.Surjective f)
    (step : ∀ q a, e (A.tr q a) = B.tr (e q) (f a)) : A.resetLengths = B.resetLengths := by
  have reset (w : List L) : A.IsResetWord w ↔ B.IsResetWord (w.map f) := by
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨e s, fun r ↦ ?_⟩
      obtain ⟨q, rfl⟩ := e.surjective r
      rw [← mtr_map_of_relabel e f step, hs]
    · rintro ⟨t, ht⟩
      refine ⟨e.symm t, fun q ↦ e.injective ?_⟩
      rw [mtr_map_of_relabel e f step, ht, e.apply_symm_apply]
  ext k
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.map f, (reset w).mp hw, List.length_map f⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w, rfl⟩ := (List.map_surjective_iff.mpr onto) v
    exact ⟨w, (reset w).mpr hv, (List.length_map f).symm⟩

end Relabel

private abbrev LetterSet (n : ℕ) := Finset (Fin n → Fin n)

private def action {n : ℕ} (S : LetterSet n) : FLTS (Fin n) S where
  tr q a := a.val q

private theorem exists_letterSet {n : ℕ} [Finite L] [Nonempty L] (A : FLTS Q L)
    (e : Q ≃ Fin n) : ∃ S : LetterSet n, S.Nonempty ∧ A.resetLengths = (action S).resetLengths := by
  classical
  let _ := Fintype.ofFinite L
  let letter (a : L) (q : Fin n) := e (A.tr (e.symm q) a)
  let S := Finset.univ.image letter
  let f (a : L) : S := ⟨letter a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  refine ⟨S, Finset.univ_nonempty.image letter, resetLengths_eq_of_relabel e f ?_ ?_⟩
  · rintro ⟨b, hb⟩
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hb
    exact ⟨a, Subtype.ext ha⟩
  · intro q a
    change e (A.tr q a) = e (A.tr (e.symm (e q)) a)
    rw [e.symm_apply_apply]

private abbrev Candidate (n : ℕ) :=
  {S : LetterSet n // S.Nonempty ∧ (action S).IsSynchronizing}

private noncomputable def candidateThreshold {n : ℕ} (S : Candidate n) : ℕ :=
  (action S.val).resetThreshold S.property.2

private theorem candidate_nonempty (n : ℕ) (hn : 0 < n) : Nonempty (Candidate n) := by
  classical
  let q : Fin n := ⟨0, hn⟩
  let c : Fin n → Fin n := fun _ ↦ q
  let S : LetterSet n := {c}
  have hc : c ∈ S := Finset.mem_singleton_self _
  exact ⟨S, ⟨c, hc⟩, [⟨c, hc⟩], q, fun _ ↦ rfl⟩

private theorem represented_threshold {n : ℕ} [Fintype Q] [Finite L] [Nonempty L]
    (A : FLTS Q L) (card : Fintype.card Q = n) (h : A.IsSynchronizing) :
    ∃ S : Candidate n, candidateThreshold S = A.resetThreshold h := by
  obtain ⟨S, hS, heq⟩ := exists_letterSet A (Fintype.equivFinOfCardEq card)
  have hleast := A.isLeast_resetThreshold h
  rw [heq] at hleast
  obtain ⟨w, hw, _⟩ := hleast.1
  have hs : (action S).IsSynchronizing := ⟨w, hw⟩
  exact ⟨⟨S, hS, hs⟩, ((action S).isLeast_resetThreshold hs).unique hleast⟩

private theorem exists_max_candidate (n : ℕ) (hn : 0 < n) :
    ∃ S : Candidate n, ∀ T : Candidate n, candidateThreshold T ≤ candidateThreshold S := by
  classical
  have := candidate_nonempty n hn
  let values := Finset.univ.image (@candidateThreshold n)
  have h : values.Nonempty := Finset.univ_nonempty.image _
  obtain ⟨S, _, hS⟩ := Finset.mem_image.mp (values.max'_mem h)
  exact ⟨S, fun T ↦ hS ▸ values.le_max' _ (Finset.mem_image_of_mem _ (Finset.mem_univ T))⟩

/-- Specification of the worst reset threshold on `n` states. Its witness is a machine, not
just a number: membership in `resetLengths` supplies a word of exactly the required length. -/
structure CernyMaximum (n : ℕ) where
  /-- The maximum reset threshold. -/
  value : ℕ
  /-- Some finite, nonempty alphabet carries an extremal machine on `Fin n`. -/
  attained : ∃ (L : Type) (A : FLTS (Fin n) L),
    Nonempty L ∧ Finite L ∧ IsLeast A.resetLengths value
  /-- For every finite nonempty machine of this size that synchronizes, the least reset
  length is attained and bounded by `value`. Neither the alphabet nor its size is fixed. -/
  bound : ∀ {Q L : Type} [Fintype Q] [Nonempty Q] [Finite L] [Nonempty L]
    (A : FLTS Q L), Fintype.card Q = n → ∀ h : A.IsSynchronizing,
      IsLeast A.resetLengths (A.resetThreshold h) ∧ A.resetThreshold h ≤ value

/-- The Černý function on positive state counts: the attained maximum, over all synchronizing
complete deterministic automata with `n` states, of the least word length that sends all states
to one state. Replacing letters by their transformations preserves reset words in both
directions without changing their lengths, so finitely many transformation alphabets suffice. -/
noncomputable def cernyFunction (n : ℕ) (hn : 0 < n) : CernyMaximum n := by
  let S := (exists_max_candidate n hn).choose
  refine ⟨candidateThreshold S, ?_, ?_⟩
  · exact ⟨S.val, action S.val, S.property.1.to_subtype, inferInstance,
      (action S.val).isLeast_resetThreshold S.property.2⟩
  · intro Q L _ _ _ _ A card h
    obtain ⟨T, hT⟩ := represented_threshold A card h
    exact ⟨A.isLeast_resetThreshold h, hT ▸ (exists_max_candidate n hn).choose_spec T⟩

/-- The same bound for finite carriers in arbitrary universes. Only the finite representative
has to live in the small universe of the extremal witness. -/
theorem CernyMaximum.bound_of_card {n : ℕ} (M : CernyMaximum n) [Fintype Q] [Finite L]
    [Nonempty L] (A : FLTS Q L) (card : Fintype.card Q = n) (h : A.IsSynchronizing) :
    IsLeast A.resetLengths (A.resetThreshold h) ∧ A.resetThreshold h ≤ M.value := by
  obtain ⟨S, hS⟩ := represented_threshold A card h
  have : Nonempty (Fin n) := by
    obtain ⟨w, s, _⟩ := h
    exact ⟨Fintype.equivFinOfCardEq card s⟩
  have := S.property.1.to_subtype
  exact ⟨A.isLeast_resetThreshold h, hS ▸ (M.bound (action S.val) (Fintype.card_fin n)
    S.property.2).2⟩

/-- On one state the worst threshold is zero: even the extremal machine resets at ε. -/
@[simp] theorem cernyFunction_one : (cernyFunction 1 (by decide)).value = 0 := by
  obtain ⟨L, A, _, _, hmin⟩ := (cernyFunction 1 (by decide)).attained
  exact Nat.eq_zero_of_le_zero (hmin.2
    (show 0 ∈ A.resetLengths from ⟨[], ⟨0, fun _ ↦ Subsingleton.elim _ _⟩, rfl⟩))

end Cslib.FLTS
