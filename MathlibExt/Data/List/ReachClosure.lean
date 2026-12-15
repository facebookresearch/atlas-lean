/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation
public import Mathlib.Data.List.GetD
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith

/-!
# Reachability by repeated relaxation

For a finite set of indices `0, …, N - 1` and, for each index `e`, a list `preds e` of indices
from which `e` can be reached in one step, `closure N preds s` flags the indices reachable from
`s`: it starts with `s` flagged and `N` times flags every index with a flagged predecessor
(`closure_iff`). The flags only grow, and a round that changes them flags a new index, so after
`N` rounds no round changes them; the flags are then closed under the steps.
-/

@[expose] public section

namespace MetaMathlibExt.ReachClosure

open Relation

variable (N : ℕ) (preds : ℕ → List ℕ)

/- One round of relaxation: flag every index with a flagged predecessor. -/
def round (fl : List Bool) : List Bool :=
  fl.mapIdx fun e b => b || (preds e).any fun d => fl.getD d false

/- The start: only `s` flagged. -/
def init (s : ℕ) : List Bool := (List.range N).map fun e => decide (e = s)

/-- **Relaxation closure.** For $N$ indices with predecessor lists, start with only index $s$
flagged among $N$ Boolean flags, and repeat $N$ times: flag every index that has a flagged
predecessor below $N$.

Source: introduced here. -/
def closure (s : ℕ) : List Bool := (init N s).foldl (fun fl _ => round preds fl) (init N s)

variable {N preds}

theorem length_round (fl : List Bool) : (round preds fl).length = fl.length := by
  simp [round]

theorem getD_round (fl : List Bool) (e : ℕ) :
    (round preds fl).getD e false =
      (fl.getD e false && true ||
        (decide (e < fl.length) && (preds e).any fun d => fl.getD d false)) := by
  unfold round
  by_cases he : e < fl.length
  · rw [List.getD_eq_getElem _ _ (by simpa using he), List.getElem_mapIdx,
      List.getD_eq_getElem _ _ he]
    simp [he]
  · rw [List.getD_eq_default _ _ (by simpa using he), List.getD_eq_default _ _ (by omega)]
    simp [he]

theorem foldl_round (l : List Bool) : ∀ fl : List Bool,
    l.foldl (fun fl _ => round preds fl) fl = (round preds)^[l.length] fl := by
  induction l with
  | nil => intro fl; rfl
  | cons x l ih => intro fl; rw [List.foldl_cons, ih, List.length_cons, Function.iterate_succ_apply]

theorem length_init (s : ℕ) : (init N s).length = N := by simp [init]

theorem getD_init (s e : ℕ) : (init N s).getD e false = decide (e < N ∧ e = s) := by
  unfold init
  by_cases he : e < N
  · rw [List.getD_eq_getElem _ _ (by simpa using he)]
    simp [he]
  · rw [List.getD_eq_default _ _ (by simpa using he)]
    simp [he]

/- The number of flags. -/
def count (fl : List Bool) : ℕ := fl.count true

theorem count_lt_of_le_of_ne : ∀ (f g : List Bool), f.length = g.length →
    (∀ e, f.getD e false = true → g.getD e false = true) → f ≠ g → count f < count g
  | [], [], _, _, h => absurd rfl h
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: f, b :: g, hl, hle, hne => by
    have hl' : f.length = g.length := by simpa using hl
    have hle' : ∀ e, f.getD e false = true → g.getD e false = true := fun e he =>
      hle (e + 1) (by simpa using he)
    have hab : a = true → b = true := fun ha => hle 0 (by simpa using ha)
    have e1 : count (a :: f) = count f + (if a = true then 1 else 0) := by
      simp only [count, List.count_cons, beq_iff_eq]
    have e2 : count (b :: g) = count g + (if b = true then 1 else 0) := by
      simp only [count, List.count_cons, beq_iff_eq]
    rw [e1, e2]
    by_cases hfg : f = g
    · subst hfg
      have : a ≠ b := fun h => hne (by rw [h])
      cases a <;> cases b <;> simp_all
    · have := count_lt_of_le_of_ne f g hl' hle' hfg
      cases a <;> cases b <;> simp_all
      omega

theorem count_le_length (fl : List Bool) : count fl ≤ fl.length := List.count_le_length

theorem round_mono (fl : List Bool) (e : ℕ) (h : fl.getD e false = true) :
    (round preds fl).getD e false = true := by
  rw [getD_round, h]; rfl

/- The flags after `k` rounds are reachable. -/
theorem sound (s : ℕ) : ∀ k e, ((round preds)^[k] (init N s)).getD e false = true →
    e < N ∧ ReflTransGen (fun d e => d < N ∧ d ∈ preds e) s e := by
  intro k
  induction k with
  | zero =>
    intro e he
    rw [Function.iterate_zero, id, getD_init] at he
    simp only [decide_eq_true_eq] at he
    obtain ⟨he, rfl⟩ := he
    exact ⟨he, ReflTransGen.refl⟩
  | succ k ih =>
    intro e he
    rw [Function.iterate_succ_apply', getD_round] at he
    have hlen : ((round preds)^[k] (init N s)).length = N := by
      clear ih he
      induction k with
      | zero => exact length_init s
      | succ k ihk => rw [Function.iterate_succ_apply', length_round, ihk]
    simp only [Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true] at he
    rcases he with he | ⟨he, d, hd, hdf⟩
    · exact ih e he
    · obtain ⟨hdN, hsd⟩ := ih d hdf
      exact ⟨by omega, hsd.tail ⟨hdN, hd⟩⟩

/-- **Reachability by repeated relaxation.** For indices $s, e < N$, the flag of $e$ in the
relaxation closure from $s$ is set if and only if $e$ is reachable from $s$ by finitely many
steps from an index $d < N$ to an index whose predecessor list contains $d$.

Source: derived here. -/
theorem closure_iff {s : ℕ} (hs : s < N) {e : ℕ} (he : e < N) :
    (closure N preds s).getD e false = true ↔
      ReflTransGen (fun d e => d < N ∧ d ∈ preds e) s e := by
  unfold closure
  rw [foldl_round, length_init]
  set F : ℕ → List Bool := fun k => (round preds)^[k] (init N s)
  have hlen : ∀ k, (F k).length = N := by
    intro k
    induction k with
    | zero => exact length_init s
    | succ k ihk => simp only [F] at ihk ⊢; rw [Function.iterate_succ_apply', length_round, ihk]
  have hmono : ∀ k e, (F k).getD e false = true → (F (k + 1)).getD e false = true := by
    intro k e h
    simp only [F] at h ⊢
    rw [Function.iterate_succ_apply']
    exact round_mono _ e h
  -- a fixed point is reached within `N` rounds
  have hfix : ∃ k ≤ N, F (k + 1) = F k := by
    by_contra hno
    push Not at hno
    have : ∀ k ≤ N, k + count (F 0) ≤ count (F k) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := count_lt_of_le_of_ne (F k) (F (k + 1)) (by rw [hlen, hlen]) (hmono k)
          (fun h => hno k (by omega) h.symm)
        omega
    have h1 := this N le_rfl
    have h2 : 1 ≤ count (F 0) := by
      unfold count
      rw [List.one_le_count_iff, List.mem_iff_getElem]
      refine ⟨s, by rw [hlen]; exact hs, ?_⟩
      have := getD_init (N := N) s s
      rw [List.getD_eq_getElem _ _ (by rw [length_init]; exact hs)] at this
      simp only [F, Function.iterate_zero, id]
      rw [this]; simp [hs]
    have h3 := count_le_length (F N)
    rw [hlen] at h3
    omega
  obtain ⟨k, hk, hkf⟩ := hfix
  have hstay : ∀ j, F (k + j) = F k := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [F] at ih hkf ⊢
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih,
        ← Function.iterate_succ_apply' (f := round preds), hkf]
  have hN : F N = F k := by
    have := hstay (N - k)
    rwa [Nat.add_sub_cancel' hk] at this
  constructor
  · intro h
    exact (sound s N e h).2
  · intro h
    change (F N).getD e false = true
    rw [hN]
    -- the fixed point is closed under the steps
    have hclosed : ∀ d e, d < N → d ∈ preds e → (F k).getD d false = true → e < N →
        (F k).getD e false = true := by
      intro d e hdN hd hdf heN
      rw [← hkf]
      simp only [F] at hdf ⊢
      rw [Function.iterate_succ_apply', getD_round]
      simp only [Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        List.any_eq_true]
      right
      refine ⟨by rw [hlen]; exact heN, d, hd, hdf⟩
    have hs0 : (F k).getD s false = true := by
      have : (F 0).getD s false = true := by
        simp only [F, Function.iterate_zero, id]; rw [getD_init]; simp [hs]
      have hmono' : ∀ j, (F j).getD s false = true := by
        intro j
        induction j with
        | zero => exact this
        | succ j ih => exact hmono j s ih
      exact hmono' k
    -- every reachable index is flagged
    have key : ∀ e', ReflTransGen (fun d e => d < N ∧ d ∈ preds e) s e' → e' < N →
        (F k).getD e' false = true := by
      intro e' h
      induction h with
      | refl => intro _; exact hs0
      | tail _ hst ih =>
        intro he'
        obtain ⟨hdN, hd⟩ := hst
        exact hclosed _ _ hdN hd (ih hdN) he'
    exact key e h he

end MetaMathlibExt.ReachClosure
