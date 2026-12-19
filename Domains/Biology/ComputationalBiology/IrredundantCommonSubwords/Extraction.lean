/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.IrredundantCommonSubwords.Defs
import Mathlib.Tactic.IntervalCases

/-! # The extraction machine for irredundant common subwords

The word-RAM machine of `extract` runs on a compact generalized suffix tree of two strings. It
records, for each node, whether leaves of each string lie below it, then, for each suffix, its
deepest ancestor with leaves of both strings, and marks that ancestor when the suffix starts a
maximal common interval. This module describes the effect of each of its eight passes, counts its
transitions and bounds its storage.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012), 34, Methods, "Discovery of the irredundant
common subwords", https://doi.org/10.1186/1748-7188-7-34.
-/

@[expose] public section

namespace WantedExt.Biology.IrredundantCommonSubwordsWanted

/-- Machine storage. Masks record descendant colours; `best` records the deepest mixed
ancestor, and `first`/`second` index these ancestors by suffix offset. -/
structure ExtractionState where
  phase : ℕ := 0
  index : ℕ := 0
  furthest : ℕ := 0
  masks : Array (Bool × Bool) := #[]
  best : Array ℕ := #[]
  marked : Array Bool := #[]
  first : Array ℕ := #[]
  second : Array ℕ := #[]
  output : List ℕ := []
  deriving Inhabited

/-- Advance between passes, resetting the interval scan. -/
def nextPass (x : ExtractionState) : ExtractionState :=
  { x with phase := x.phase + 1, index := 0, furthest := 0 }

/-- One bounded block of word-RAM instructions: scalar arithmetic, comparisons, random
array reads/writes, one-cell allocation or list cons. Arrays are mutable RAM storage in
this model; this is not a claim about evaluation costs of Lean's persistent values.
Phases allocate cells, propagate colours backwards, propagate mixed ancestors forwards,
scan each string's maximal intervals, then emit each marked node once. -/
def extractionStep (t : Array TreeNode) (n m : ℕ) (x : ExtractionState) : ExtractionState :=
  match x.phase with
  | 0 => if x.index < t.size then
      { x with index := x.index + 1, masks := x.masks.push (false, false),
               best := x.best.push 0, marked := x.marked.push false }
    else nextPass x
  | 1 => if x.index < n + 1 then
      { x with index := x.index + 1, first := x.first.push 0 }
    else nextPass x
  | 2 => if x.index < m + 1 then
      { x with index := x.index + 1, second := x.second.push 0 }
    else nextPass x
  | 3 => if x.index < t.size then
      let v := t.size - 1 - x.index
      let a := t.getD v default
      let b := x.masks.getD v (false, false)
      let c := match a.leaf with
        | none => b
        | some (side, _) => (b.1 || !side, b.2 || side)
      let masks := x.masks.setIfInBounds v c
      let p := masks.getD a.parent (false, false)
      { x with index := x.index + 1,
               masks := if v = 0 then masks else
                 masks.setIfInBounds a.parent (p.1 || c.1, p.2 || c.2) }
    else nextPass x
  | 4 => if x.index < t.size then
      let v := x.index
      let a := t.getD v default
      let c := x.masks.getD v (false, false)
      let b := if c.1 && c.2 then v else x.best.getD a.parent 0
      let y := { x with index := v + 1, best := x.best.setIfInBounds v b }
      match a.leaf with
      | none => y
      | some (side, k) => if side then { y with second := y.second.setIfInBounds k b }
          else { y with first := y.first.setIfInBounds k b }
    else nextPass x
  | 5 | 6 =>
      let len := if x.phase = 5 then n else m
      let positions := if x.phase = 5 then x.first else x.second
      if x.index < len then
        let v := positions.getD x.index 0
        let d := (t.getD v default).depth
        let endpoint := x.index + d
        { x with index := x.index + 1, furthest := max x.furthest endpoint,
                 marked := if 0 < d ∧ x.furthest < endpoint then
                   x.marked.setIfInBounds v true else x.marked }
      else nextPass x
  | 7 => if x.index < t.size then
      { x with index := x.index + 1,
               output := if x.marked.getD x.index false then x.index :: x.output else x.output }
    else nextPass x
  | _ => x

/-- Execute at most `fuel` transitions, stopping as soon as phase eight is reached.
The returned counter counts executed transitions, rather than a supplied cost annotation. -/
def extractionRun (t : Array TreeNode) (n m : ℕ) :
    ℕ → ExtractionState → ExtractionState × ℕ
  | 0, x => (x, 0)
  | fuel + 1, x => if x.phase = 8 then (x, 0) else
      let (y, steps) := extractionRun t n m fuel (extractionStep t n m x)
      (y, steps + 1)

/-- Live RAM cells, including the supplied tree and output, plus fixed scalar registers.
A node occupies six cells, a colour mask two, and a list cons two. -/
def extractionSpace (t : Array TreeNode) (x : ExtractionState) : ℕ :=
  6 * t.size + 2 * x.masks.size + x.best.size + x.marked.size +
    x.first.size + x.second.size + 2 * x.output.length + 16

/-- Runs the extraction machine from the empty state for at most `32 * (n + m + 1)`
transitions. -/
def extract (t : Array TreeNode) (n m : ℕ) : ExtractionState × ℕ :=
  extractionRun t n m (32 * (n + m + 1)) default

/-! ### Arrays -/

theorem getD_push {β : Type*} (a : Array β) (v d : β) (j : ℕ) :
    (a.push v).getD j d = if j = a.size then v else a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split_ifs <;> rfl

theorem getD_setIfInBounds {β : Type*} (a : Array β) {i : ℕ} (hi : i < a.size) (v d : β)
    (j : ℕ) : (a.setIfInBounds i v).getD j d = if i = j then v else a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, hi, ↓reduceIte]
  split_ifs <;> rfl

/-! ### Runs -/

section Run

variable (t : Array TreeNode) (n m : ℕ)

theorem extractionRun_eq : ∀ (fuel j : ℕ) (x : ExtractionState),
    (∀ i < j, ((extractionStep t n m)^[i] x).phase ≠ 8) →
    ((extractionStep t n m)^[j] x).phase = 8 →
    extractionRun t n m fuel x = ((extractionStep t n m)^[min fuel j] x, min fuel j)
  | 0, j, x, _, _ => by simp [extractionRun]
  | fuel + 1, j, x, hlt, hj => by
    by_cases hx : x.phase = 8
    · have hj0 : j = 0 := by
        by_contra hne
        exact hlt 0 (Nat.pos_of_ne_zero hne) hx
      subst hj0
      simp [extractionRun, hx]
    · cases j with
      | zero => exact absurd hj hx
      | succ j =>
        have ih := extractionRun_eq fuel j (extractionStep t n m x)
          (fun i hi => hlt (i + 1) (by omega)) hj
        rw [extractionRun, ite_eq_right hx, ih,
          show min (fuel + 1) (j + 1) = min fuel j + 1 by omega]
        rfl

-- A loop invariant carried through `N` transitions.
theorem iterate_invariant (f : ExtractionState → ExtractionState)
    (P : ℕ → ExtractionState → Prop) (N : ℕ) (x : ExtractionState) (h0 : P 0 x)
    (hs : ∀ i y, i < N → P i y → P (i + 1) (f y)) : ∀ i ≤ N, P i (f^[i] x) := by
  intro i hi
  induction i with
  | zero => exact h0
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact hs i _ (by omega) (ih (by omega))

end Run

/-! ### One transition of each pass -/

section Steps

variable {t : Array TreeNode} {n m : ℕ} {x : ExtractionState}

-- The cell writes of the backward colour pass at node `v`, writing colour `c`.
def maskWrite (t : Array TreeNode) (masks : Array (Bool × Bool)) (v : ℕ) (c : Bool × Bool) :
    Array (Bool × Bool) :=
  if v = 0 then masks.setIfInBounds v c else
    (masks.setIfInBounds v c).setIfInBounds (t.getD v default).parent
      (((masks.setIfInBounds v c).getD (t.getD v default).parent (false, false)).1 || c.1,
        ((masks.setIfInBounds v c).getD (t.getD v default).parent (false, false)).2 || c.2)

-- The value written by the forward pass at node `v`.
def bestValue (t : Array TreeNode) (x : ExtractionState) (v : ℕ) : ℕ :=
  if (x.masks.getD v (false, false)).1 && (x.masks.getD v (false, false)).2 then v
  else x.best.getD (t.getD v default).parent 0

theorem step_phase0 (hp : x.phase = 0) : extractionStep t n m x = if x.index < t.size then
    { x with
      index := x.index + 1, masks := x.masks.push (false, false),
      best := x.best.push 0, marked := x.marked.push false } else nextPass x := by
  simp only [extractionStep, hp]

theorem step_phase1 (hp : x.phase = 1) : extractionStep t n m x = if x.index < n + 1 then
    { x with
  index := x.index + 1, first := x.first.push 0 } else nextPass x := by
  simp only [extractionStep, hp]

theorem step_phase2 (hp : x.phase = 2) : extractionStep t n m x = if x.index < m + 1 then
    { x with
  index := x.index + 1, second := x.second.push 0 } else nextPass x := by
  simp only [extractionStep, hp]

theorem step_phase3_ge (hp : x.phase = 3) (hi : ¬x.index < t.size) :
    extractionStep t n m x = nextPass x := by
  simp only [extractionStep, hp, hi, ↓reduceIte]

theorem step_phase3_none (hp : x.phase = 3) (hi : x.index < t.size)
    (hl : (t.getD (t.size - 1 - x.index) default).leaf = none) :
    extractionStep t n m x = { x with
      index := x.index + 1,
      masks := maskWrite t x.masks (t.size - 1 - x.index)
        (x.masks.getD (t.size - 1 - x.index) (false, false)) } := by
  simp only [extractionStep, hp, hi, hl, ↓reduceIte, maskWrite]

theorem step_phase3_some (hp : x.phase = 3) (hi : x.index < t.size) {side : Bool} {k : ℕ}
    (hl : (t.getD (t.size - 1 - x.index) default).leaf = some (side, k)) :
    extractionStep t n m x = { x with
      index := x.index + 1,
      masks := maskWrite t x.masks (t.size - 1 - x.index)
        ((x.masks.getD (t.size - 1 - x.index) (false, false)).1 || !side,
          (x.masks.getD (t.size - 1 - x.index) (false, false)).2 || side) } := by
  simp only [extractionStep, hp, hi, hl, ↓reduceIte, maskWrite]

theorem step_phase3 (hp : x.phase = 3) (hi : x.index < t.size) :
    ∃ c, extractionStep t n m x = { x with
      index := x.index + 1,
      masks := maskWrite t x.masks (t.size - 1 - x.index) c } := by
  cases hl : (t.getD (t.size - 1 - x.index) default).leaf with
  | none => exact ⟨_, step_phase3_none hp hi hl⟩
  | some l =>
    obtain ⟨side, k⟩ := l
    exact ⟨_, step_phase3_some hp hi hl⟩

theorem step_phase4_ge (hp : x.phase = 4) (hi : ¬x.index < t.size) :
    extractionStep t n m x = nextPass x := by
  simp only [extractionStep, hp, hi, ↓reduceIte]

theorem step_phase4_none (hp : x.phase = 4) (hi : x.index < t.size)
    (hl : (t.getD x.index default).leaf = none) :
    extractionStep t n m x = { x with
      index := x.index + 1,
      best := x.best.setIfInBounds x.index (bestValue t x x.index) } := by
  simp only [extractionStep, hp, hi, hl, ↓reduceIte, bestValue]

theorem step_phase4_false (hp : x.phase = 4) (hi : x.index < t.size) {k : ℕ}
    (hl : (t.getD x.index default).leaf = some (false, k)) :
    extractionStep t n m x = { x with
      index := x.index + 1,
      best := x.best.setIfInBounds x.index (bestValue t x x.index),
      first := x.first.setIfInBounds k (bestValue t x x.index) } := by
  simp only [extractionStep, hp, hi, hl, ↓reduceIte, bestValue, Bool.false_eq_true]

theorem step_phase4_true (hp : x.phase = 4) (hi : x.index < t.size) {k : ℕ}
    (hl : (t.getD x.index default).leaf = some (true, k)) :
    extractionStep t n m x = { x with
      index := x.index + 1,
      best := x.best.setIfInBounds x.index (bestValue t x x.index),
      second := x.second.setIfInBounds k (bestValue t x x.index) } := by
  simp only [extractionStep, hp, hi, hl, ↓reduceIte, bestValue]

theorem step_phase5 (hp : x.phase = 5) : extractionStep t n m x = if x.index < n then
    { x with
      index := x.index + 1,
      furthest := max x.furthest (x.index + (t.getD (x.first.getD x.index 0) default).depth),
      marked := if 0 < (t.getD (x.first.getD x.index 0) default).depth ∧
          x.furthest < x.index + (t.getD (x.first.getD x.index 0) default).depth then
        x.marked.setIfInBounds (x.first.getD x.index 0) true else x.marked }
    else nextPass x := by
  simp only [extractionStep, hp, ↓reduceIte]

theorem step_phase6 (hp : x.phase = 6) : extractionStep t n m x = if x.index < m then
    { x with
      index := x.index + 1,
      furthest := max x.furthest (x.index + (t.getD (x.second.getD x.index 0) default).depth),
      marked := if 0 < (t.getD (x.second.getD x.index 0) default).depth ∧
          x.furthest < x.index + (t.getD (x.second.getD x.index 0) default).depth then
        x.marked.setIfInBounds (x.second.getD x.index 0) true else x.marked }
    else nextPass x := by
  simp only [extractionStep, hp, (by decide : (6 : ℕ) ≠ 5), ↓reduceIte]

theorem step_phase7 (hp : x.phase = 7) : extractionStep t n m x = if x.index < t.size then
    { x with
      index := x.index + 1,
      output := if x.marked.getD x.index false then x.index :: x.output else x.output }
    else nextPass x := by
  simp only [extractionStep, hp]

theorem step_phase8 (hp : x.phase = 8) : extractionStep t n m x = x := by
  simp only [extractionStep, hp]

theorem size_maskWrite (masks : Array (Bool × Bool)) (v : ℕ) (c : Bool × Bool) :
    (maskWrite t masks v c).size = masks.size := by
  unfold maskWrite
  split_ifs <;> simp

end Steps

/-! ### Counting transitions and storage -/

section Count

variable {t : Array TreeNode} {n m : ℕ}

-- The number of transitions of the pass in phase `p`, the final test excluded.
def phaseBound (T n m p : ℕ) : ℕ :=
  match p with
  | 0 => T
  | 1 => n + 1
  | 2 => m + 1
  | 3 => T
  | 4 => T
  | 5 => n
  | 6 => m
  | _ => T

-- The sizes of the machine's storage during each pass.
def Shape (T n m : ℕ) (x : ExtractionState) : Prop :=
  x.phase ≤ 8 ∧ x.index ≤ phaseBound T n m x.phase ∧
    x.masks.size ≤ T ∧ x.best.size ≤ T ∧ x.marked.size ≤ T ∧ x.first.size ≤ n + 1 ∧
    x.second.size ≤ m + 1 ∧ x.output.length ≤ T ∧
    (x.phase = 0 → x.masks.size ≤ x.index ∧ x.best.size ≤ x.index ∧
      x.marked.size ≤ x.index ∧ x.first.size = 0) ∧
    (x.phase = 1 → x.first.size ≤ x.index) ∧
    (x.phase ≤ 1 → x.second.size = 0) ∧
    (x.phase = 2 → x.second.size ≤ x.index) ∧
    (x.phase < 7 → x.output.length = 0) ∧
    (x.phase = 7 → x.output.length ≤ x.index)

-- The number of transitions left before phase eight.
def remaining (T n m : ℕ) (x : ExtractionState) : ℕ :=
  match x.phase with
  | 0 => T + 1 - x.index + (n + 2) + (m + 2) + 3 * (T + 1) + (n + 1) + (m + 1)
  | 1 => n + 2 - x.index + (m + 2) + 3 * (T + 1) + (n + 1) + (m + 1)
  | 2 => m + 2 - x.index + 3 * (T + 1) + (n + 1) + (m + 1)
  | 3 => T + 1 - x.index + 2 * (T + 1) + (n + 1) + (m + 1)
  | 4 => T + 1 - x.index + (T + 1) + (n + 1) + (m + 1)
  | 5 => n + 1 - x.index + (m + 1) + (T + 1)
  | 6 => m + 1 - x.index + (T + 1)
  | 7 => T + 1 - x.index
  | _ => 0

theorem default_phase : (default : ExtractionState).phase = 0 := rfl
theorem default_index : (default : ExtractionState).index = 0 := rfl
theorem default_furthest : (default : ExtractionState).furthest = 0 := rfl
theorem default_masks : (default : ExtractionState).masks = #[] := rfl
theorem default_best : (default : ExtractionState).best = #[] := rfl
theorem default_marked : (default : ExtractionState).marked = #[] := rfl
theorem default_first : (default : ExtractionState).first = #[] := rfl
theorem default_second : (default : ExtractionState).second = #[] := rfl
theorem default_output : (default : ExtractionState).output = [] := rfl

theorem shape_default : Shape t.size n m default := by
  simp [Shape, phaseBound, default_phase, default_index, default_masks, default_best,
    default_marked, default_first, default_second, default_output]

theorem remaining_default :
    remaining t.size n m default = 4 * t.size + 2 * n + 2 * m + 10 := by
  simp only [remaining, default_phase, default_index]
  omega

theorem remaining_eq_zero {x : ExtractionState} (hp : x.phase = 8) :
    remaining t.size n m x = 0 := by
  simp only [remaining, hp]

-- Each transition before phase eight keeps the shape and uses up one transition.
theorem shape_step {x : ExtractionState} (hx : Shape t.size n m x) (h8 : x.phase ≠ 8) :
    Shape t.size n m (extractionStep t n m x) ∧
      remaining t.size n m (extractionStep t n m x) + 1 = remaining t.size n m x := by
  obtain ⟨hp8, hib, hms, hbs, hks, hfs, hss, hos, h0, h1, h01, h2, h7, h77⟩ := hx
  obtain ⟨p, hp⟩ : ∃ p, x.phase = p := ⟨_, rfl⟩
  have hp7 : p < 8 := by omega
  rw [hp] at hib h0 h1 h01 h2 h7 h77
  interval_cases p <;> simp only [phaseBound] at hib
  · obtain ⟨a1, a2, a3, a4⟩ := h0 rfl
    have a5 := h01 (by decide)
    have a6 := h7 (by decide)
    rw [step_phase0 hp]
    split_ifs with hi
    · simp only [Shape, remaining, phaseBound, hp, Array.size_push]
      omega
    · simp only [Shape, remaining, phaseBound, nextPass, hp]
      omega
  · have a1 := h1 rfl
    have a5 := h01 (by decide)
    have a6 := h7 (by decide)
    rw [step_phase1 hp]
    split_ifs with hi
    · simp only [Shape, remaining, phaseBound, hp, Array.size_push]
      omega
    · simp only [Shape, remaining, phaseBound, nextPass, hp]
      omega
  · have a1 := h2 rfl
    have a6 := h7 (by decide)
    rw [step_phase2 hp]
    split_ifs with hi
    · simp only [Shape, remaining, phaseBound, hp, Array.size_push]
      omega
    · simp only [Shape, remaining, phaseBound, nextPass, hp]
      omega
  · have a6 := h7 (by decide)
    by_cases hi : x.index < t.size
    · obtain ⟨c, hc⟩ := step_phase3 (n := n) (m := m) hp hi
      rw [hc]
      simp only [Shape, remaining, phaseBound, hp, size_maskWrite]
      omega
    · rw [step_phase3_ge hp hi]
      simp only [Shape, remaining, phaseBound, nextPass, hp]
      omega
  · have a6 := h7 (by decide)
    by_cases hi : x.index < t.size
    · cases hl : (t.getD x.index default).leaf with
      | none =>
        rw [step_phase4_none hp hi hl]
        simp only [Shape, remaining, phaseBound, hp, Array.size_setIfInBounds]
        omega
      | some l =>
        obtain ⟨side, k⟩ := l
        cases side
        · rw [step_phase4_false hp hi hl]
          simp only [Shape, remaining, phaseBound, hp, Array.size_setIfInBounds]
          omega
        · rw [step_phase4_true hp hi hl]
          simp only [Shape, remaining, phaseBound, hp, Array.size_setIfInBounds]
          omega
    · rw [step_phase4_ge hp hi]
      simp only [Shape, remaining, phaseBound, nextPass, hp]
      omega
  · have a6 := h7 (by decide)
    rw [step_phase5 hp]
    split_ifs with hi hc
    · simp only [Shape, remaining, phaseBound, hp, Array.size_setIfInBounds]
      omega
    · simp only [Shape, remaining, phaseBound, hp]
      omega
    · simp only [Shape, remaining, phaseBound, nextPass, hp]
      omega
  · have a6 := h7 (by decide)
    rw [step_phase6 hp]
    split_ifs with hi hc
    · simp only [Shape, remaining, phaseBound, hp, Array.size_setIfInBounds]
      omega
    · simp only [Shape, remaining, phaseBound, hp]
      omega
    · simp only [Shape, remaining, phaseBound, nextPass, hp]
      omega
  · have a1 := h77 rfl
    rw [step_phase7 hp]
    split_ifs with hi hc
    · simp only [Shape, remaining, phaseBound, hp, List.length_cons]
      omega
    · simp only [Shape, remaining, phaseBound, hp]
      omega
    · simp only [Shape, remaining, phaseBound, nextPass, hp]
      omega

theorem extractionSpace_le {x : ExtractionState} (hx : Shape t.size n m x) :
    extractionSpace t x ≤ 12 * t.size + n + m + 18 := by
  obtain ⟨-, -, hms, hbs, hks, hfs, hss, hos, -⟩ := hx
  unfold extractionSpace
  omega

-- The run from the empty state: the shape holds throughout, and phase eight is first reached
-- after `4 * t.size + 2 * n + 2 * m + 10` transitions.
theorem run_shape (i : ℕ) (hi : i ≤ 4 * t.size + 2 * n + 2 * m + 10) :
    Shape t.size n m ((extractionStep t n m)^[i] default) ∧
      remaining t.size n m ((extractionStep t n m)^[i] default) =
        4 * t.size + 2 * n + 2 * m + 10 - i := by
  refine iterate_invariant (extractionStep t n m)
    (fun i y => Shape t.size n m y ∧
      remaining t.size n m y = 4 * t.size + 2 * n + 2 * m + 10 - i)
    (4 * t.size + 2 * n + 2 * m + 10) default ⟨shape_default, remaining_default⟩ ?_ i hi
  rintro j y hj ⟨hy, hr⟩
  have h8 : y.phase ≠ 8 := by
    intro h
    rw [remaining_eq_zero h] at hr
    omega
  obtain ⟨hy', hr'⟩ := shape_step hy h8
  exact ⟨hy', by omega⟩

theorem run_phase_ne (i : ℕ) (hi : i < 4 * t.size + 2 * n + 2 * m + 10) :
    ((extractionStep t n m)^[i] default).phase ≠ 8 := by
  intro h
  have hr := (run_shape (t := t) (n := n) (m := m) i hi.le).2
  rw [remaining_eq_zero h] at hr
  omega

theorem run_phase_eq :
    ((extractionStep t n m)^[4 * t.size + 2 * n + 2 * m + 10] default).phase = 8 := by
  obtain ⟨hs, hr⟩ := run_shape (t := t) (n := n) (m := m) _ le_rfl
  by_contra h
  have := (shape_step hs h).2
  omega

theorem extractionRun_default (fuel : ℕ) :
    extractionRun t n m fuel default =
      ((extractionStep t n m)^[min fuel (4 * t.size + 2 * n + 2 * m + 10)] default,
        min fuel (4 * t.size + 2 * n + 2 * m + 10)) :=
  extractionRun_eq t n m fuel _ default (fun i hi => run_phase_ne i hi) run_phase_eq

theorem extractionSpace_run_le (fuel : ℕ) :
    extractionSpace t (extractionRun t n m fuel default).1 ≤ 12 * t.size + n + m + 18 := by
  rw [extractionRun_default]
  exact extractionSpace_le (run_shape _ (min_le_right _ _)).1

end Count

end WantedExt.Biology.IrredundantCommonSubwordsWanted
