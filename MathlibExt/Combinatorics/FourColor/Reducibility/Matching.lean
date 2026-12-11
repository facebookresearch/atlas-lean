/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.FourColor.Chromogram

/-!
# Chords of chromograms

A chromogram matched by a trace pairs its non-`c1` edges into non-crossing chords. This file
computes those chords in *local* indices (the rank of an edge among the non-`c1` edges of the
trace), shows that they only depend on the chromogram, and that swapping `c2` and `c3` on both
ends of any set of chords preserves matching (the Kempe flips behind G. Gonthier's
`Kempe_closed`, math-comp/fourcolor, file `chromogram.v`).

## Main definitions

* `MetaMathlibExt.FourColor.scanL`: match a trace against a chromogram, collecting chords.
* `MetaMathlibExt.FourColor.chordsL`: the chords of a chromogram alone.
* `MetaMathlibExt.FourColor.flipL`: swap `c2` and `c3` on the non-`c1` edges with local index
  in a set.

## Main results

* `MetaMathlibExt.FourColor.scanL_isSome`: `scanL` succeeds exactly when `matchg` does.
* `MetaMathlibExt.FourColor.scanL_eq_chordsL`: the chords do not depend on the trace.
* `MetaMathlibExt.FourColor.matchg_flipL`: flipping a union of chords preserves matching.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Color

/-- The colour bit `matchg` pushes for an edge colour: `true` for `c3`, `false` otherwise. -/
def cbit (e : Color) : Bool := e == c3

/-- **Scanning with chords**: `scanL st l c w` matches the trace `c` against the chromogram `w`
with open chords `st` (local index and colour of each chord start), the next non-`c1` edge
having local index `l`; it returns the list of closed chords `(start, end)` in local indices, in
closing order, or `none` when `c` does not match `w`. A `gskip` must face `c1`; a `gpush` faces
`c2` or `c3` and opens a chord; `gpop0` (resp. `gpop1`) faces a colour equal to (resp. different
from) the colour of the last open chord's start, both in `{c2, c3}`, and closes it. -/
def scanL : List (ℕ × Color) → ℕ → Colseq → Chromogram → Option (List (ℕ × ℕ))
  | [], _, [], [] => some []
  | st, l, e :: c, s :: w =>
    match s, e, st with
    | .gskip, c1, _ => scanL st l c w
    | .gpush, c2, _ => scanL ((l, c2) :: st) (l + 1) c w
    | .gpush, c3, _ => scanL ((l, c3) :: st) (l + 1) c w
    | .gpop0, e, (j, e₀) :: st' =>
      if (e = c2 ∨ e = c3) ∧ e = e₀ then (scanL st' (l + 1) c w).map ((j, l) :: ·) else none
    | .gpop1, e, (j, e₀) :: st' =>
      if (e = c2 ∨ e = c3) ∧ (e₀ = c2 ∨ e₀ = c3) ∧ e ≠ e₀ then
        (scanL st' (l + 1) c w).map ((j, l) :: ·)
      else none
    | _, _, _ => none
  | _, _, _, _ => none

/-- **Chords of a chromogram**: `chordsL st l w` pairs the brackets of `w` (`gpush` opens, `gpop0`
and `gpop1` close, `gskip` is ignored) with open chord starts `st`, the next bracket having local
index `l`; it returns the closed chords in closing order, or `none` if `w` is unbalanced. -/
def chordsL : List ℕ → ℕ → Chromogram → Option (List (ℕ × ℕ))
  | [], _, [] => some []
  | st, l, .gskip :: w => chordsL st l w
  | st, l, .gpush :: w => chordsL (l :: st) (l + 1) w
  | j :: st, l, .gpop0 :: w => (chordsL st (l + 1) w).map ((j, l) :: ·)
  | j :: st, l, .gpop1 :: w => (chordsL st (l + 1) w).map ((j, l) :: ·)
  | _, _, _ => none

@[simp] theorem cbit_c2 : cbit c2 = false := rfl
@[simp] theorem cbit_c3 : cbit c3 = true := rfl

theorem scanL_isSome (st : List (ℕ × Color)) (hst : ∀ p ∈ st, p.2 = c2 ∨ p.2 = c3)
    (l : ℕ) (c : Colseq) (w : Chromogram) :
    (scanL st l c w).isSome = matchg (st.map fun p => cbit p.2) c w := by
  induction c generalizing st l w with
  | nil => cases w <;> cases st <;> rfl
  | cons e c ih =>
    cases w with
    | nil => cases st <;> rfl
    | cons s w =>
      have hp : ∀ e', (e' = c2 ∨ e' = c3) → ∀ p ∈ (l, e') :: st, p.2 = c2 ∨ p.2 = c3 := by
        intro e' he' p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact he'
        · exact hst p hp
      have h2 := ih _ (hp c2 (Or.inl rfl)) (l + 1) w
      have h3 := ih _ (hp c3 (Or.inr rfl)) (l + 1) w
      simp only [List.map_cons, cbit_c2, cbit_c3] at h2 h3
      rcases st with _ | ⟨⟨j, e₀⟩, st⟩
      · cases s <;> cases e <;> simp [scanL, matchg, ih [] hst, h2, h3]
      · have h₀ := hst (j, e₀) List.mem_cons_self
        have hst' : ∀ p ∈ st, p.2 = c2 ∨ p.2 = c3 :=
          fun p hp => hst p (List.mem_cons_of_mem _ hp)
        have ht := ih st hst' (l + 1) w
        have hs := ih ((j, e₀) :: st) hst l w
        simp only [List.map_cons] at hs
        rcases h₀ with h₀ | h₀ <;> subst h₀ <;> cases s <;> cases e <;>
          simp [scanL, matchg, h2, h3, ht, hs]

theorem scanL_eq_chordsL {st : List (ℕ × Color)} {l : ℕ} {c : Colseq} {w : Chromogram}
    {μ : List (ℕ × ℕ)} (h : scanL st l c w = some μ) : chordsL (st.map Prod.fst) l w = some μ := by
  induction c generalizing st l w μ with
  | nil => cases w <;> cases st <;> simp_all [scanL, chordsL]
  | cons e c ih =>
    cases w with
    | nil => cases st <;> simp_all [scanL]
    | cons s w =>
      rcases st with _ | ⟨⟨j, e₀⟩, st⟩ <;> cases s <;> cases e <;>
        simp only [scanL, chordsL, List.map_cons, List.map_nil] at h ⊢
      all_goals (try split_ifs at h)
      all_goals first
        | exact ih h
        | (obtain ⟨μ', hμ', rfl⟩ := Option.map_eq_some_iff.mp h
           exact Option.map_eq_some_iff.mpr ⟨μ', ih hμ', rfl⟩)
        | simp at h

/-- Swap `c2` and `c3`: `swap23 c2 = c3`, `swap23 c3 = c2`, other colours fixed. -/
def swap23 : Color → Color
  | c2 => c3
  | c3 => c2
  | e => e

/-- **Flipping local edges**: `flipL F l c` swaps `c2` and `c3` on the non-`c1` edges of `c`
whose local index (counted from `l`) satisfies `F`; `c1` edges do not count. -/
def flipL (F : ℕ → Bool) : ℕ → Colseq → Colseq
  | _, [] => []
  | l, e :: c => if e = c1 then e :: flipL F l c else
      (if F l then swap23 e else e) :: flipL F (l + 1) c

/-- Flip the colours of the open chord starts selected by `F`. -/
def flipSt (F : ℕ → Bool) (st : List (ℕ × Color)) : List (ℕ × Color) :=
  st.map fun p => (p.1, if F p.1 then swap23 p.2 else p.2)

theorem swap23_ne_c1 {e : Color} (he : e = c2 ∨ e = c3) : swap23 e = c2 ∨ swap23 e = c3 := by
  rcases he with rfl | rfl <;> simp [swap23]

theorem swap23_inj {e e' : Color} : swap23 e = swap23 e' ↔ e = e' := by
  cases e <;> cases e' <;> simp [swap23]

theorem scanL_flipL (F : ℕ → Bool) {st : List (ℕ × Color)} {l : ℕ} {c : Colseq}
    {w : Chromogram} {μ : List (ℕ × ℕ)} (h : scanL st l c w = some μ)
    (hF : ∀ p ∈ μ, F p.1 = F p.2) : scanL (flipSt F st) l (flipL F l c) w = some μ := by
  induction c generalizing st l w μ with
  | nil => cases w <;> cases st <;> simp_all [scanL, flipSt, flipL]
  | cons e c ih =>
    cases w with
    | nil => cases st <;> simp_all [scanL]
    | cons s w =>
      cases s with
      | gskip =>
        cases e <;> rcases st with _ | ⟨⟨j, e₀⟩, st⟩ <;> simp only [scanL, reduceCtorEq] at h
        all_goals simpa [scanL, flipL] using ih h hF
      | gpush =>
        cases e <;> rcases st with _ | ⟨⟨j, e₀⟩, st⟩ <;> simp only [scanL, reduceCtorEq] at h
        all_goals
          have := ih h hF
          cases hl : F l <;> simp_all [scanL, flipL, flipSt, swap23]
      | gpop0 =>
        rcases st with _ | ⟨⟨j, e₀⟩, st⟩
        · cases e <;> simp only [scanL, reduceCtorEq] at h
        · have hne : e ≠ c1 := by rintro rfl; simp [scanL] at h
          simp only [scanL] at h
          split_ifs at h with hc
          obtain ⟨μ', hμ', rfl⟩ := Option.map_eq_some_iff.mp h
          have hjl : F j = F l := hF (j, l) List.mem_cons_self
          have ih' := ih hμ' (fun p hp => hF p (List.mem_cons_of_mem _ hp))
          obtain ⟨he, rfl⟩ := hc
          have he' : (if F l then swap23 e else e) = c2 ∨ (if F l then swap23 e else e) = c3 := by
            split_ifs
            · exact swap23_ne_c1 he
            · exact he
          simp only [flipL, hne, ↓reduceIte, flipSt, List.map_cons, scanL, hjl]
          have hc' : ((if F l = true then swap23 e else e) = c2 ∨
              (if F l = true then swap23 e else e) = c3) ∧ True := ⟨he', trivial⟩
          simp only [and_true] at hc'
          simp only [hc', and_self, ↓reduceIte]
          simp [flipSt] at ih'
          simp [ih']
      | gpop1 =>
        rcases st with _ | ⟨⟨j, e₀⟩, st⟩
        · cases e <;> simp [scanL] at h
        · have hne : e ≠ c1 := by rintro rfl; simp [scanL] at h
          simp only [scanL] at h
          split_ifs at h with hc
          obtain ⟨μ', hμ', rfl⟩ := Option.map_eq_some_iff.mp h
          have hjl : F j = F l := hF (j, l) List.mem_cons_self
          have ih' := ih hμ' (fun p hp => hF p (List.mem_cons_of_mem _ hp))
          obtain ⟨he, he₀, hee⟩ := hc
          simp only [flipL, hne, ↓reduceIte, flipSt, List.map_cons, scanL, hjl]
          have hc' : ((if F l = true then swap23 e else e) = c2 ∨
              (if F l = true then swap23 e else e) = c3) ∧
              ((if F l = true then swap23 e₀ else e₀) = c2 ∨
              (if F l = true then swap23 e₀ else e₀) = c3) ∧
              (if F l = true then swap23 e else e) ≠ (if F l = true then swap23 e₀ else e₀) := by
            split_ifs
            · exact ⟨swap23_ne_c1 he, swap23_ne_c1 he₀, fun h => hee (swap23_inj.mp h)⟩
            · exact ⟨he, he₀, hee⟩
          simp only [hc', ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          simp [flipSt] at ih'
          simp [ih']

/-- **Kempe flips preserve matching**: if `c` matches `w` and `F` takes the same value on both
ends of every chord of `w`, then the trace obtained from `c` by swapping `c2` and `c3` on the
non-`c1` edges whose local index satisfies `F` also matches `w`. -/
theorem matchg_flipL {c : Colseq} {w : Chromogram} {μ : List (ℕ × ℕ)} (F : ℕ → Bool)
    (h : scanL [] 0 c w = some μ) (hF : ∀ p ∈ μ, F p.1 = F p.2) :
    matchg [] (flipL F 0 c) w = true := by
  have := scanL_flipL F h hF
  have h2 := scanL_isSome (flipSt F []) (by simp [flipSt]) 0 (flipL F 0 c) w
  rw [this] at h2
  simpa [flipSt] using h2.symm

/-- **Chords of matched chromograms**: if `c` matches `w` then `scanL [] 0 c w = some μ` where
`μ` is `chordsL [] 0 w`. -/
theorem scanL_of_matchg {c : Colseq} {w : Chromogram} (h : matchg [] c w = true) :
    ∃ μ, scanL [] 0 c w = some μ ∧ chordsL [] 0 w = some μ := by
  have h2 := scanL_isSome [] (by simp) 0 c w
  simp only [List.map_nil, h, Option.isSome_iff_exists] at h2
  obtain ⟨μ, hμ⟩ := h2
  exact ⟨μ, hμ, by simpa using scanL_eq_chordsL hμ⟩

end MetaMathlibExt.FourColor
