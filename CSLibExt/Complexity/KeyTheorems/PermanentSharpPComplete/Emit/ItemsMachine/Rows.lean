/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Emit.ItemsMachine.Cell

/-!
# The items machine: rows

Runs of the items machine over a whole cell (reading its flags and slot), a row of cells, and
the rows from a given one to the last. The slot stack is tracked against the bit pairs of the
original input `x`: at cell `(r, s)` the pairs before index `tIdx V r s` have been consumed.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid.ItemsMachine

open Turing Function MetaMathlibExt.TM2Program

variable (g : GridRule)

/-! ### Bit pairs of the slot stack -/

theorem pairsOf_headD (l : List Bool) :
    (pairsOf l).headD (false, false) = (l.head?.getD false, l.tail.head?.getD false) := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

theorem pairsOf_tail_tail (l : List Bool) : pairsOf l.tail.tail = (pairsOf l).tail := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

theorem headD_drop {α : Type} (L : List α) (t : ℕ) (d : α) : (L.drop t).headD d = L.getD t d := by
  induction L generalizing t with
  | nil => simp
  | cons a L _ => cases t <;> simp

/-- **Slot index of a cell:** $0$ for $r = 0$ and $(r - 1)(V + 1) + (s - 1)$ otherwise
(truncated subtraction), the number of input pairs consumed before cell `(r, s)`. -/
def tIdx (V r s : ℕ) : ℕ := if r = 0 then 0 else (r - 1) * (V + 1) + (s - 1)

/-- **Slot-stack invariant:** the bit pairs of the slot stack of `σ` are those of `x` from
index `tIdx V r s` on, for the slot count `V`, row `r` and column `s` of `σ`. -/
def Inv (x : List Bool) (σ : MS) : Prop := pairsOf σ.P = (pairsOf x).drop (tIdx σ.V σ.r σ.s)

theorem flagsOf_val_mod (z₀ z₁ : Bool) : (flagsOf z₀ z₁).val % 2 = 1 ↔ z₀ = true := by
  cases z₀ <;> cases z₁ <;> decide

theorem flagsOf_eq_bflags {r rr m : ℕ} (h : r + rr = m) :
    (flagsOf (decide (r = 0)) (decide (rr = 0))).val = bflags (m + 1) r := by
  have hrr : (rr = 0) ↔ (r + 1 = m + 1) := by omega
  simp only [flagsOf, bflags, decide_eq_true_eq, hrr]

/-! ### A cell -/

private theorem peek_c1 (σ : MS) (v : Bool) : ∃ v', Run (prog g) 1 ⟨some .c1, v, σ.stk⟩
    ⟨some (.c2 (decide (σ.r = 0))), v', σ.stk⟩ := by
  rcases h : σ.r with _ | r
  · exact ⟨false, Run.single (by simp [prog, TM2.stepAux, MS.stk, h])⟩
  · exact ⟨true, Run.single (by simp [prog, TM2.stepAux, MS.stk, h, cnt_succ])⟩

private theorem peek_c2 (b : Bool) (σ : MS) (v : Bool) : ∃ v', Run (prog g) 1
    ⟨some (.c2 b), v, σ.stk⟩ ⟨some (.c3 (flagsOf b (decide (σ.rr = 0)))), v', σ.stk⟩ := by
  rcases h : σ.rr with _ | r
  · exact ⟨false, Run.single (by simp [prog, TM2.stepAux, MS.stk, h])⟩
  · exact ⟨true, Run.single (by simp [prog, TM2.stepAux, MS.stk, h, cnt_succ])⟩

private theorem peek_c3 (fr : Fin 4) (σ : MS) (v : Bool) : ∃ v', Run (prog g) 1
    ⟨some (.c3 fr), v, σ.stk⟩ ⟨some (.c4 fr (decide (σ.s = 0))), v', σ.stk⟩ := by
  rcases h : σ.s with _ | r
  · exact ⟨false, Run.single (by simp [prog, TM2.stepAux, MS.stk, h])⟩
  · exact ⟨true, Run.single (by simp [prog, TM2.stepAux, MS.stk, h, cnt_succ])⟩

private theorem peek_c4 (fr : Fin 4) (b : Bool) (σ : MS) (v : Bool) : ∃ v', Run (prog g) 1
    ⟨some (.c4 fr b), v, σ.stk⟩ ⟨some (.c5 fr (flagsOf b (decide (σ.sr = 0)))), v', σ.stk⟩ := by
  rcases h : σ.sr with _ | r
  · exact ⟨false, Run.single (by simp [prog, TM2.stepAux, MS.stk, h])⟩
  · exact ⟨true, Run.single (by simp [prog, TM2.stepAux, MS.stk, h, cnt_succ])⟩

private theorem c5_skip (fr fs : Fin 4) (h : fr.val % 2 = 1 ∨ fs.val % 2 = 1) (σ : MS) (v : Bool) :
    Run (prog g) 1 ⟨some (.c5 fr fs), v, σ.stk⟩ ⟨some (station g (0, fr, fs) (κ0 g)), v, σ.stk⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

private theorem c5_pop (fr fs : Fin 4) (h : ¬ (fr.val % 2 = 1 ∨ fs.val % 2 = 1)) (σ : MS)
    (v : Bool) : ∃ v', Run (prog g) 1 ⟨some (.c5 fr fs), v, σ.stk⟩
      ⟨some (.c6 fr fs (σ.P.head?.getD false)), v', {σ with P := σ.P.tail}.stk⟩ := by
  refine ⟨σ.P.head?.getD false, Run.single ?_⟩
  simp only [prog, h, ↓reduceIte, TM2.stepAux, MS.stk]
  cases σ.P.head?.getD false <;>
    · simp only [id_eq, Bool.cond_true, Bool.cond_false, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k <;> rfl

private theorem c6_pop (fr fs : Fin 4) (a : Bool) (σ : MS) (v : Bool) : ∃ v', Run (prog g) 1
    ⟨some (.c6 fr fs a), v, σ.stk⟩
    ⟨some (station g (codeOf a (σ.P.head?.getD false), fr, fs) (κ0 g)), v',
      {σ with P := σ.P.tail}.stk⟩ := by
  refine ⟨σ.P.head?.getD false, Run.single ?_⟩
  simp only [prog, TM2.stepAux, MS.stk]
  cases σ.P.head?.getD false <;>
    · simp only [id_eq, Bool.cond_true, Bool.cond_false, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k <;> rfl

/-- **Step bound of a cell** of the current row `r`, the same for every column:
$9 + B_0(2(r + V) + 11) + B_1(k(2(r + V + k) + 14) + 3k + 4)$. -/
def cellB (σ : MS) : ℕ :=
  9 + g.B₀ * (2 * (σ.r + σ.V) + 11) + g.B₁ * (σ.k * (2 * (σ.r + σ.V + σ.k) + 14) + 3 * σ.k + 4)

/-- **The slot stack after cell `(r, s)`:** unchanged when $r = 0$ or $s = 0$, and without its
first two bits otherwise. -/
def cellP (σ : MS) : List Bool := if σ.r = 0 ∨ σ.s = 0 then σ.P else σ.P.tail.tail

/- **A cell.** From reading the flags of cell `(r, s)` to its end: the items of the cell, with
the slot code read from the input pairs. -/
theorem cell_run (x : List Bool) (σ : MS) (v : Bool) (hm : σ.r + σ.rr = σ.m)
    (hV : σ.s + σ.sr = σ.V) (hj : σ.j = 0) (hjr : σ.jr + 1 = σ.k) (hI : Inv x σ) :
    ∃ v', RunLe (prog g) (cellB g σ) ⟨some .c1, v, σ.stk⟩
      ⟨some .ce, v', {σ with P := cellP σ, buf := (itemsBits (g.cellItems σ.k
        (rawCode x σ.V σ.r σ.s) (bflags (σ.m + 1) σ.r) (bflags (σ.V + 1) σ.s) σ.r σ.s)).reverse ++
          σ.buf}.stk⟩ := by
  obtain ⟨v₁, r₁⟩ := peek_c1 g σ v
  obtain ⟨v₂, r₂⟩ := peek_c2 g _ σ v₁
  obtain ⟨v₃, r₃⟩ := peek_c3 g _ σ v₂
  obtain ⟨v₄, r₄⟩ := peek_c4 g _ _ σ v₃
  set fr := flagsOf (decide (σ.r = 0)) (decide (σ.rr = 0))
  set fs := flagsOf (decide (σ.s = 0)) (decide (σ.sr = 0))
  have hfr : fr.val = bflags (σ.m + 1) σ.r := flagsOf_eq_bflags hm
  have hfs : fs.val = bflags (σ.V + 1) σ.s := flagsOf_eq_bflags hV
  have hcond : (fr.val % 2 = 1 ∨ fs.val % 2 = 1) ↔ (σ.r = 0 ∨ σ.s = 0) := by
    simp [fr, fs, flagsOf_val_mod]
  have hb : cellB g σ = 4 + 2 + 3 + (g.B₀ * (2 * (σ.r + σ.V) + 11) +
      g.B₁ * (σ.k * (2 * (σ.r + σ.V + σ.k) + 14) + 3 * σ.k + 4)) := by
    simp only [cellB]; omega
  have hst : ∀ (c : Ctx) (σ' : MS), σ'.r = σ.r → σ'.s = σ.s → σ'.k = σ.k → σ'.V = σ.V →
      σ'.j = 0 → σ'.jr + 1 = σ'.k → ∀ v, ∃ v', RunLe (prog g)
        (g.B₀ * (2 * (σ.r + σ.V) + 11) + g.B₁ * (σ.k * (2 * (σ.r + σ.V + σ.k) + 14) +
          3 * σ.k + 4)) ⟨some (station g c (κ0 g)), v, σ'.stk⟩
        ⟨some .ce, v', {σ' with buf := (itemsBits (g.cellItems σ.k c.1.val c.2.1.val c.2.2.val
          σ.r σ.s)).reverse ++ σ'.buf}.stk⟩ := by
    intro c σ' h1 h2 h3 h4 h5 h6 v
    obtain ⟨v', r⟩ := stations_run g c σ' v h5 h6
    refine ⟨v', runLe_cfg g (r.mono ?_) (by rw [h1, h2, h3])⟩
    have : σ.s ≤ σ.V := by omega
    simp only [ladBound, h1, h2, h3]
    gcongr
  by_cases hz : σ.r = 0 ∨ σ.s = 0
  · have r₅ := c5_skip g fr fs (hcond.mpr hz) σ v₄
    obtain ⟨v', r₆⟩ := hst (0, fr, fs) σ rfl rfl rfl rfl hj hjr v₄
    refine ⟨v', runLe_cfg g ((((((r₁.trans r₂).trans r₃).trans r₄).trans r₅).le le_rfl).trans r₆
      |>.mono (by rw [hb]; omega)) ?_⟩
    simp only [TM2.Cfg.mk.injEq, true_and]
    refine congrArg MS.stk ?_
    apply MS.ext <;> simp [cellP, hz, rawCode, hfr, hfs]
  · obtain ⟨v₅, r₅⟩ := c5_pop g fr fs (fun h => hz (hcond.mp h)) σ v₄
    obtain ⟨v₆, r₆⟩ := c6_pop g fr fs _ {σ with P := σ.P.tail} v₅
    obtain ⟨v', r₇⟩ := hst (codeOf (σ.P.head?.getD false) (σ.P.tail.head?.getD false), fr, fs)
      {σ with P := σ.P.tail.tail} rfl rfl rfl rfl hj hjr v₆
    refine ⟨v', runLe_cfg g ((((((((r₁.trans r₂).trans r₃).trans r₄).trans r₅).trans r₆).le
      le_rfl).trans r₇) |>.mono (by rw [hb]; omega)) ?_⟩
    simp only [TM2.Cfg.mk.injEq, true_and]
    refine congrArg MS.stk ?_
    have hr : σ.r ≠ 0 := fun h => hz (Or.inl h)
    have hs : σ.s ≠ 0 := fun h => hz (Or.inr h)
    have hcode : (codeOf (σ.P.head?.getD false) (σ.P.tail.head?.getD false)).val =
        rawCode x σ.V σ.r σ.s := by
      change pairCode (σ.P.head?.getD false, σ.P.tail.head?.getD false) = _
      simp only [rawCode, hz, ↓reduceIte]
      rw [← pairsOf_headD, hI, headD_drop]
      simp [tIdx, hr]
    rw [hcode]
    apply MS.ext <;> simp [cellP, hz, hfr, hfs]

theorem cellP_inv (x : List Bool) (σ : MS) (hI : Inv x σ) :
    pairsOf (cellP σ) = (pairsOf x).drop
      (tIdx σ.V σ.r σ.s + (if σ.r = 0 ∨ σ.s = 0 then 0 else 1)) := by
  unfold cellP
  unfold Inv at hI
  by_cases hz : σ.r = 0 ∨ σ.s = 0
  · simpa [hz] using hI
  · simp only [hz, ↓reduceIte, pairsOf_tail_tail]
    rw [hI, List.tail_drop]

/-- **Slot index after a row:** $0$ for $r = 0$ and $(r - 1)(V + 1) + V$ otherwise, the number
of input pairs consumed after the last cell of row `r`. -/
def tEnd (V r : ℕ) : ℕ := if r = 0 then 0 else (r - 1) * (V + 1) + V

/-! ### A row -/

/-- **Items of a row:** the concatenation, over the columns `s` of `ss` in order, of
`cellItems k (rawCode x V r s) (bflags (m + 1) r) (bflags (V + 1) s) r s`. -/
def rowItems (x : List Bool) (m V k r : ℕ) (ss : List ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  ss.flatMap fun s => g.cellItems k (rawCode x V r s) (bflags (m + 1) r) (bflags (V + 1) s) r s

/- **A row.** From cell `(r, s)` with `t` columns left to the end of the row. -/
theorem row_run (x : List Bool) : ∀ (t : ℕ) (σ : MS) (v : Bool), σ.sr = t → σ.s + t = σ.V →
    σ.r + σ.rr = σ.m → σ.j = 0 → σ.jr + 1 = σ.k → Inv x σ →
    ∃ v' P', pairsOf P' = (pairsOf x).drop (tEnd σ.V σ.r) ∧
      RunLe (prog g) ((t + 1) * (cellB g σ + 2)) ⟨some .c1, v, σ.stk⟩
        ⟨some .re1, v', {σ with P := P', s := σ.s + t, sr := 0, buf := (itemsBits
          (rowItems g x σ.m σ.V σ.k σ.r (List.range' σ.s (t + 1)))).reverse ++ σ.buf}.stk⟩ := by
  intro t
  induction t with
  | zero =>
    intro σ v ht hs hm hj hjr hI
    obtain ⟨v₁, r₁⟩ := cell_run g x σ v hm (by omega) hj hjr hI
    set σ₁ : MS := {σ with P := cellP σ, buf := (itemsBits (g.cellItems σ.k
        (rawCode x σ.V σ.r σ.s) (bflags (σ.m + 1) σ.r) (bflags (σ.V + 1) σ.s) σ.r σ.s)).reverse ++
          σ.buf}
    have r₂ := decr_run_zero (M := prog g) (self := .ce) (ifZero := .re1) (ifPos := .cn) rfl v₁
      (S := σ₁.stk) (by simp [σ₁, MS.stk, ht])
    refine ⟨false, cellP σ, ?_, runLe_cfg g ((r₁.trans (r₂.le le_rfl)).mono (by omega)) ?_⟩
    · rw [cellP_inv x σ hI]
      congr 1
      unfold tIdx tEnd
      by_cases hr : σ.r = 0
      · simp [hr]
      · by_cases hs0 : σ.s = 0 <;> simp [hr, hs0] <;> omega
    · simp only [TM2.Cfg.mk.injEq, true_and]
      refine ⟨rfl, congrArg MS.stk ?_⟩
      apply MS.ext <;> simp [σ₁, rowItems, ht, itemsBits]
  | succ t ih =>
    intro σ v ht hs hm hj hjr hI
    obtain ⟨v₁, r₁⟩ := cell_run g x σ v hm (by omega) hj hjr hI
    set σ₁ : MS := {σ with P := cellP σ, buf := (itemsBits (g.cellItems σ.k
        (rawCode x σ.V σ.r σ.s) (bflags (σ.m + 1) σ.r) (bflags (σ.V + 1) σ.s) σ.r σ.s)).reverse ++
          σ.buf}
    have r₂ := decr_run_pos (M := prog g) (self := .ce) (ifZero := .re1) (ifPos := .cn) rfl v₁
      (S := σ₁.stk) (x := true) (r := cnt true t) (by simp [σ₁, MS.stk, ht, cnt_succ])
    have r₃ := incr_run (M := prog g) (self := .cn) (next := .c1) (k := K.S) (u := true)
      rfl (Flag.tag true) (update σ₁.stk K.Sr (cnt true t))
    set σ₂ : MS := {σ₁ with s := σ.s + 1, sr := t}
    have e₂ : update (update σ₁.stk K.Sr (cnt true t)) K.S
        (true :: update σ₁.stk K.Sr (cnt true t) K.S) = σ₂.stk := by
      funext k; cases k <;> simp [σ₂, σ₁, MS.stk, cnt_succ]
    rw [e₂] at r₃
    have hI₂ : Inv x σ₂ := by
      change pairsOf (cellP σ) = (pairsOf x).drop (tIdx σ.V σ.r (σ.s + 1))
      rw [cellP_inv x σ hI]
      congr 1
      unfold tIdx
      by_cases hr : σ.r = 0
      · simp [hr]
      · by_cases hs0 : σ.s = 0 <;> simp [hr, hs0]
        omega
    obtain ⟨v', P', hP', r₄⟩ := ih σ₂ (Flag.tag true) rfl (by simp [σ₂, σ₁]; omega)
      (by simpa [σ₂, σ₁] using hm) (by simpa [σ₂, σ₁] using hj) (by simpa [σ₂, σ₁] using hjr) hI₂
    refine ⟨v', P', by simpa [σ₂, σ₁] using hP', runLe_cfg g ((r₁.trans ((r₂.trans r₃).le
      le_rfl)).trans r₄ |>.mono ?_) ?_⟩
    · have : cellB g σ₂ = cellB g σ := by simp [cellB, σ₂, σ₁]
      rw [this]
      nlinarith
    · simp only [TM2.Cfg.mk.injEq, true_and]
      refine congrArg MS.stk ?_
      apply MS.ext <;> simp [σ₂, σ₁, rowItems, List.range'_succ, itemsBits_reverse_append]
      omega

/-! ### The rows -/

private theorem re1_zero (σ : MS) (v : Bool) (hr : σ.r = 0) :
    ∃ v', Run (prog g) 1 ⟨some .re1, v, σ.stk⟩ ⟨some .rn, v', σ.stk⟩ :=
  ⟨false, Run.single (by simp [prog, TM2.stepAux, MS.stk, hr])⟩

private theorem re1_pos (σ : MS) (v : Bool) (hr : σ.r ≠ 0) :
    ∃ v', Run (prog g) 2 ⟨some .re1, v, σ.stk⟩ ⟨some .rn, v', {σ with P := σ.P.tail.tail}.stk⟩ := by
  obtain ⟨r, hr'⟩ : ∃ r, σ.r = r + 1 := ⟨σ.r - 1, by omega⟩
  have h₁ : Run (prog g) 1 ⟨some .re1, v, σ.stk⟩ ⟨some .re2, true, {σ with P := σ.P.tail}.stk⟩ := by
    refine Run.single ?_
    simp only [prog, TM2.stepAux, MS.stk, hr', cnt_succ, List.head?_cons, Option.isSome_some,
      id_eq, Bool.cond_true, TM2.Cfg.mk.injEq, true_and]
    funext k; cases k <;> simp [MS.stk, hr']
  have h₂ : Run (prog g) 1 ⟨some .re2, true, {σ with P := σ.P.tail}.stk⟩
      ⟨some .rn, true, {σ with P := σ.P.tail.tail}.stk⟩ := by
    refine Run.single ?_
    simp only [prog, TM2.stepAux, MS.stk, TM2.Cfg.mk.injEq, true_and]
    funext k; cases k <;> rfl
  exact ⟨true, h₁.trans h₂⟩

/-- **Step bound of a cell**, the same for every cell of the grid: `cellB` with the row replaced
by the number of clauses $m$, $9 + B_0(2(m + V) + 11) + B_1(k(2(m + V + k) + 14) + 3k + 4)$. -/
def cellBm (σ : MS) : ℕ :=
  9 + g.B₀ * (2 * (σ.m + σ.V) + 11) + g.B₁ * (σ.k * (2 * (σ.m + σ.V + σ.k) + 14) + 3 * σ.k + 4)

/-- **Step bound of a row:** $3V + 12 + (V + 1)(c + 2)$ with $c$ = `cellBm g σ`. -/
def rowB (σ : MS) : ℕ := 3 * σ.V + 12 + (σ.V + 1) * (cellBm g σ + 2)

theorem re1_run (x : List Bool) (σ : MS) (v : Bool)
    (hP : pairsOf σ.P = (pairsOf x).drop (tEnd σ.V σ.r)) :
    ∃ v' P', pairsOf P' = (pairsOf x).drop (tIdx σ.V (σ.r + 1) 0) ∧
      RunLe (prog g) 2 ⟨some .re1, v, σ.stk⟩ ⟨some .rn, v', {σ with P := P'}.stk⟩ := by
  by_cases hr : σ.r = 0
  · obtain ⟨v', r⟩ := re1_zero g σ v hr
    refine ⟨v', σ.P, ?_, runLe_cfg g (r.le (by omega)) rfl⟩
    rw [hP]
    simp [tEnd, tIdx, hr]
  · obtain ⟨v', r⟩ := re1_pos g σ v hr
    refine ⟨v', σ.P.tail.tail, ?_, r.le le_rfl⟩
    rw [pairsOf_tail_tail, hP, List.tail_drop]
    congr 1
    obtain ⟨r', hr'⟩ : ∃ r', σ.r = r' + 1 := ⟨σ.r - 1, by omega⟩
    simp only [tEnd, tIdx, hr', Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Nat.zero_sub, Nat.add_zero]
    rw [Nat.succ_mul r']
    omega

/- **A whole row.** From the start of row `r` to the decision on the next row. -/
theorem rowfull_run (x : List Bool) (σ : MS) (v : Bool) (hs : σ.s ≤ σ.V) (hsr : σ.sr = 0)
    (hm : σ.r + σ.rr = σ.m) (hj : σ.j = 0) (hjr : σ.jr + 1 = σ.k)
    (hP : pairsOf σ.P = (pairsOf x).drop (tIdx σ.V σ.r 0)) :
    ∃ v' P', pairsOf P' = (pairsOf x).drop (tIdx σ.V (σ.r + 1) 0) ∧
      RunLe (prog g) (rowB g σ - 3) ⟨some .ri1, v, σ.stk⟩
        ⟨some .rn, v', {σ with P := P', s := σ.V, sr := 0, buf := (itemsBits
          (rowItems g x σ.m σ.V σ.k σ.r (List.range (σ.V + 1)))).reverse ++ σ.buf}.stk⟩ := by
  have r₁ := xfer_run (M := prog g) (self := .ri1) (next := .ri2) (k := K.S) (ps := [])
    rfl (by simp) (by simp) true σ.s v σ.stk (by simp [MS.stk])
  have e₁ : addU [] σ.s (update σ.stk K.S []) = {σ with s := 0}.stk := by
    funext k; cases k <;> simp [MS.stk, addU]
  rw [e₁] at r₁
  have r₂ := copy_run (M := prog g) (l₁ := .ri2) (l₂ := .ri3) (next := .c1)
    (a := K.V) (c := K.Sr) (t := K.Tmp) (ua := true) (uc := true) (ut := true) rfl rfl
    (by decide) (by decide) (by decide) σ.V 0 (Flag.tag false) {σ with s := 0}.stk
    (by simp [MS.stk]) (by simp [MS.stk, hsr]) (by simp [MS.stk])
  set σ₁ : MS := {σ with s := 0, sr := σ.V}
  have e₂ : update ({σ with s := 0} : MS).stk K.Sr (cnt true (σ.V + 0)) = σ₁.stk := by
    funext k; cases k <;> simp [MS.stk, σ₁]
  rw [e₂] at r₂
  obtain ⟨v₃, P₃, hP₃, r₃⟩ := row_run g x σ.V σ₁ (Flag.tag false) rfl (by simp [σ₁])
    (by simpa [σ₁] using hm) (by simpa [σ₁] using hj) (by simpa [σ₁] using hjr)
    (by simpa [Inv, σ₁] using hP)
  set σ₂ : MS := {σ₁ with P := P₃, s := σ₁.s + σ.V, sr := 0, buf := (itemsBits
    (rowItems g x σ₁.m σ₁.V σ₁.k σ₁.r (List.range' σ₁.s (σ.V + 1)))).reverse ++ σ₁.buf}
  obtain ⟨v₄, P₄, hP₄, r₄⟩ := re1_run g x σ₂ v₃ (by simpa [σ₂, σ₁] using hP₃)
  refine ⟨v₄, P₄, by simpa [σ₂, σ₁] using hP₄, runLe_cfg g ((((r₁.trans r₂).le le_rfl).trans
    r₃).trans r₄ |>.mono ?_) ?_⟩
  · have hc : cellB g σ₁ ≤ cellBm g σ := by
      simp only [cellB, cellBm, σ₁]
      have : σ.r ≤ σ.m := by omega
      gcongr
    simp only [rowB]
    have := Nat.mul_le_mul_left (σ.V + 1) (Nat.add_le_add_right hc 2)
    omega
  · simp only [TM2.Cfg.mk.injEq, true_and]
    refine congrArg MS.stk ?_
    apply MS.ext <;> simp [σ₂, σ₁, List.range_eq_range']

/- **The rows.** From the start of row `r` with `t` rows left to the final reversal. -/
theorem rows_run (x : List Bool) : ∀ (t : ℕ) (σ : MS) (v : Bool), σ.rr = t → σ.r + t = σ.m →
    σ.s ≤ σ.V → σ.sr = 0 → σ.j = 0 → σ.jr + 1 = σ.k →
    pairsOf σ.P = (pairsOf x).drop (tIdx σ.V σ.r 0) →
    ∃ v' P' s', RunLe (prog g) ((t + 1) * rowB g σ) ⟨some .ri1, v, σ.stk⟩
      ⟨some .fin, v', {σ with P := P', r := σ.r + t, rr := 0, s := s', sr := 0, buf := (itemsBits
        ((List.range' σ.r (t + 1)).flatMap fun r =>
          rowItems g x σ.m σ.V σ.k r (List.range (σ.V + 1)))).reverse ++ σ.buf}.stk⟩ := by
  intro t
  induction t with
  | zero =>
    intro σ v ht hm hs hsr hj hjr hP
    obtain ⟨v₁, P₁, -, r₁⟩ := rowfull_run g x σ v hs hsr (by omega) hj hjr hP
    set σ₁ : MS := {σ with P := P₁, s := σ.V, sr := 0, buf := (itemsBits
      (rowItems g x σ.m σ.V σ.k σ.r (List.range (σ.V + 1)))).reverse ++ σ.buf}
    have r₂ := decr_run_zero (M := prog g) (self := .rn) (ifZero := .fin) (ifPos := .rinc) rfl v₁
      (S := σ₁.stk) (by simp [σ₁, MS.stk, ht])
    refine ⟨Flag.tag false, P₁, σ.V, runLe_cfg g ((r₁.trans (r₂.le le_rfl)).mono ?_) ?_⟩
    · simp only [rowB]; omega
    · simp only [TM2.Cfg.mk.injEq, true_and]
      refine congrArg MS.stk ?_
      apply MS.ext <;> simp [σ₁, ht, List.flatMap_cons]
  | succ t ih =>
    intro σ v ht hm hs hsr hj hjr hP
    obtain ⟨v₁, P₁, hP₁, r₁⟩ := rowfull_run g x σ v hs hsr (by omega) hj hjr hP
    set σ₁ : MS := {σ with P := P₁, s := σ.V, sr := 0, buf := (itemsBits
      (rowItems g x σ.m σ.V σ.k σ.r (List.range (σ.V + 1)))).reverse ++ σ.buf}
    have r₂ := decr_run_pos (M := prog g) (self := .rn) (ifZero := .fin) (ifPos := .rinc) rfl v₁
      (S := σ₁.stk) (x := true) (r := cnt true t) (by simp [σ₁, MS.stk, ht, cnt_succ])
    have r₃ := incr_run (M := prog g) (self := .rinc) (next := .ri1) (k := K.R) (u := true)
      rfl (Flag.tag true) (update σ₁.stk K.Rr (cnt true t))
    set σ₂ : MS := {σ₁ with r := σ.r + 1, rr := t}
    have e₂ : update (update σ₁.stk K.Rr (cnt true t)) K.R
        (true :: update σ₁.stk K.Rr (cnt true t) K.R) = σ₂.stk := by
      funext k; cases k <;> simp [σ₂, σ₁, MS.stk, cnt_succ]
    rw [e₂] at r₃
    obtain ⟨v', P', s', r₄⟩ := ih σ₂ (Flag.tag true) rfl (by simp [σ₂, σ₁]; omega)
      (by simp [σ₂, σ₁]) (by simp [σ₂, σ₁]) (by simpa [σ₂, σ₁] using hj)
      (by simpa [σ₂, σ₁] using hjr) (by simpa [σ₂, σ₁] using hP₁)
    refine ⟨v', P', s', runLe_cfg g ((r₁.trans ((r₂.trans r₃).le le_rfl)).trans r₄ |>.mono ?_) ?_⟩
    · have e : rowB g σ₂ = rowB g σ := by simp [rowB, cellBm, σ₂, σ₁]
      rw [e]
      have : 3 ≤ rowB g σ := by simp only [rowB]; omega
      rw [Nat.succ_mul (t + 1)]
      omega
    · simp only [TM2.Cfg.mk.injEq, true_and]
      refine congrArg MS.stk ?_
      apply MS.ext <;> simp [σ₂, σ₁, List.range'_succ, List.flatMap_cons,
        itemsBits_reverse_append]
      omega

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid.ItemsMachine
