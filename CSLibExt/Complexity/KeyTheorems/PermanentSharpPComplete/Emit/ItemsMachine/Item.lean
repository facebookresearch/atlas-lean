/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Emit.ItemsMachine.Prog
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# The items machine: one item

Facts about the bits of items and about the labels of the items machine, and its run that
writes one item.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid.ItemsMachine

open Turing Function MetaMathlibExt.TM2Program

variable (g : GridRule)

theorem run_cfg {n : ℕ} {c d d' : TM2.Cfg Γ (Lab g.nKinds) Bool} (h : Run (prog g) n c d)
    (e : d = d') : Run (prog g) n c d' := e ▸ h

theorem runLe_cfg {n : ℕ} {c d d' : TM2.Cfg Γ (Lab g.nKinds) Bool} (h : RunLe (prog g) n c d)
    (e : d = d') : RunLe (prog g) n c d' := e ▸ h

theorem unary_reverse (n : ℕ) : (unary n).reverse = false :: cnt true n := by
  simp [unary, cnt]

theorem itemBits_reverse (d r s j : ℕ) : (itemBits (d, r, s, j)).reverse =
    (false :: cnt true j) ++ (false :: cnt true s) ++ (false :: cnt true r) ++
      (false :: cnt true d) := by
  simp [itemBits, unary_reverse]

theorem itemsBits_reverse_append (A B : List (ℕ × ℕ × ℕ × ℕ)) :
    (itemsBits (A ++ B)).reverse = (itemsBits B).reverse ++ (itemsBits A).reverse := by
  simp [itemsBits]

theorem itemsBits_cons (x : ℕ × ℕ × ℕ × ℕ) (xs : List (ℕ × ℕ × ℕ × ℕ)) :
    itemsBits (x :: xs) = itemBits x ++ itemsBits xs := by
  simp [itemsBits]

/-- **The value copied in copy phase `w`:** the row `r` for $w = 0$, the column `s` for
$w = 1$, and the ladder index `j` otherwise. -/
def MS.w (σ : MS) (w : Fin 3) : ℕ := if w.val = 0 then σ.r else if w.val = 1 then σ.s else σ.j

theorem nextK_val {κ : Fin g.nKinds} (h : κ.val + 1 < g.nKinds) : (nextK g κ).val = κ.val + 1 := by
  simp [nextK, h]

theorem station_lt {c : Ctx} {κ : Fin g.nKinds} (h : κ.val < g.B₀ + g.B₁) :
    station g c κ = .itA c κ := by
  simp [station, h]

theorem station_end {c : Ctx} {κ : Fin g.nKinds} (h : κ.val = g.B₀ + g.B₁) :
    station g c κ = .ce := by
  simp [station, h]

/-! ### Writing one item -/

private theorem itA_run (c : Ctx) (κ : Fin g.nKinds) (σ : MS) (v : Bool) :
    ∃ v', Run (prog g) 1 ⟨some (.itA c κ), v, σ.stk⟩
      ⟨some (.itB c κ (decide (σ.j = 0))), v', σ.stk⟩ := by
  rcases hj : σ.j with _ | j
  · exact ⟨false, Run.single (by simp [prog, TM2.stepAux, MS.stk, hj])⟩
  · exact ⟨true, Run.single (by simp [prog, TM2.stepAux, MS.stk, hj, cnt_succ])⟩

private theorem itB_run (c : Ctx) (κ : Fin g.nKinds) (jz : Bool) (σ : MS) (v : Bool) :
    ∃ v', Run (prog g) 1 ⟨some (.itB c κ jz), v, σ.stk⟩
      ⟨some (.cp0 0 c κ), v', {σ with buf :=
        (unary (dOf g c κ jz (decide (σ.jr = 0)))).reverse ++ σ.buf}.stk⟩ := by
  rcases hj : σ.jr with _ | j
  · refine ⟨false, Run.single ?_⟩
    simp only [prog, TM2.stepAux, MS.stk, hj, stepAux_pushList]
    simp only [cnt_zero, List.head?_nil, Option.isSome_none, id_eq, decide_true,
      Bool.cond_false]
    congr 2
    funext k; cases k <;> simp [MS.stk, hj]
  · refine ⟨true, Run.single ?_⟩
    simp only [prog, TM2.stepAux, MS.stk, hj, stepAux_pushList]
    simp only [cnt_succ, List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true,
      Nat.add_one_ne_zero, decide_false]
    congr 2
    funext k; cases k <;> simp [MS.stk, hj]

private theorem copy_run_w (w : Fin 3) (c : Ctx) (κ : Fin g.nKinds) (σ : MS) (v : Bool) :
    Run (prog g) (2 * σ.w w + 3) ⟨some (.cp0 w c κ), v, σ.stk⟩
      ⟨some (cpNext g w c κ), false,
        {σ with buf := false :: (cnt true (σ.w w) ++ σ.buf)}.stk⟩ := by
  have hw : σ.stk (wStack w) = cnt true (σ.w w) := by
    fin_cases w <;> simp [wStack, MS.w, MS.stk]
  have hne : wStack w ≠ K.Tmp := by fin_cases w <;> decide
  have hne' : wStack w ≠ K.Buf := by fin_cases w <;> decide
  have r₁ := xfer_run (M := prog g) (self := .cp0 w c κ) (next := .cp1 w c κ) rfl
    (pair_nodupKeys _ _ (by decide)) (by simp [hne, hne']) true (σ.w w) v σ.stk hw
  set S₁ := addU [⟨K.Buf, true⟩, ⟨K.Tmp, true⟩] (σ.w w) (update σ.stk (wStack w) [])
  have h₁ : S₁ K.Tmp = cnt true (σ.w w) := by
    simp [S₁, addU, update_of_ne hne.symm, MS.stk]
  have r₂ := xfer_run (M := prog g) (self := .cp1 w c κ) (next := .cp2 w c κ) rfl
    (single_nodupKeys _) (by simp [hne.symm]) true (σ.w w) false S₁ h₁
  have r₃ : Run (prog g) 1 ⟨some (.cp2 w c κ), false,
      addU [⟨wStack w, true⟩] (σ.w w) (update S₁ K.Tmp [])⟩
      ⟨some (cpNext g w c κ), false,
        {σ with buf := false :: (cnt true (σ.w w) ++ σ.buf)}.stk⟩ := by
    refine Run.single ?_
    simp only [prog, TM2.stepAux]
    congr 2
    funext k
    fin_cases w <;> cases k <;> simp [S₁, addU, MS.stk, MS.w, wStack]
  exact ((r₁.trans r₂).trans r₃).of_eq (by omega)

theorem dOf_eq (c : Ctx) (κ : Fin g.nKinds) {j jr k : ℕ} (h : j + jr + 1 = k) :
    dOf g c κ (decide (j = 0)) (decide (jr = 0)) =
      g.descCode c.1.val c.2.1.val c.2.2.val κ.val (bflags k j) := by
  have hjr : (jr = 0) ↔ (j + 1 = k) := by omega
  simp only [dOf, flagsOf, bflags, decide_eq_true_eq, hjr]

/- **Writing one item.** From `itA c κ`, the item `(d, r, s, j)` is appended to the reversed
output, with `d` the descriptor code of the context, kind `κ` and ladder flags of `j`. -/
theorem item_run (c : Ctx) (κ : Fin g.nKinds) (σ : MS) (v : Bool) (hk : σ.j + σ.jr + 1 = σ.k) :
    Run (prog g) (2 * (σ.r + σ.s + σ.j) + 11) ⟨some (.itA c κ), v, σ.stk⟩
      ⟨some (after g c κ), false, {σ with buf := (itemBits (g.descCode c.1.val c.2.1.val
        c.2.2.val κ.val (bflags σ.k σ.j), σ.r, σ.s, σ.j)).reverse ++ σ.buf}.stk⟩ := by
  obtain ⟨v₁, r₁⟩ := itA_run g c κ σ v
  obtain ⟨v₂, r₂⟩ := itB_run g c κ (decide (σ.j = 0)) σ v₁
  set σ₁ : MS := {σ with buf := (unary (dOf g c κ (decide (σ.j = 0))
    (decide (σ.jr = 0)))).reverse ++ σ.buf}
  have r₃ := copy_run_w g 0 c κ σ₁ v₂
  set σ₂ : MS := {σ₁ with buf := false :: (cnt true (σ₁.w 0) ++ σ₁.buf)}
  have r₄ := copy_run_w g 1 c κ σ₂ false
  set σ₃ : MS := {σ₂ with buf := false :: (cnt true (σ₂.w 1) ++ σ₂.buf)}
  have r₅ := copy_run_w g 2 c κ σ₃ false
  have hfin : ({σ₃ with buf := false :: (cnt true (σ₃.w 2) ++ σ₃.buf)} : MS) =
      {σ with buf := (itemBits (g.descCode c.1.val c.2.1.val c.2.2.val κ.val (bflags σ.k σ.j),
        σ.r, σ.s, σ.j)).reverse ++ σ.buf} := by
    simp only [σ₃, σ₂, σ₁, MS.w, itemBits_reverse, ← dOf_eq g c κ hk, unary_reverse]
    simp
  have hc2 : cpNext g 2 c κ = after g c κ := by simp [cpNext]
  have e0 : cpNext g 0 c κ = .cp0 1 c κ := by simp [cpNext]
  have e1 : cpNext g 1 c κ = .cp0 2 c κ := by simp [cpNext]
  rw [e0] at r₃
  rw [e1] at r₄
  rw [hfin, hc2] at r₅
  refine ((((r₁.trans r₂).trans r₃).trans r₄).trans r₅).of_eq ?_
  simp [σ₃, σ₂, σ₁, MS.w]
  omega

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid.ItemsMachine
