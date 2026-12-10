/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Emit.ItemsMachine.Item

/-!
# The items machine: ladders, stations and cells

Runs of the items machine over a ladder, the reset of the ladder counters, the fixed vertices
and the ladders of a cell, and all the stations of a cell, from its first item to its end.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid.ItemsMachine

open Turing Function MetaMathlibExt.TM2Program

variable (g : GridRule)

theorem after_ladder {c : Ctx} {κ : Fin g.nKinds} (h : g.B₀ ≤ κ.val) : after g c κ = .ls c κ := by
  simp [after, show ¬ κ.val < g.B₀ by omega]

theorem after_fixed {c : Ctx} {κ : Fin g.nKinds} (h : κ.val < g.B₀) :
    after g c κ = station g c (nextK g κ) := by
  simp [after, h]

/-- **Ladder item:** the item `(descCode p fr fs κ (bflags k j), r, s, j)` of ladder index `j`
in a ladder of kind `κ`, for the context `c = (p, fr, fs)`. -/
def ladItem (c : Ctx) (κ k r s j : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (g.descCode c.1.val c.2.1.val c.2.2.val κ (bflags k j), r, s, j)

/-! ### A ladder -/

/- **A ladder.** From the first remaining item at index `j` with `t` indices left, the items
`j, …, j + t` are written and the machine reaches the reset of the ladder counters. -/
theorem ladder_run (c : Ctx) (κ : Fin g.nKinds) (hκ : g.B₀ ≤ κ.val) :
    ∀ (t : ℕ) (σ : MS) (v : Bool), σ.jr = t → σ.j + t + 1 = σ.k →
      ∃ v', RunLe (prog g) ((t + 1) * (2 * (σ.r + σ.s + σ.k) + 14))
        ⟨some (.itA c κ), v, σ.stk⟩
        ⟨some (.ji0 c (nextK g κ)), v', {σ with j := σ.j + t, jr := 0, buf :=
          (itemsBits ((List.range' σ.j (t + 1)).map
            (ladItem g c κ.val σ.k σ.r σ.s))).reverse ++ σ.buf}.stk⟩ := by
  intro t
  induction t with
  | zero =>
    intro σ v ht hk
    have r₁ := item_run g c κ σ v (by omega)
    rw [after_ladder g hκ] at r₁
    have r₂ := decr_run_zero (M := prog g) (self := .ls c κ) (ifZero := .ji0 c (nextK g κ))
      (ifPos := .lj c κ) rfl false (S := {σ with buf := (itemBits (g.descCode c.1.val
        c.2.1.val c.2.2.val κ.val (bflags σ.k σ.j), σ.r, σ.s, σ.j)).reverse ++ σ.buf}.stk)
      (by simp [MS.stk, ht])
    refine ⟨false, runLe_cfg g (((r₁.trans r₂).le le_rfl).mono (by nlinarith)) ?_⟩
    simp only [TM2.Cfg.mk.injEq, true_and]
    refine ⟨rfl, congrArg MS.stk ?_⟩
    apply MS.ext <;> simp [ht, itemsBits, ladItem]
  | succ t ih =>
    intro σ v ht hk
    have r₁ := item_run g c κ σ v (by omega)
    rw [after_ladder g hκ] at r₁
    set σ₁ : MS := {σ with buf := (itemBits (g.descCode c.1.val c.2.1.val c.2.2.val κ.val
      (bflags σ.k σ.j), σ.r, σ.s, σ.j)).reverse ++ σ.buf}
    have r₂ := decr_run_pos (M := prog g) (self := .ls c κ) (ifZero := .ji0 c (nextK g κ))
      (ifPos := .lj c κ) rfl false (S := σ₁.stk) (x := true) (r := cnt true t)
      (by simp [σ₁, MS.stk, ht, cnt_succ])
    have r₃ := incr_run (M := prog g) (self := .lj c κ) (next := .itA c κ) (k := K.J) (u := true)
      rfl (Flag.tag true) (update σ₁.stk K.Jr (cnt true t))
    set σ₂ : MS := {σ₁ with j := σ.j + 1, jr := t}
    have e₂ : update (update σ₁.stk K.Jr (cnt true t)) K.J
        (true :: update σ₁.stk K.Jr (cnt true t) K.J) = σ₂.stk := by
      funext k; cases k <;> simp [σ₂, σ₁, MS.stk, cnt_succ]
    rw [e₂] at r₃
    obtain ⟨v', r₄, -⟩ : ∃ v', RunLe (prog g) ((t + 1) * (2 * (σ₂.r + σ₂.s + σ₂.k) + 14))
        ⟨some (.itA c κ), Flag.tag true, σ₂.stk⟩ _ ∧ True :=
      (ih σ₂ (Flag.tag true) rfl (by simp [σ₂, σ₁]; omega)).imp fun _ h => ⟨h, trivial⟩
    refine ⟨v', runLe_cfg g ((((r₁.trans r₂).trans r₃).le le_rfl).trans r₄ |>.mono ?_) ?_⟩
    · simp only [σ₂, σ₁]
      nlinarith
    · simp only [TM2.Cfg.mk.injEq, true_and]
      refine congrArg MS.stk ?_
      apply MS.ext <;> simp [σ₂, σ₁, List.range'_succ, itemsBits_cons, ladItem]
      omega

/-! ### Resetting the ladder counters -/

/- **Reset of the ladder counters.** `J := 0` and `Jr := k - 1`, then the station `κ`. -/
theorem jinit_run (c : Ctx) (κ : Fin g.nKinds) (σ : MS) (v : Bool) (hjr : σ.jr = 0)
    (hk : 1 ≤ σ.k) :
    ∃ v', RunLe (prog g) (σ.j + 2 * σ.k + 4) ⟨some (.ji0 c κ), v, σ.stk⟩
      ⟨some (station g c κ), v', {σ with j := 0, jr := σ.k - 1}.stk⟩ := by
  have r₁ := xfer_run (M := prog g) (self := .ji0 c κ) (next := .ji1 c κ) (k := K.J) (ps := [])
    rfl (by simp) (by simp) true σ.j v σ.stk (by simp [MS.stk])
  have e₁ : addU [] σ.j (update σ.stk K.J []) = {σ with j := 0}.stk := by
    funext k; cases k <;> simp [MS.stk, addU]
  rw [e₁] at r₁
  have r₂ := copy_run (M := prog g) (l₁ := .ji1 c κ) (l₂ := .ji2 c κ) (next := .ji3 c κ)
    (a := K.Kc) (c := K.Jr) (t := K.Tmp) (ua := true) (uc := true) (ut := true) rfl rfl
    (by decide) (by decide) (by decide) σ.k 0 (Flag.tag false) {σ with j := 0}.stk
    (by simp [MS.stk]) (by simp [MS.stk, hjr]) (by simp [MS.stk])
  have r₃ : Run (prog g) 1 ⟨some (.ji3 c κ), Flag.tag false,
      update ({σ with j := 0} : MS).stk K.Jr (cnt true (σ.k + 0))⟩
      ⟨some (station g c κ), Flag.tag false, {σ with j := 0, jr := σ.k - 1}.stk⟩ := by
    refine Run.single ?_
    simp only [prog, TM2.stepAux, TM2.Cfg.mk.injEq, true_and]
    funext k
    obtain ⟨k', hk'⟩ : ∃ k', σ.k = k' + 1 := ⟨σ.k - 1, by omega⟩
    cases k <;> simp [MS.stk, hk', cnt_succ]
  exact ⟨_, ((r₁.trans (r₂.trans r₃)).le le_rfl).mono (by omega)⟩

/-! ### The stations of a cell -/

/-- **Fixed-vertex item:** the item `(descCode p fr fs a (bflags k 0), r, s, 0)` of fixed
vertex `a`, for the context `c = (p, fr, fs)`. -/
def fixItem (c : Ctx) (k r s a : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (g.descCode c.1.val c.2.1.val c.2.2.val a (bflags k 0), r, s, 0)

/- **Fixed vertices.** From station `a` to station `B₀`, the items of the fixed vertices
`a, …, B₀ - 1`. -/
theorem fixed_run (c : Ctx) : ∀ (t a : ℕ) (σ : MS) (v : Bool) (κ κ' : Fin g.nKinds),
    a + t = g.B₀ → κ.val = a → κ'.val = g.B₀ → σ.j = 0 → σ.jr + 1 = σ.k →
    ∃ v', RunLe (prog g) (t * (2 * (σ.r + σ.s) + 11)) ⟨some (station g c κ), v, σ.stk⟩
      ⟨some (station g c κ'), v', {σ with buf :=
        (itemsBits ((List.range' a t).map (fixItem g c σ.k σ.r σ.s))).reverse ++ σ.buf}.stk⟩ := by
  intro t
  induction t with
  | zero =>
    intro a σ v κ κ' ha hκ hκ' _ _
    have : κ = κ' := Fin.ext (by omega)
    subst this
    refine ⟨v, runLe_cfg g (RunLe.refl _ _) ?_⟩
    simp only [TM2.Cfg.mk.injEq, true_and]
    exact congrArg MS.stk (by apply MS.ext <;> simp [itemsBits])
  | succ t ih =>
    intro a σ v κ κ' ha hκ hκ' hj hjr
    have hlt : κ.val < g.B₀ + g.B₁ := by omega
    rw [station_lt g hlt]
    have r₁ := item_run g c κ σ v (by omega)
    rw [after_fixed g (by omega)] at r₁
    set σ₁ : MS := {σ with buf := (itemBits (g.descCode c.1.val c.2.1.val c.2.2.val κ.val
      (bflags σ.k σ.j), σ.r, σ.s, σ.j)).reverse ++ σ.buf}
    have hn : (nextK g κ).val = a + 1 := by
      rw [nextK_val g (by simp [GridRule.nKinds]; omega)]; omega
    obtain ⟨v', r₂⟩ := ih (a + 1) σ₁ false (nextK g κ) κ' (by omega) hn hκ' (by simp [σ₁, hj])
      (by simp [σ₁]; omega)
    refine ⟨v', runLe_cfg g ((r₁.le le_rfl).trans r₂ |>.mono ?_) ?_⟩
    · simp only [σ₁, hj]
      nlinarith
    · simp only [TM2.Cfg.mk.injEq, true_and]
      refine congrArg MS.stk ?_
      apply MS.ext <;> simp [σ₁, List.range'_succ, itemsBits_cons, fixItem, hj, hκ]

/-- **Per-ladder step bound:** $k(2(r + s + k) + 14) + 3k + 4$ for the ladder length, row and
column of a main-phase configuration. -/
def ladBound (σ : MS) : ℕ := σ.k * (2 * (σ.r + σ.s + σ.k) + 14) + 3 * σ.k + 4

/- **Ladders.** From the station of ladder `ℓ` to the end of the cell, the items of the
ladders `ℓ, …, B₁ - 1`. -/
theorem ladders_run (c : Ctx) : ∀ (t ℓ : ℕ) (σ : MS) (v : Bool) (κ : Fin g.nKinds),
    ℓ + t = g.B₁ → κ.val = g.B₀ + ℓ → σ.j = 0 → σ.jr + 1 = σ.k →
    ∃ v', RunLe (prog g) (t * ladBound σ) ⟨some (station g c κ), v, σ.stk⟩
      ⟨some .ce, v', {σ with buf := (itemsBits ((List.range' ℓ t).flatMap fun ℓ =>
        (List.range σ.k).map (ladItem g c (g.B₀ + ℓ) σ.k σ.r σ.s))).reverse ++ σ.buf}.stk⟩ := by
  intro t
  induction t with
  | zero =>
    intro ℓ σ v κ hℓ hκ _ _
    rw [station_end g (by omega)]
    refine ⟨v, runLe_cfg g (RunLe.refl _ _) ?_⟩
    simp only [TM2.Cfg.mk.injEq, true_and]
    exact congrArg MS.stk (by apply MS.ext <;> simp [itemsBits])
  | succ t ih =>
    intro ℓ σ v κ hℓ hκ hj hjr
    rw [station_lt g (by omega)]
    obtain ⟨v₁, r₁⟩ := ladder_run g c κ (by omega) σ.jr σ v rfl (by omega)
    set σ₁ : MS := {σ with j := σ.j + σ.jr, jr := 0, buf := (itemsBits ((List.range' σ.j
      (σ.jr + 1)).map (ladItem g c κ.val σ.k σ.r σ.s))).reverse ++ σ.buf}
    obtain ⟨v₂, r₂⟩ := jinit_run g c (nextK g κ) σ₁ v₁ rfl (by simp [σ₁]; omega)
    set σ₂ : MS := {σ₁ with j := 0, jr := σ₁.k - 1}
    have hn : (nextK g κ).val = g.B₀ + (ℓ + 1) := by
      rw [nextK_val g (by simp [GridRule.nKinds]; omega)]; omega
    obtain ⟨v₃, r₃⟩ := ih (ℓ + 1) σ₂ v₂ (nextK g κ) (by omega) hn rfl (by simp [σ₂, σ₁]; omega)
    refine ⟨v₃, runLe_cfg g ((r₁.trans r₂).trans r₃ |>.mono ?_) ?_⟩
    · have e₂ : ladBound σ₂ = ladBound σ := by simp [ladBound, σ₂, σ₁]
      rw [e₂]
      simp only [ladBound, σ₁, hj]
      have : σ.jr + 1 = σ.k := hjr
      nlinarith
    · simp only [TM2.Cfg.mk.injEq, true_and]
      refine congrArg MS.stk ?_
      have hr : List.range' σ.j (σ.jr + 1) = List.range σ.k := by
        rw [hj, hjr, List.range_eq_range']
      simp only [σ₂, σ₁, hr]
      apply MS.ext <;> simp [List.range'_succ, hj, hκ, itemsBits_reverse_append]
      omega

theorem cellItems_eq (c : Ctx) (k r s : ℕ) : g.cellItems k c.1.val c.2.1.val c.2.2.val r s =
    (List.range g.B₀).map (fixItem g c k r s) ++
      (List.range g.B₁).flatMap fun ℓ => (List.range k).map (ladItem g c (g.B₀ + ℓ) k r s) :=
  rfl

/- **The stations of a cell.** From station `0` to the end of the cell, the items of the cell
with the slot code and flags of the context. -/
theorem stations_run (c : Ctx) (σ : MS) (v : Bool) (hj : σ.j = 0) (hjr : σ.jr + 1 = σ.k) :
    ∃ v', RunLe (prog g) (g.B₀ * (2 * (σ.r + σ.s) + 11) + g.B₁ * ladBound σ)
      ⟨some (station g c (κ0 g)), v, σ.stk⟩
      ⟨some .ce, v', {σ with buf := (itemsBits (g.cellItems σ.k c.1.val c.2.1.val c.2.2.val
        σ.r σ.s)).reverse ++ σ.buf}.stk⟩ := by
  obtain ⟨v₁, r₁⟩ := fixed_run g c g.B₀ 0 σ v (κ0 g) ⟨g.B₀, by simp only [GridRule.nKinds]; omega⟩
    (by omega) rfl rfl hj hjr
  set σ₁ : MS := {σ with buf :=
    (itemsBits ((List.range' 0 g.B₀).map (fixItem g c σ.k σ.r σ.s))).reverse ++ σ.buf}
  obtain ⟨v₂, r₂⟩ := ladders_run g c g.B₁ 0 σ₁ v₁ ⟨g.B₀, by simp only [GridRule.nKinds]; omega⟩
    (by omega) (by simp) (by simp [σ₁, hj]) (by simp [σ₁, hjr])
  refine ⟨v₂, runLe_cfg g ((r₁.trans r₂).mono ?_) ?_⟩
  · simp [σ₁, ladBound]
  · simp only [TM2.Cfg.mk.injEq, true_and]
    refine congrArg MS.stk ?_
    rw [cellItems_eq]
    apply MS.ext <;> simp [σ₁, itemsBits_reverse_append, ← List.range_eq_range']

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid.ItemsMachine
