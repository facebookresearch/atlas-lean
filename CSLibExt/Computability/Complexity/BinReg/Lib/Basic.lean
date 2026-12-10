/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Lib.WP
public import Mathlib.Data.Nat.Size

/-!
# Conventions of the macro library

The macro library and the AKS program run on `128` registers. Register `0` always holds `0` and
register `1` always holds `1`; no macro writes them. Each macro owns a band of registers: it
reads its inputs from and writes its outputs to its band, and it changes no register below the
lowest register of its band (`Frame`). A macro that calls lower-level macros sits in a lower
band than theirs, so the registers of a caller survive the macros it calls.

This file also collects the facts about `Nat.size` that bound the iterations of the loops.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function

/-- **The register file of the macro library.** -/
abbrev Rg := Regs 128

/-- **No operation.** Copying register `0` onto itself. -/
def skip : Stmt 128 := .copy 0 0

/-- **Frames.** `Frame L σ σ'`: the registers below `L` agree in `σ` and `σ'`. -/
def Frame (L : ℕ) (σ σ' : Rg) : Prop := ∀ j : Fin 128, j.val < L → σ' j = σ j

/-- **Constant registers.** Register `0` holds `0` and register `1` holds `1`. -/
def Consts (σ : Rg) : Prop := σ 0 = 0 ∧ σ 1 = 1

/-- **Updates above the constants keep them.** -/
theorem Consts.upd {σ : Rg} (h : Consts σ) (i : Fin 128) (v : ℕ) (hi : 2 ≤ i.val := by decide) :
    Consts (Function.update σ i v) := by
  refine ⟨?_, ?_⟩ <;> rw [Function.update_of_ne] <;> first | exact h.1 | exact h.2 |
    (intro hh; subst hh; simp at hi)

namespace WP

theorem skip {σ : Rg} {Q : Rg → Prop} (h : Q σ) : WP BinReg.skip σ 1 Q :=
  WP.copy 0 0 (by simpa using h)

end WP

namespace Frame

theorem refl (L : ℕ) (σ : Rg) : Frame L σ σ := fun _ _ => rfl

theorem trans {L : ℕ} {σ₁ σ₂ σ₃ : Rg} (h₁ : Frame L σ₁ σ₂) (h₂ : Frame L σ₂ σ₃) :
    Frame L σ₁ σ₃ := fun j hj => (h₂ j hj).trans (h₁ j hj)

theorem mono {L L' : ℕ} {σ σ' : Rg} (h : Frame L σ σ') (hL : L' ≤ L) : Frame L' σ σ' :=
  fun j hj => h j (lt_of_lt_of_le hj hL)

theorem update {L : ℕ} {σ : Rg} (i : Fin 128) (hi : L ≤ i.val) (v : ℕ) :
    Frame L σ (Function.update σ i v) := fun j hj => by
  rw [Function.update_of_ne]
  intro h
  subst h
  omega

/-- **Extending a frame by an update above it.** -/
theorem upd {L : ℕ} {σ τ : Rg} (h : Frame L σ τ) (i : Fin 128) (v : ℕ)
    (hi : L ≤ i.val := by decide) : Frame L σ (Function.update τ i v) :=
  h.trans (Frame.update i hi v)

/-- **Composing a frame with a wider one.** -/
theorem trans_mono {L L' : ℕ} {σ τ τ' : Rg} (h : Frame L σ τ) (h' : Frame L' τ τ')
    (hL : L ≤ L') : Frame L σ τ' :=
  h.trans (h'.mono hL)

theorem consts {L : ℕ} {σ σ' : Rg} (h : Frame L σ σ') (hL : 2 ≤ L) (hc : Consts σ) :
    Consts σ' := ⟨(h 0 (by simp; omega)).trans hc.1, (h 1 (by simp; omega)).trans hc.2⟩

end Frame

/-- **Updates above a frame.** -/
@[simp] theorem frame_update_right_iff {L : ℕ} {σ τ : Rg} {i : Fin 128} {v : ℕ}
    (hi : L ≤ i.val) : Frame L σ (Function.update τ i v) ↔ Frame L σ τ := by
  constructor
  · intro h j hj
    rw [← h j hj, Function.update_of_ne]
    intro hh
    subst hh
    omega
  · intro h
    exact h.trans (Frame.update i hi v)

@[simp] theorem frame_self {L : ℕ} {σ : Rg} : Frame L σ σ := Frame.refl L σ

/-- **Updates above the constants.** -/
@[simp] theorem consts_update_iff {σ : Rg} {i : Fin 128} {v : ℕ} (hi : 2 ≤ i.val) :
    Consts (Function.update σ i v) ↔ Consts σ := by
  unfold Consts
  rw [Function.update_of_ne, Function.update_of_ne] <;>
  · intro hh
    subst hh
    simp at hi

/-- **Register-file normalization.** Read registers through updates at literal indices and
merge repeated updates of one register. -/
macro "norm_regs" : tactic =>
  `(tactic| try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
    Function.update_of_ne, Function.update_idem])

/-- **Register-file normalization in a hypothesis.** -/
macro "norm_regs" " at " h:ident : tactic =>
  `(tactic| try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
    Function.update_of_ne, Function.update_idem] at $h:ident)

/-- **Halving shortens.** -/
theorem size_div_two_lt {b : ℕ} (hb : 0 < b) : Nat.size (b / 2) < Nat.size b := by
  have h1 : 0 < Nat.size b := Nat.size_pos.mpr hb
  have h2 : b < 2 ^ Nat.size b := Nat.lt_size_self b
  have h3 : b / 2 < 2 ^ (Nat.size b - 1) := by
    have : 2 ^ Nat.size b = 2 * 2 ^ (Nat.size b - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  have := Nat.size_le.mpr h3
  omega

/-- **Bit length bound.** -/
theorem size_le_of_lt {b B : ℕ} (h : b < 2 ^ B) : Nat.size b ≤ B := Nat.size_le.mpr h

end Cslib.Complexity.BinReg
