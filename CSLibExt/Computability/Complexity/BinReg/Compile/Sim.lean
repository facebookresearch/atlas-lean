/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Compile.Instr
public import Mathlib.Tactic.Linarith

/-!
# The register machine simulates binary register programs

If a structured program `s`, laid out in the flat code `G` at address `a` with exit `e`, runs
from registers `σ` to `σ'` in `t` steps, then the register machine goes from address `a` to
address `e`, turning a representation of `σ` with registers of at most `B` bits into a
representation of `σ'` with registers of at most `B + t` bits, within `t (8 (B + t) + 8)` steps
(`sim`).
-/

@[expose] public section

namespace Cslib.Complexity.BinReg.Compile

open Turing Function MetaMathlibExt.TM2Program

/-- **Simulation cost.** The number of machine steps allowed for `t` program steps from
registers of at most `B` bits. -/
def cost (t B : ℕ) : ℕ := t * (8 * (B + t) + 8)

/-- **The cost grows with the register length.** -/
theorem cost_mono_left {t B B' : ℕ} (h : B ≤ B') : cost t B ≤ cost t B' :=
  Nat.mul_le_mul_left _ (by omega)

private theorem cost_seq (t₁ t₂ B : ℕ) : cost t₁ B + cost t₂ (B + t₁) ≤ cost (t₁ + t₂) B := by
  unfold cost
  have : t₁ * (8 * (B + t₁) + 8) ≤ t₁ * (8 * (B + (t₁ + t₂)) + 8) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : (t₁ + t₂) * (8 * (B + (t₁ + t₂)) + 8) =
      t₁ * (8 * (B + (t₁ + t₂)) + 8) + t₂ * (8 * (B + t₁ + t₂) + 8) := by ring
  omega

private theorem cost_cond (t B : ℕ) : 8 * B + 8 + cost t B ≤ cost (t + 1) B := by
  unfold cost
  have : t * (8 * (B + t) + 8) ≤ t * (8 * (B + (t + 1)) + 8) := Nat.mul_le_mul_left _ (by omega)
  have e : (t + 1) * (8 * (B + (t + 1)) + 8) = t * (8 * (B + (t + 1)) + 8) + (8 * (B + t) + 16) :=
    by ring
  omega

private theorem cost_one (B : ℕ) : 8 * B + 8 ≤ cost 1 B := by unfold cost; omega

variable {R N : ℕ} {G : ℕ → Option (Ins R)} {iIn iOut : Fin R}

/-- **One primitive statement.** -/
private theorem sim_prim {op : Op} {i j k : Fin R} {a e : ℕ}
    (hG : G a = some (.prim op i j k e)) (ha : a + 1 ≤ N) {S : Stks R} {σ : Regs R}
    {B : ℕ} (hS : Good S σ B) (val : ℕ)
    (hval : ∀ a b : List Bool, bv a = σ j → bv b = σ k →
      bv (if (trun op (start op) (zipO a b)).2 then (trun op (start op) (zipO a b)).1
        else []) = val)
    (v : Bool) :
    ∃ v' S', RunLe (mprog N G iIn iOut) (cost 1 B) ⟨some (.cpA1 (toPc N a)), v, S⟩
      ⟨some (.cpA1 (toPc N e)), v', S'⟩ ∧ Good S' (update σ i val) (B + 1) := by
  have hG' : G (toPc N a).val = some (.prim op i j k e) := by rw [toPc_val N (by omega)]; exact hG
  obtain ⟨v', S', r, hS'⟩ := prim_run (iIn := iIn) (iOut := iOut) hG' hS val hval v
  exact ⟨v', S', r.mono (cost_one B), hS'⟩

/-- **The register machine simulates `Exec`.** -/
theorem sim {s : Stmt R} {σ σ' : Regs R} {t : ℕ} (h : Exec s σ σ' t) :
    ∀ (a e : ℕ), Placed G s a e → a + size s ≤ N → e ≤ N → ∀ (S : Stks R) (B : ℕ),
      Good S σ B → ∀ v : Bool, ∃ v' S', RunLe (mprog N G iIn iOut) (cost t B)
        ⟨some (.cpA1 (toPc N a)), v, S⟩ ⟨some (.cpA1 (toPc N e)), v', S'⟩ ∧ Good S' σ' (B + t) := by
  induction h with
  | zero i σ =>
      intro a e hP ha he S B hS v
      refine sim_prim hP ha hS 0 (fun x y _ _ => ?_) v
      rw [show start Op.zero = (false, false) from rfl, trun_zero]; rfl
  | inc i σ =>
      intro a e hP ha he S B hS v
      refine sim_prim hP ha hS _ (fun x y hx _ => ?_) v
      obtain ⟨h1, h2⟩ := trun_inc true false x y
      rw [show start Op.inc = (true, false) from rfl, h2, ite_eq_left rfl, h1, hx]; rfl
  | copy i j σ =>
      intro a e hP ha he S B hS v
      refine sim_prim hP ha hS _ (fun x y hx _ => ?_) v
      obtain ⟨h1, h2⟩ := bv_trun_copy (start Op.copy) x y
      rw [h2, ite_eq_left rfl, h1, hx]
  | add i j k σ =>
      intro a e hP ha he S B hS v
      refine sim_prim hP ha hS _ (fun x y hx hy => ?_) v
      obtain ⟨h1, h2⟩ := trun_add false false x y
      rw [show start Op.add = (false, false) from rfl, h2, ite_eq_left rfl, h1, hx, hy]; rfl
  | sub i j k σ =>
      intro a e hP ha he S B hS v
      refine sim_prim hP ha hS _ (fun x y hx hy => ?_) v
      rw [show start Op.sub = (false, false) from rfl, trun_sub, hx, hy]
  | dbl i σ =>
      intro a e hP ha he S B hS v
      refine sim_prim hP ha hS _ (fun x y hx _ => ?_) v
      obtain ⟨h1, h2⟩ := trun_dbl false false x y
      rw [show start Op.dbl = (false, false) from rfl, h2, ite_eq_left rfl, h1, hx]; simp
  | half i σ =>
      intro a e hP ha he S B hS v
      refine sim_prim hP ha hS _ (fun x y hx _ => ?_) v
      obtain ⟨h1, h2⟩ := trun_half false x y
      rw [show start Op.half = (false, false) from rfl, h2, ite_eq_left rfl, h1, hx]
  | @seq s u σ σ₁ σ₂ t₁ t₂ _ _ ih₁ ih₂ =>
      intro a e hP ha he S B hS v
      obtain ⟨hP₁, hP₂⟩ := hP
      simp only [size] at ha
      obtain ⟨v₁, S₁, r₁, hS₁⟩ := ih₁ a (a + size s) hP₁ (by omega) (by omega) S B hS v
      obtain ⟨v₂, S₂, r₂, hS₂⟩ := ih₂ (a + size s) e hP₂ (by omega) he S₁ (B + t₁) hS₁ v₁
      exact ⟨v₂, S₂, (r₁.trans r₂).mono (cost_seq t₁ t₂ B), by
        rw [← Nat.add_assoc]; exact hS₂⟩
  | @iteTrue c s u σ σ' t hc _ ih =>
      intro a e hP ha he S B hS v
      obtain ⟨hG, hP₁, -⟩ := hP
      simp only [size] at ha
      obtain ⟨op, j, k, hci, hev⟩ := condIns_eval c (a + 1) (a + 1 + size s) σ
      have hG' : G (toPc N a).val = some (.cond op j k (a + 1) (a + 1 + size s)) := by
        rw [toPc_val N (by omega), hG, hci]
      obtain ⟨v₁, S₁, r₁, hS₁⟩ := cond_run (iIn := iIn) (iOut := iOut) hG' hS (c.eval σ)
        (fun x y hx hy => hev x y hx hy) v
      rw [hc, ite_eq_left rfl] at r₁
      obtain ⟨v₂, S₂, r₂, hS₂⟩ := ih (a + 1) e hP₁ (by omega) he S₁ B hS₁ v₁
      exact ⟨v₂, S₂, (r₁.trans r₂).mono (by have := cost_cond t B; omega),
        hS₂.mono (by omega)⟩
  | @iteFalse c s u σ σ' t hc _ ih =>
      intro a e hP ha he S B hS v
      obtain ⟨hG, -, hP₂⟩ := hP
      simp only [size] at ha
      obtain ⟨op, j, k, hci, hev⟩ := condIns_eval c (a + 1) (a + 1 + size s) σ
      have hG' : G (toPc N a).val = some (.cond op j k (a + 1) (a + 1 + size s)) := by
        rw [toPc_val N (by omega), hG, hci]
      obtain ⟨v₁, S₁, r₁, hS₁⟩ := cond_run (iIn := iIn) (iOut := iOut) hG' hS (c.eval σ)
        (fun x y hx hy => hev x y hx hy) v
      rw [hc, ite_eq_right (by simp)] at r₁
      obtain ⟨v₂, S₂, r₂, hS₂⟩ := ih (a + 1 + size s) e hP₂ (by omega) he S₁ B hS₁ v₁
      exact ⟨v₂, S₂, (r₁.trans r₂).mono (by have := cost_cond t B; omega),
        hS₂.mono (by omega)⟩
  | @loopFalse c body σ hc =>
      intro a e hP ha he S B hS v
      obtain ⟨hG, -⟩ := hP
      simp only [size] at ha
      obtain ⟨op, j, k, hci, hev⟩ := condIns_eval c (a + 1) e σ
      have hG' : G (toPc N a).val = some (.cond op j k (a + 1) e) := by
        rw [toPc_val N (by omega), hG, hci]
      obtain ⟨v₁, S₁, r₁, hS₁⟩ := cond_run (iIn := iIn) (iOut := iOut) hG' hS (c.eval σ)
        (fun x y hx hy => hev x y hx hy) v
      rw [hc, ite_eq_right (by simp)] at r₁
      exact ⟨v₁, S₁, r₁.mono (cost_one B), hS₁.mono (by omega)⟩
  | @loopTrue c body σ σ₁ σ₂ t₁ t₂ hc _ _ ih₁ ih₂ =>
      intro a e hP ha he S B hS v
      obtain ⟨hG, hP₁⟩ := hP
      have hP' : Placed G (.loop c body) a e := ⟨hG, hP₁⟩
      simp only [size] at ha
      obtain ⟨op, j, k, hci, hev⟩ := condIns_eval c (a + 1) e σ
      have hG' : G (toPc N a).val = some (.cond op j k (a + 1) e) := by
        rw [toPc_val N (by omega), hG, hci]
      obtain ⟨v₁, S₁, r₁, hS₁⟩ := cond_run (iIn := iIn) (iOut := iOut) hG' hS (c.eval σ)
        (fun x y hx hy => hev x y hx hy) v
      rw [hc, ite_eq_left rfl] at r₁
      obtain ⟨v₂, S₂, r₂, hS₂⟩ := ih₁ (a + 1) a hP₁ (by omega) (by omega) S₁ B hS₁ v₁
      obtain ⟨v₃, S₃, r₃, hS₃⟩ := ih₂ a e hP' (by simp only [size]; omega) he S₂ (B + t₁) hS₂ v₂
      refine ⟨v₃, S₃, ((r₁.trans r₂).trans r₃).mono ?_, hS₃.mono (by omega)⟩
      have h1 := cost_seq t₁ t₂ B
      have h2 := cost_cond (t₁ + t₂) B
      omega

end Cslib.Complexity.BinReg.Compile
