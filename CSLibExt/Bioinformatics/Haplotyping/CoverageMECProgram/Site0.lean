/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECProgram.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Set

/-!
# Site zero

Executions of `site0`: word `B + P` becomes the column cost of every mask `P < 2 ^ d₀` of site
`0`.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program

open Cslib.Computability.Machines.MECWordRAM Cslib.Computability.Machines.MECWordRAM.Structured

variable (W : ℕ) (rd : InputField → ℕ → ℕ → ℕ)

def site0Regs : List ℕ := colCostRegs ++ [8, 10, 12, 14, 15, 30, 59]

theorem exec_site0 (s : State) (B d : ℕ) (hd : rd .depth 0 0 = d)
    (h0 : s.regs 0 = 0) (h1 : s.regs 1 = 1) (h2 : s.regs 2 = 2) (h7 : s.regs 7 = B)
    (ha : ∀ k, rd .allele 0 k ≤ 2) (hW : B + 2 ^ d + 4 * d + 4 < W) :
    ∃ s' k, Exec W rd site0 s s' k ∧ k ≤ 2 ^ d * (15 * d + 23) + 4 * d + 9 ∧
      (∀ a, s'.mem a = if B ≤ a ∧ a < B + 2 ^ d then cc rd 0 (a - B) d else s.mem a) ∧
      s'.regs 8 = 0 ∧ Frame s s' site0Regs := by
  have hd2 : d < 2 ^ d := Nat.lt_two_pow_self
  have hinit := exec_eval W rd (seqs [.lit 8 0, .input 10 .depth 0 0])
    (loopFree_seqs _ (by simp [Stmt.LoopFree])) s
  set s₁ := (seqs [.lit 8 0, .input 10 .depth 0 0]).eval W rd s with hs₁
  have hk₁ : (seqs [.lit 8 0, .input 10 .depth 0 0]).steps W rd s = 2 := by
    simp [seqs, Stmt.steps]
  have hreg₁ : ∀ r, s₁.regs r = if r = 10 then d else if r = 8 then 0 else s.regs r := by
    intro r
    simp only [hs₁, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h0, hd, Nat.zero_mod,
      Nat.mod_eq_of_lt (show d < W by omega)]
    split_ifs <;> simp_all
  have hm₁ : s₁.mem = s.mem := by simp [hs₁, seqs, Stmt.eval]
  obtain ⟨s₂, k₂, hp2, hk₂, hm₂, h12, hf₂⟩ := exec_pow2 W rd 12 10 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s₁ (by rw [hreg₁]; simp [h0])
    (by rw [hreg₁]; simp [h1]) (by rw [hreg₁]; simp [h2]) (by rw [hreg₁]; simp; omega)
  have e₂ : ∀ r, r ∉ [12, 59] → s₂.regs r = s₁.regs r := hf₂
  rw [hreg₁] at h12
  simp only [ite_true] at h12
  have hinit₃ := exec_eval W rd (seqs [.lit 14 0, movR 15 12])
    (loopFree_seqs _ (by simp [Stmt.LoopFree])) s₂
  set s₃ := (seqs [.lit 14 0, movR 15 12]).eval W rd s₂ with hs₃
  have hk₃ : (seqs [.lit 14 0, movR 15 12]).steps W rd s₂ = 2 := by simp [seqs, Stmt.steps]
  have s2_0 : s₂.regs 0 = 0 := by rw [e₂ 0 (by decide), hreg₁]; simp [h0]
  have hreg₃ : ∀ r, s₃.regs r = if r = 15 then 2 ^ d else if r = 14 then 0 else s₂.regs r := by
    intro r
    simp only [hs₃, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, s2_0, h12, Nat.zero_mod,
      Nat.add_zero, Nat.mod_eq_of_lt (show 2 ^ d < W by omega)]
    split_ifs <;> simp_all
  have hm₃ : s₃.mem = s.mem := by simp [hs₃, seqs, Stmt.eval, hm₂, hm₁]
  -- the registers that stay fixed through the loop
  have g3 : ∀ r, r ∉ [8, 10, 12, 14, 15, 59] → s₃.regs r = s.regs r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hreg₃, ite_eq_right hr.2.2.2.2.1, ite_eq_right hr.2.2.2.1, e₂ r (by simp [hr]), hreg₁,
      ite_eq_right hr.2.1, ite_eq_right hr.1]
  obtain ⟨s₄, k₄, hl, hk₄, hI⟩ := exec_loop_count W rd (c := 15) (b := .seq colCost site0Tail)
    (fun k st => st.regs 14 = k ∧
      (∀ a, st.mem a = if B ≤ a ∧ a < B + k then cc rd 0 (a - B) d else s.mem a) ∧
      st.regs 8 = 0 ∧ st.regs 10 = d ∧ Frame s₃ st (colCostRegs ++ [14, 15, 30]))
    (2 ^ d) (15 * d + 21)
    (fun k hk st ⟨h14, hmk, h8, h10, hfr⟩ hc => by
      have hst : ∀ r, r ∉ colCostRegs ++ [14, 15, 30] → st.regs r = s₃.regs r := hfr
      have gst : ∀ r, r ∉ colCostRegs ++ [14, 15, 30] → r ∉ [8, 10, 12, 14, 15, 59] →
          st.regs r = s.regs r := fun r h h' => (hst r h).trans (g3 r h')
      obtain ⟨sa, ka, hca, hka, hma, r26, hfa⟩ := exec_colCost W rd st 0 d k
        (by rw [gst 0 (by decide) (by decide), h0]) (by rw [gst 1 (by decide) (by decide), h1])
        (by rw [gst 2 (by decide) (by decide), h2]) h8 h10 h14 ha (by omega) (by omega)
      have ea : ∀ r, r ∉ colCostRegs → sa.regs r = st.regs r := hfa
      have hcc : cc rd 0 k d < W := by have := cc_le rd 0 k d; omega
      set sb := site0Tail.eval W rd sa with hsb
      refine ⟨sb, ka + 4, Exec.seq hca ((show site0Tail.steps W rd sa = 4 by
          simp [site0Tail, seqs, Stmt.steps]) ▸ exec_eval W rd site0Tail
            (loopFree_seqs _ (by simp [Stmt.LoopFree])) sa), by omega, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [hsb, site0Tail, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval,
          ea 14 (by decide), h14, ea 1 (by decide), gst 1 (by decide) (by decide), h1,
          Nat.mod_eq_of_lt (show k + 1 < W by omega)]
      · intro a
        simp only [hsb, site0Tail, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval,
          ea 7 (by decide), gst 7 (by decide) (by decide), h7, ea 14 (by decide), h14, r26,
          Nat.mod_eq_of_lt (show B + k < W by omega), Nat.mod_eq_of_lt hcc, hma, hmk]
        simp only [show (30 : ℕ) ≠ 14 by decide, show (30 : ℕ) ≠ 15 by decide, ite_false, ite_true]
        by_cases ha' : a = B + k
        · subst ha'
          rw [ite_eq_left rfl, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
        · rw [ite_eq_right ha']
          by_cases hb : B ≤ a ∧ a < B + k
          · rw [ite_eq_left hb, ite_eq_left ⟨hb.1, by omega⟩]
          · rw [ite_eq_right hb, ite_eq_right (by omega)]
      · simp [hsb, site0Tail, seqs, Stmt.eval, writeWord_apply, ea 8 (by decide), h8]
      · simp [hsb, site0Tail, seqs, Stmt.eval, writeWord_apply, ea 10 (by decide), h10]
      · intro r hr
        have hr' : r ∉ [14, 15, 30] := fun h => hr (by simp [h])
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
        simp only [hsb, site0Tail, seqs, Stmt.eval, writeWord_apply, ite_eq_right hr'.1,
          ite_eq_right hr'.2.1, ite_eq_right hr'.2.2]
        rw [ea r (fun h => hr (by simp [h])), hst r hr]
      · simp only [hsb, site0Tail, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval,
          ea 15 (by decide), hc, ea 1 (by decide), gst 1 (by decide) (by decide), h1]
        simp only [show (15 : ℕ) ≠ 14 by decide, ite_false, ite_true]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega)
    (s := s₃) ⟨by rw [hreg₃]; simp, fun a => by rw [hm₃]; split_ifs <;> first | rfl | omega,
      by rw [hreg₃]; simp [e₂ 8 (by decide), hreg₁],
      by rw [hreg₃]; simp [e₂ 10 (by decide), hreg₁], Frame.refl _ _⟩
    (by rw [hreg₃]; simp)
  obtain ⟨-, hm₄, h8₄, -, hf₄⟩ := hI
  refine ⟨s₄, 2 + (k₂ + (2 + k₄)), Exec.seq (hk₁ ▸ hinit) (Exec.seq hp2 (Exec.seq
    (hk₃ ▸ hinit₃) hl)), ?_, hm₄, h8₄, ?_⟩
  · have : 2 ^ d * (15 * d + 21 + 2) = 2 ^ d * (15 * d + 23) := by ring
    rw [hreg₁] at hk₂
    simp only [ite_true] at hk₂
    omega
  · intro r hr
    have h1' : r ∉ colCostRegs ++ [14, 15, 30] := fun h => hr (by
      simp only [site0Regs, List.mem_append] at h ⊢; simp at h; tauto)
    have h2' : r ∉ [8, 10, 12, 14, 15, 59] := fun h => hr (by
      simp only [site0Regs, List.mem_append]; simp at h; simp; omega)
    rw [hf₄ r h1', g3 r h2']

end Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program
