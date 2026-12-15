/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECProgram.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Set

/-!
# Clearing memory

Executions of `clear base len`, which sets the words `base + s`, `s < len`, to `0`.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program

open Cslib.Computability.Machines.MECWordRAM Cslib.Computability.Machines.MECWordRAM.Structured

variable (W : ℕ) (rd : InputField → ℕ → ℕ → ℕ)

def clearBody (base : ℕ) : Stmt :=
  seqs [addR 30 base 16, .store 30 0, addR 16 16 1, subR 17 17 1]

theorem clear_eq (base len : ℕ) :
    clear base len = .seq (seqs [.lit 16 0, movR 17 len]) (.loop 17 (clearBody base)) := rfl

theorem exec_clear (base len : ℕ) (hb : base ∉ [16, 17, 30]) (hl : len ∉ [16, 17, 30])
    (hb0 : base ≠ 0) (s : State) (X L : ℕ) (h0 : s.regs 0 = 0) (h1 : s.regs 1 = 1)
    (hX : s.regs base = X) (hL : s.regs len = L) (hW : X + L + 1 < W) :
    ∃ s' k, Exec W rd (clear base len) s s' k ∧ k ≤ 6 * L + 3 ∧
      (∀ a, s'.mem a = if X ≤ a ∧ a < X + L then 0 else s.mem a) ∧ Frame s s' [16, 17, 30] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb hl
  have hinit := exec_eval W rd (seqs [.lit 16 0, movR 17 len])
    (loopFree_seqs _ (by simp [Stmt.LoopFree])) s
  set s₁ := (seqs [.lit 16 0, movR 17 len]).eval W rd s with hs₁
  have hk₁ : (seqs [.lit 16 0, movR 17 len]).steps W rd s = 2 := by simp [seqs, Stmt.steps]
  have hreg : ∀ r, s₁.regs r = if r = 17 then L else if r = 16 then 0 else s.regs r := by
    intro r
    simp only [hs₁, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h0, Nat.zero_mod,
      Nat.add_zero, ite_eq_right hl.1, ite_eq_right hl.2.1]
    split_ifs <;> simp_all [Nat.mod_eq_of_lt (show L < W by omega)]
  have hm₁ : s₁.mem = s.mem := by simp [hs₁, seqs, Stmt.eval]
  obtain ⟨s₂, k₂, hloop, hk₂, hI⟩ := exec_loop_count W rd (c := 17) (b := clearBody base)
    (fun j st => st.regs 16 = j ∧
      (∀ a, st.mem a = if X ≤ a ∧ a < X + j then 0 else s.mem a) ∧ Frame s st [16, 17, 30]) L 4
    (fun j hj st ⟨h16, hm, hf⟩ hc => by
      have st0 : st.regs 0 = 0 := by rw [hf 0 (by decide), h0]
      have st1 : st.regs 1 = 1 := by rw [hf 1 (by decide), h1]
      have stb : st.regs base = X := by
        rw [hf base (by simp [hb.1, hb.2.1, hb.2.2]), hX]
      have ma : (X + j) % W = X + j := Nat.mod_eq_of_lt (by omega)
      have m16 : (j + 1) % W = j + 1 := Nat.mod_eq_of_lt (by omega)
      have m17 : (L - j - 1) % W = L - (j + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      refine ⟨(clearBody base).eval W rd st, (clearBody base).steps W rd st,
        exec_eval W rd _ (loopFree_seqs _ (by simp [Stmt.LoopFree])) st,
        by simp [clearBody, seqs, Stmt.steps], ⟨?_, ?_, ?_⟩, ?_⟩
      · simp [clearBody, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h16, st1, m16]
      · intro a
        simp only [clearBody, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, stb, h16, st0,
          ma, Nat.zero_mod, ite_true]
        rw [hm a]
        by_cases ha : a = X + j
        · simp [ha]
        · simp only [ha, ite_false]
          by_cases h' : X ≤ a ∧ a < X + j
          · rw [ite_eq_left h', ite_eq_left ⟨h'.1, by omega⟩]
          · rw [ite_eq_right h', ite_eq_right (by omega)]
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [← hf r (by simp [hr])]
        simp [clearBody, seqs, Stmt.eval, writeWord_apply, hr]
      · simp [clearBody, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, hc, st1, m17])
    (s := s₁) ⟨by rw [hreg]; simp, fun a => by rw [hm₁]; simp,
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [hreg]
        simp [hr]⟩
    (by rw [hreg]; simp)
  obtain ⟨-, hm₂, hf₂⟩ := hI
  exact ⟨s₂, 2 + k₂, Exec.seq (hk₁ ▸ hinit) hloop, by omega, hm₂, hf₂⟩

end Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program
