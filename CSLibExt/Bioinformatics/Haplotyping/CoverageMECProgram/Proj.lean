/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECProgram.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Set

/-!
# Projection and restriction loops

Executions of `proj`, which adds the slot-map words of the selected slots, and `restr`, which
adds the powers of two of the selected shared slots.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program

open Cslib.Computability.Machines.MECWordRAM Cslib.Computability.Machines.MECWordRAM.Structured

variable (W : ℕ) (rd : InputField → ℕ → ℕ → ℕ)

-- The partial sum of `f s` over the slots `s < j` selected by `P`.
def selSum (f : ℕ → ℕ) (P j : ℕ) : ℕ :=
  ∑ s ∈ Finset.range j, if P.testBit s = true then f s else 0

theorem selSum_succ (f : ℕ → ℕ) (P j : ℕ) :
    selSum f P (j + 1) = selSum f P j + if P.testBit j = true then f j else 0 := by
  simp [selSum, Finset.sum_range_succ]

theorem selSum_le (f : ℕ → ℕ) (P : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    selSum f P j ≤ ∑ s ∈ Finset.range k, f s := by
  calc selSum f P j ≤ ∑ s ∈ Finset.range j, f s :=
        Finset.sum_le_sum fun s _ => by split_ifs <;> simp
    _ ≤ ∑ s ∈ Finset.range k, f s :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hjk)

def projRegs : List ℕ := [16, 17, 18, 19, 27, 28, 30]

theorem projBody_spec (st : State) (P d j MAPB : ℕ) (f : ℕ → ℕ) (hj : j < d)
    (h0 : st.regs 0 = 0) (h1 : st.regs 1 = 1) (h2 : st.regs 2 = 2) (h39 : st.regs 39 = MAPB)
    (h16 : st.regs 16 = j) (h17 : st.regs 17 = d - j) (h18 : st.regs 18 = P / 2 ^ j)
    (h27 : st.regs 27 = selSum f P j) (hf : st.mem (MAPB + j) = f j)
    (hsum : ∑ s ∈ Finset.range d, f s < W) (hdW : d + MAPB + 2 < W) (hPW : P < W) :
    (projBody.eval W rd st).mem = st.mem ∧ (projBody.eval W rd st).regs 16 = j + 1 ∧
      (projBody.eval W rd st).regs 17 = d - (j + 1) ∧
      (projBody.eval W rd st).regs 18 = P / 2 ^ (j + 1) ∧
      (projBody.eval W rd st).regs 27 = selSum f P (j + 1) ∧
      Frame st (projBody.eval W rd st) projRegs ∧ projBody.steps W rd st ≤ 9 := by
  have hs1 := selSum_le f P (Nat.le_succ_of_le hj.le)
  have hs2 : selSum f P (j + 1) ≤ ∑ s ∈ Finset.range d, f s := selSum_le f P (by omega)
  have hfj : f j ≤ ∑ s ∈ Finset.range d, f s :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
  have hdiv : P / 2 ^ j / 2 = P / 2 ^ (j + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
  have hdivlt : P / 2 ^ (j + 1) < W := lt_of_le_of_lt (Nat.div_le_self _ _) hPW
  have m16 : (j + 1) % W = j + 1 := Nat.mod_eq_of_lt (by omega)
  have m17 : (d - j - 1) % W = d - (j + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have m18 : P / 2 ^ j / 2 % W = P / 2 ^ (j + 1) := by rw [hdiv, Nat.mod_eq_of_lt hdivlt]
  have ma : (MAPB + j) % W = MAPB + j := Nat.mod_eq_of_lt (by omega)
  have mf : f j % W = f j := Nat.mod_eq_of_lt (by omega)
  rw [selSum_succ]
  rcases Nat.mod_two_eq_zero_or_one (P / 2 ^ j) with hb | hb
  · have htb : P.testBit j = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hb]
      rfl
    have m19 : P / 2 ^ j % 2 % W = 0 := by rw [hb, Nat.zero_mod]
    simp only [projBody, seqs, Stmt.eval, Stmt.steps, writeWord_apply, Arithmetic.eval, h0, h1,
      h2, h16, h17, h18, h27, h39, hb, htb, m16, m17, m18, m19]
    refine ⟨rfl, by simp, by simp, by simp, by simp, ?_, by simp⟩
    intro r hr
    simp only [projRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [hr]
  · have htb : P.testBit j = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hb]
      rfl
    have m19 : P / 2 ^ j % 2 % W = 1 := by rw [hb, Nat.mod_eq_of_lt (by omega)]
    have mq : (selSum f P j + f j) % W = selSum f P j + f j := Nat.mod_eq_of_lt (by
      rw [selSum_succ, ite_eq_left htb] at hs2
      omega)
    simp only [projBody, seqs, Stmt.eval, Stmt.steps, writeWord_apply, Arithmetic.eval, h0, h1,
      h2, h16, h17, h18, h27, h39, hb, htb, m16, m17, m18, m19]
    refine ⟨rfl, by simp, by simp, by simp, ?_, ?_, by simp⟩
    · simp [ma, hf, mf, mq]
    · intro r hr
      simp only [projRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [hr]

theorem exec_proj (s : State) (P d MAPB : ℕ) (f : ℕ → ℕ) (h0 : s.regs 0 = 0)
    (h1 : s.regs 1 = 1) (h2 : s.regs 2 = 2) (h11 : s.regs 11 = d) (h14 : s.regs 14 = P)
    (h39 : s.regs 39 = MAPB) (hf : ∀ j < d, s.mem (MAPB + j) = f j)
    (hsum : ∑ s ∈ Finset.range d, f s < W) (hdW : d + MAPB + 2 < W) (hPW : P < W) :
    ∃ s' k, Exec W rd proj s s' k ∧ k ≤ 11 * d + 5 ∧ s'.mem = s.mem ∧
      s'.regs 27 = selSum f P d ∧ Frame s s' projRegs := by
  have hinit := exec_eval W rd (seqs [movR 18 14, .lit 27 0, .lit 16 0, movR 17 11])
    (loopFree_seqs _ (by simp [Stmt.LoopFree])) s
  set s₁ := (seqs [movR 18 14, .lit 27 0, .lit 16 0, movR 17 11]).eval W rd s with hs₁
  have hk₁ : (seqs [movR 18 14, .lit 27 0, .lit 16 0, movR 17 11]).steps W rd s = 4 := by
    simp [seqs, Stmt.steps]
  have hreg : ∀ r, s₁.regs r = if r = 17 then d else if r = 16 then 0 else if r = 27 then 0
      else if r = 18 then P else s.regs r := by
    intro r
    simp only [hs₁, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h0, h11, h14,
      Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt hPW, Nat.mod_eq_of_lt (show d < W by omega)]
    split_ifs <;> simp_all
  have hm₁ : s₁.mem = s.mem := by simp [hs₁, seqs, Stmt.eval]
  obtain ⟨s₂, k₂, hl, hk₂, hI⟩ := exec_loop_count W rd (c := 17) (b := projBody)
    (fun j st => st.mem = s.mem ∧ st.regs 16 = j ∧ st.regs 18 = P / 2 ^ j ∧
      st.regs 27 = selSum f P j ∧ Frame s st projRegs) d 9
    (fun j hj st ⟨hm, h16, h18, h27, hfr⟩ hc => by
      have hst : ∀ r, r ∉ projRegs → st.regs r = s.regs r := hfr
      obtain ⟨m', r16, r17, r18, r27, hf', hsteps⟩ :=
        projBody_spec W rd st P d j MAPB f hj
          (by rw [hst 0 (by decide), h0]) (by rw [hst 1 (by decide), h1])
          (by rw [hst 2 (by decide), h2]) (by rw [hst 39 (by decide), h39]) h16 hc h18 h27
          (by rw [hm]; exact hf j hj) hsum hdW hPW
      exact ⟨_, _, exec_eval W rd projBody (loopFree_seqs _ (by simp [Stmt.LoopFree])) st,
        hsteps, ⟨m'.trans hm, r16, r18, r27, hfr.trans hf'⟩, r17⟩)
    (s := s₁) ⟨hm₁, by rw [hreg]; simp, by rw [hreg]; simp, by rw [hreg]; simp [selSum],
      fun r hr => by
        simp only [projRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [hreg]
        simp [hr]⟩
    (by rw [hreg]; simp)
  obtain ⟨hm₂, -, -, r27, hf₂⟩ := hI
  exact ⟨s₂, 4 + k₂, Exec.seq (hk₁ ▸ hinit) hl, by omega, hm₂, r27, hf₂⟩

/-! ### Restriction -/

-- The partial sum of `2 ^ s` over the slots `s < j` selected by `P` with `g s = 1`.
def selPow (g : ℕ → ℕ) (P j : ℕ) : ℕ :=
  ∑ s ∈ Finset.range j, if P.testBit s = true ∧ g s = 1 then 2 ^ s else 0

theorem selPow_succ (g : ℕ → ℕ) (P j : ℕ) :
    selPow g P (j + 1) = selPow g P j + if P.testBit j = true ∧ g j = 1 then 2 ^ j else 0 := by
  simp [selPow, Finset.sum_range_succ]

theorem selPow_lt (g : ℕ → ℕ) (P j : ℕ) : selPow g P j < 2 ^ j := by
  calc selPow g P j ≤ ∑ s ∈ Finset.range j, 2 ^ s :=
        Finset.sum_le_sum fun s _ => by split_ifs <;> simp
    _ < 2 ^ j := Nat.geomSum_lt le_rfl fun i hi => Finset.mem_range.mp hi

def restrRegs : List ℕ := [16, 17, 18, 19, 25, 27, 30, 36, 56]

theorem restrBody_spec (st : State) (P d j SHB : ℕ) (g : ℕ → ℕ) (hj : j < d)
    (h0 : st.regs 0 = 0) (h1 : st.regs 1 = 1) (h2 : st.regs 2 = 2) (h40 : st.regs 40 = SHB)
    (h16 : st.regs 16 = j) (h17 : st.regs 17 = d - j) (h18 : st.regs 18 = P / 2 ^ j)
    (h27 : st.regs 27 = selPow g P j) (h36 : st.regs 36 = 2 ^ j)
    (hg : st.mem (SHB + j) = g j) (hg1 : g j ≤ 1)
    (hdW : 2 ^ d + d + SHB + 2 < W) (hPW : P < W) :
    (restrBody.eval W rd st).mem = st.mem ∧ (restrBody.eval W rd st).regs 16 = j + 1 ∧
      (restrBody.eval W rd st).regs 17 = d - (j + 1) ∧
      (restrBody.eval W rd st).regs 18 = P / 2 ^ (j + 1) ∧
      (restrBody.eval W rd st).regs 27 = selPow g P (j + 1) ∧
      (restrBody.eval W rd st).regs 36 = 2 ^ (j + 1) ∧
      Frame st (restrBody.eval W rd st) restrRegs ∧ restrBody.steps W rd st ≤ 10 := by
  have hpj : 2 ^ (j + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsp := selPow_lt g P (j + 1)
  have hdiv : P / 2 ^ j / 2 = P / 2 ^ (j + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
  have hdivlt : P / 2 ^ (j + 1) < W := lt_of_le_of_lt (Nat.div_le_self _ _) hPW
  have m16 : (j + 1) % W = j + 1 := Nat.mod_eq_of_lt (by omega)
  have m17 : (d - j - 1) % W = d - (j + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have m18 : P / 2 ^ j / 2 % W = P / 2 ^ (j + 1) := by rw [hdiv, Nat.mod_eq_of_lt hdivlt]
  have ma : (SHB + j) % W = SHB + j := Nat.mod_eq_of_lt (by omega)
  have m36 : 2 ^ j * 2 % W = 2 ^ (j + 1) := by rw [← pow_succ, Nat.mod_eq_of_lt (by omega)]
  rw [selPow_succ]
  rcases Nat.mod_two_eq_zero_or_one (P / 2 ^ j) with hb | hb <;>
  · have htb : P.testBit j = decide (P / 2 ^ j % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    interval_cases hgv : g j <;>
    · rw [hb] at htb
      simp only [restrBody, seqs, Stmt.eval, Stmt.steps, writeWord_apply, Arithmetic.eval, h0,
        h1, h2, h16, h17, h18, h27, h36, h40, hb, ma, hg, hgv, m16, m17, m18, m36]
      refine ⟨rfl, by simp, by simp, by simp, ?_, by simp, ?_, by simp⟩
      · simp [htb] <;> omega
      · intro r hr
        simp only [restrRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [hr]

theorem exec_restr (s : State) (P d SHB : ℕ) (g : ℕ → ℕ) (h0 : s.regs 0 = 0)
    (h1 : s.regs 1 = 1) (h2 : s.regs 2 = 2) (h10 : s.regs 10 = d) (h14 : s.regs 14 = P)
    (h40 : s.regs 40 = SHB) (hg : ∀ j < d, s.mem (SHB + j) = g j) (hg1 : ∀ j, g j ≤ 1)
    (hdW : 2 ^ d + d + SHB + 2 < W) (hPW : P < W) :
    ∃ s' k, Exec W rd restr s s' k ∧ k ≤ 12 * d + 6 ∧ s'.mem = s.mem ∧
      s'.regs 27 = selPow g P d ∧ Frame s s' restrRegs := by
  have hinit := exec_eval W rd (seqs [movR 18 14, .lit 27 0, .lit 16 0, .lit 36 1, movR 17 10])
    (loopFree_seqs _ (by simp [Stmt.LoopFree])) s
  set s₁ := (seqs [movR 18 14, .lit 27 0, .lit 16 0, .lit 36 1, movR 17 10]).eval W rd s
    with hs₁
  have hk₁ : (seqs [movR 18 14, .lit 27 0, .lit 16 0, .lit 36 1, movR 17 10]).steps W rd s = 5 :=
    by simp [seqs, Stmt.steps]
  have hd2 : d < 2 ^ d := Nat.lt_two_pow_self
  have hreg : ∀ r, s₁.regs r = if r = 17 then d else if r = 36 then 1 else if r = 16 then 0
      else if r = 27 then 0 else if r = 18 then P else s.regs r := by
    intro r
    simp only [hs₁, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h0, h10, h14,
      Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt hPW, Nat.mod_eq_of_lt (show d < W by omega),
      Nat.mod_eq_of_lt (show 1 < W by omega)]
    split_ifs <;> simp_all
  have hm₁ : s₁.mem = s.mem := by simp [hs₁, seqs, Stmt.eval]
  obtain ⟨s₂, k₂, hl, hk₂, hI⟩ := exec_loop_count W rd (c := 17) (b := restrBody)
    (fun j st => st.mem = s.mem ∧ st.regs 16 = j ∧ st.regs 18 = P / 2 ^ j ∧
      st.regs 27 = selPow g P j ∧ st.regs 36 = 2 ^ j ∧ Frame s st restrRegs) d 10
    (fun j hj st ⟨hm, h16, h18, h27, h36, hfr⟩ hc => by
      have hst : ∀ r, r ∉ restrRegs → st.regs r = s.regs r := hfr
      obtain ⟨m', r16, r17, r18, r27, r36, hf', hsteps⟩ :=
        restrBody_spec W rd st P d j SHB g hj
          (by rw [hst 0 (by decide), h0]) (by rw [hst 1 (by decide), h1])
          (by rw [hst 2 (by decide), h2]) (by rw [hst 40 (by decide), h40]) h16 hc h18 h27 h36
          (by rw [hm]; exact hg j hj) (hg1 j) hdW hPW
      exact ⟨_, _, exec_eval W rd restrBody (loopFree_seqs _ (by simp [Stmt.LoopFree])) st,
        hsteps, ⟨m'.trans hm, r16, r18, r27, r36, hfr.trans hf'⟩, r17⟩)
    (s := s₁) ⟨hm₁, by rw [hreg]; simp, by rw [hreg]; simp, by rw [hreg]; simp [selPow],
      by rw [hreg]; simp,
      fun r hr => by
        simp only [restrRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [hreg]
        simp [hr]⟩
    (by rw [hreg]; simp)
  obtain ⟨hm₂, -, -, r27, -, hf₂⟩ := hI
  exact ⟨s₂, 5 + k₂, Exec.seq (hk₁ ▸ hinit) hl, by omega, hm₂, r27, hf₂⟩

end Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program
