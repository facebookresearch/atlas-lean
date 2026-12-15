/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECProgram.Proj
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# Extending the cost table by one site

Executions of `extend`: for every mask `P < 2 ^ d` of site `I`, with key `q = selPow g P d`
computed by `restr`, word `B + IT + P` becomes the column cost of `P` plus one less than the
marginal word `MEB + q`, and word `BACKB + IT + P` becomes the argument word `ARGB + q`.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program

open Cslib.Computability.Machines.MECWordRAM Cslib.Computability.Machines.MECWordRAM.Structured

variable (W : ℕ) (rd : InputField → ℕ → ℕ → ℕ)

-- The memory of `extend` after the masks `< k`.
def extMem (mem0 : ℕ → ℕ) (i d B IT BACKB MEB ARGB : ℕ) (g : ℕ → ℕ) (k a : ℕ) : ℕ :=
  if B + IT ≤ a ∧ a < B + IT + k then
    cc rd i (a - (B + IT)) d + (mem0 (MEB + selPow g (a - (B + IT)) d) - 1)
  else if BACKB + IT ≤ a ∧ a < BACKB + IT + k then
    mem0 (ARGB + selPow g (a - (BACKB + IT)) d)
  else mem0 a

def extRegs : List ℕ := restrRegs ++ colCostRegs ++ [14, 15, 28, 30, 47, 48]

theorem exec_extend (s : State) (mem0 : ℕ → ℕ) (i d pw B IT BACKB MEB ARGB SHB : ℕ)
    (g : ℕ → ℕ) (hpw : pw = 2 ^ d) (hm : s.mem = mem0)
    (hlay1 : B + pw ≤ BACKB) (hlay2 : BACKB + IT + pw ≤ MEB) (hlay3 : MEB ≤ ARGB)
    (hlay4 : ARGB ≤ SHB)
    (hg : ∀ t < d, mem0 (SHB + t) = g t) (hg1 : ∀ t, g t ≤ 1)
    (h0 : s.regs 0 = 0) (h1 : s.regs 1 = 1) (h2 : s.regs 2 = 2) (h7 : s.regs 7 = B)
    (h8 : s.regs 8 = i) (h10 : s.regs 10 = d) (h12 : s.regs 12 = pw) (h37 : s.regs 37 = MEB)
    (h38 : s.regs 38 = ARGB) (h40 : s.regs 40 = SHB) (h41 : s.regs 41 = BACKB)
    (h45 : s.regs 45 = IT) (ha : ∀ k, rd .allele i k ≤ 2)
    (hME : ∀ P < pw, mem0 (MEB + selPow g P d) < W)
    (hARG : ∀ P < pw, mem0 (ARGB + selPow g P d) < W)
    (hval : ∀ P < pw, cc rd i P d + (mem0 (MEB + selPow g P d) - 1) < W)
    (hW : SHB + pw + d + BACKB + IT + 4 * d + 4 < W) :
    ∃ s' k, Exec W rd extend s s' k ∧ k ≤ pw * (27 * d + 42) + 3 ∧
      s'.mem = extMem rd mem0 i d B IT BACKB MEB ARGB g pw ∧ Frame s s' extRegs := by
  have hd2 : d < 2 ^ d := Nat.lt_two_pow_self
  have hsel : ∀ P, selPow g P d < pw := fun P => hpw ▸ selPow_lt g P d
  -- reading the tables below the written rows
  have hhigh : ∀ k a, MEB ≤ a → extMem rd mem0 i d B IT BACKB MEB ARGB g k a = mem0 a := by
    intro k a ha'
    unfold extMem
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hinit := exec_eval W rd (seqs [.lit 14 0, movR 15 12])
    (loopFree_seqs _ (by simp [Stmt.LoopFree])) s
  set s₁ := (seqs [.lit 14 0, movR 15 12]).eval W rd s with hs₁
  have hk₁ : (seqs [.lit 14 0, movR 15 12]).steps W rd s = 2 := by simp [seqs, Stmt.steps]
  have hreg : ∀ r, s₁.regs r = if r = 15 then pw else if r = 14 then 0 else s.regs r := by
    intro r
    simp only [hs₁, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h0, h12, Nat.zero_mod,
      Nat.add_zero, Nat.mod_eq_of_lt (show pw < W by omega)]
    split_ifs <;> simp_all
  have hm₁ : s₁.mem = s.mem := by simp [hs₁, seqs, Stmt.eval]
  have hext0 : extMem rd mem0 i d B IT BACKB MEB ARGB g 0 = mem0 := by
    funext a
    unfold extMem
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨s₂, k₂, hl, hk₂, hI⟩ := exec_loop_count W rd (c := 15)
    (b := .seq restr (.seq extMid (.seq colCost extTail)))
    (fun k st => st.regs 14 = k ∧ st.mem = extMem rd mem0 i d B IT BACKB MEB ARGB g k ∧
      Frame s st extRegs) pw (27 * d + 40)
    (fun k hk st ⟨h14, hmk, hfr⟩ hc => by
      have hst : ∀ r, r ∉ extRegs → st.regs r = s.regs r := hfr
      -- the key
      obtain ⟨sa, ka, hra, hka, hma, r27, hfa⟩ := exec_restr W rd st k d SHB g
        (by rw [hst 0 (by decide), h0]) (by rw [hst 1 (by decide), h1])
        (by rw [hst 2 (by decide), h2]) (by rw [hst 10 (by decide), h10]) h14
        (by rw [hst 40 (by decide), h40])
        (fun t ht => by rw [hmk, hhigh k _ (by omega), hg t ht]) hg1 (by omega) (by omega)
      have ea : ∀ r, r ∉ restrRegs → sa.regs r = st.regs r := hfa
      have ga : ∀ r, r ∉ extRegs → sa.regs r = s.regs r := fun r hr =>
        (ea r (fun h => hr (by simp [extRegs, h]))).trans (hst r hr)
      set q := selPow g k d with hq
      have hqpw : q < pw := hsel k
      -- the marginal entry
      have hmeq : sa.mem (MEB + q) = mem0 (MEB + q) := by rw [hma, hmk, hhigh k _ (by omega)]
      have hargq : sa.mem (ARGB + q) = mem0 (ARGB + q) := by
        rw [hma, hmk, hhigh k _ (by omega)]
      have hMEq := hME k hk
      have hARGq := hARG k hk
      set sb := extMid.eval W rd sa with hsb
      have r47 : sb.regs 47 = mem0 (MEB + q) - 1 := by
        simp only [hsb, extMid, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval]
        simp only [show (47 : ℕ) ≠ 48 by decide, show (47 : ℕ) ≠ 30 by decide, ite_false,
          ite_true, ga 37 (by decide), h37, ga 1 (by decide), h1, r27,
          Nat.mod_eq_of_lt (show MEB + q < W by omega), hmeq, Nat.mod_eq_of_lt hMEq]
        rw [Nat.mod_eq_of_lt (by omega)]
      have r48 : sb.regs 48 = mem0 (ARGB + q) := by
        simp only [hsb, extMid, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, ite_true,
          ga 38 (by decide), h38, r27, Nat.mod_eq_of_lt (show ARGB + q < W by omega), hargq,
          Nat.mod_eq_of_lt hARGq]
        simp
      have eb : ∀ r, r ∉ [30, 47, 48] → sb.regs r = sa.regs r := by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [hsb, extMid, seqs, Stmt.eval, writeWord_apply, hr]
      have hmb : sb.mem = sa.mem := by simp [hsb, extMid, seqs, Stmt.eval]
      have gb : ∀ r, r ∉ extRegs → sb.regs r = s.regs r := fun r hr =>
        (eb r (fun h => hr (by simp [extRegs] at h ⊢; omega))).trans (ga r hr)
      -- the column cost
      obtain ⟨sc, kc, hcc, hkc, hmc, r26, hfc⟩ := exec_colCost W rd sb i d k
        (by rw [gb 0 (by decide), h0]) (by rw [gb 1 (by decide), h1])
        (by rw [gb 2 (by decide), h2]) (by rw [gb 8 (by decide), h8])
        (by rw [gb 10 (by decide), h10])
        (by rw [eb 14 (by decide), ea 14 (by decide), h14]) ha (by omega) (by omega)
      have ec : ∀ r, r ∉ colCostRegs → sc.regs r = sb.regs r := hfc
      have c47 : sc.regs 47 = mem0 (MEB + q) - 1 := by rw [ec 47 (by decide), r47]
      have c48 : sc.regs 48 = mem0 (ARGB + q) := by rw [ec 48 (by decide), r48]
      have c14 : sc.regs 14 = k := by
        rw [ec 14 (by decide), eb 14 (by decide), ea 14 (by decide), h14]
      have c15 : sc.regs 15 = pw - k := by
        rw [ec 15 (by decide), eb 15 (by decide), ea 15 (by decide), hc]
      have gc : ∀ r, r ∉ extRegs → sc.regs r = s.regs r := fun r hr =>
        (ec r (fun h => hr (by simp [extRegs, h]))).trans (gb r hr)
      have hval' := hval k hk
      set sd := extTail.eval W rd sc with hsd
      have hsteps : extTail.steps W rd sc = 9 := by simp [extTail, seqs, Stmt.steps]
      refine ⟨sd, ka + (5 + (kc + 9)),
        Exec.seq hra (Exec.seq ((show extMid.steps W rd sa = 5 by
          simp [extMid, seqs, Stmt.steps]) ▸ exec_eval W rd extMid
            (loopFree_seqs _ (by simp [Stmt.LoopFree])) sa)
          (Exec.seq hcc (hsteps ▸ exec_eval W rd extTail
            (loopFree_seqs _ (by simp [Stmt.LoopFree])) sc))),
        by omega, ⟨?_, ?_, ?_⟩, ?_⟩
      · simp [hsd, extTail, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, c14,
          gc 1 (by decide), h1, Nat.mod_eq_of_lt (show k + 1 < W by omega)]
      · funext a
        simp only [hsd, extTail, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, r26, c47,
          c48, c14, gc 7 (by decide), h7, gc 41 (by decide), h41, gc 45 (by decide), h45,
          Nat.mod_eq_of_lt hval', Nat.mod_eq_of_lt (show B + IT < W by omega),
          Nat.mod_eq_of_lt (show B + IT + k < W by omega),
          Nat.mod_eq_of_lt (show BACKB + IT < W by omega),
          Nat.mod_eq_of_lt (show BACKB + IT + k < W by omega), Nat.mod_eq_of_lt hARGq]
        simp only [show (30 : ℕ) ≠ 28 by decide, ite_false, ite_true]
        rw [hmc, hmb, hma, hmk]
        unfold extMem
        by_cases h1a : a = BACKB + IT + k
        · subst h1a
          rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]
          congr 2
          omega
        · rw [ite_eq_right h1a]
          by_cases h2a : a = B + IT + k
          · subst h2a
            rw [ite_eq_left rfl, ite_eq_left ⟨by omega, by omega⟩]
            simp only [Nat.add_sub_cancel_left]
          · rw [ite_eq_right h2a]
            by_cases h3a : B + IT ≤ a ∧ a < B + IT + k
            · rw [ite_eq_left h3a, ite_eq_left ⟨h3a.1, by omega⟩]
            · rw [ite_eq_right h3a, ite_eq_right (by omega)]
              by_cases h4a : BACKB + IT ≤ a ∧ a < BACKB + IT + k
              · rw [ite_eq_left h4a, ite_eq_left ⟨h4a.1, by omega⟩]
              · rw [ite_eq_right h4a, ite_eq_right (by omega)]
      · intro r hr
        have hr' : r ∉ [14, 15, 28, 30] := fun h => hr (by simp [extRegs] at h ⊢; omega)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
        simp only [hsd, extTail, seqs, Stmt.eval, writeWord_apply, ite_eq_right hr'.1, ite_eq_right hr'.2.1,
          ite_eq_right hr'.2.2.1, ite_eq_right hr'.2.2.2]
        exact gc r hr
      · simp only [hsd, extTail, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, c15,
          gc 1 (by decide), h1]
        simp only [show (15 : ℕ) ≠ 14 by decide, ite_false, ite_true]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega)
    (s := s₁) ⟨by rw [hreg]; simp, by rw [hm₁, hm, hext0],
      fun r hr => by
        have hr' : r ∉ [14, 15] := fun h => hr (by simp [extRegs] at h ⊢; omega)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
        rw [hreg]
        simp [hr']⟩
    (by rw [hreg]; simp)
  obtain ⟨-, hm₂, hf₂⟩ := hI
  refine ⟨s₂, 2 + k₂, Exec.seq (hk₁ ▸ hinit) hl, ?_, hm₂, hf₂⟩
  have : pw * (27 * d + 40 + 2) = pw * (27 * d + 42) := by ring
  omega

end Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program
