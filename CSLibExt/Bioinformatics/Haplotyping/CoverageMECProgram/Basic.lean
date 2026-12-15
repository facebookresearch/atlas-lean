/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECProgram.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Set

/-!
# Executions of the basic blocks of the coverage MEC program

Executions, step bounds and register effects of the powers of two, the allele counts and the
column cost.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program

open Cslib.Computability.Machines.MECWordRAM Cslib.Computability.Machines.MECWordRAM.Structured

variable (W : ℕ) (rd : InputField → ℕ → ℕ → ℕ)

theorem writeWord_apply (f : ℕ → ℕ) (a v b : ℕ) :
    writeWord f a v b = if b = a then v else f b := rfl

theorem loopFree_seqs : ∀ l : List Stmt, (∀ p ∈ l, p.LoopFree) → (seqs l).LoopFree
  | [], _ => trivial
  | [p], h => h p (List.mem_singleton_self p)
  | p :: q :: ps, h =>
    ⟨h p List.mem_cons_self, loopFree_seqs (q :: ps) fun x hx => h x (List.mem_cons_of_mem p hx)⟩

-- Registers outside `L` are unchanged from `s` to `s'`.
def Frame (s s' : State) (L : List ℕ) : Prop :=
  ∀ r, r ∉ L → s'.regs r = s.regs r

theorem Frame.trans {s₁ s₂ s₃ : State} {L : List ℕ} (h₁ : Frame s₁ s₂ L) (h₂ : Frame s₂ s₃ L) :
    Frame s₁ s₃ L := fun r hr => (h₂ r hr).trans (h₁ r hr)

theorem Frame.mono {s s' : State} {L L' : List ℕ} (h : Frame s s' L) (hL : ∀ r ∈ L, r ∈ L') :
    Frame s s' L' := fun r hr => h r fun h' => hr (hL r h')

theorem Frame.refl (s : State) (L : List ℕ) : Frame s s L := fun _ _ => rfl

/-! ### Powers of two -/

theorem exec_pow2 (dst e : ℕ) (hd59 : dst ≠ 59) (hd0 : dst ≠ 0) (hd1 : dst ≠ 1)
    (hd2 : dst ≠ 2) (he59 : e ≠ 59) (hed : e ≠ dst) (s : State) (h0 : s.regs 0 = 0)
    (h1 : s.regs 1 = 1) (h2 : s.regs 2 = 2) (hW : 2 ^ s.regs e < W) :
    ∃ s' k, Exec W rd (pow2 dst e) s s' k ∧ k ≤ 4 * s.regs e + 3 ∧ s'.mem = s.mem ∧
      s'.regs dst = 2 ^ s.regs e ∧ Frame s s' [dst, 59] := by
  have hEW : s.regs e < W := lt_of_lt_of_le Nat.lt_two_pow_self hW.le
  have h1W : 1 < W := lt_of_le_of_lt Nat.one_le_two_pow hW
  have hinit := exec_eval W rd (seqs [.lit dst 1, movR 59 e])
    (loopFree_seqs _ (by simp [Stmt.LoopFree])) s
  set s₁ := (seqs [.lit dst 1, movR 59 e]).eval W rd s with hs₁
  have hs₁dst : s₁.regs dst = 1 := by
    simp [hs₁, seqs, Stmt.eval, writeWord_apply, hd59, Nat.mod_eq_of_lt h1W]
  have hs₁59 : s₁.regs 59 = s.regs e := by
    simp [hs₁, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, hed, h0, hd0.symm,
      Nat.mod_eq_of_lt hEW]
  have hs₁f : ∀ r, r ≠ dst → r ≠ 59 → s₁.regs r = s.regs r := by
    intro r hr1 hr2
    simp [hs₁, seqs, Stmt.eval, writeWord_apply, hr1, hr2]
  have hs₁m : s₁.mem = s.mem := by simp [hs₁, seqs, Stmt.eval]
  have hk₁ : (seqs [.lit dst 1, movR 59 e]).steps W rd s = 2 := by
    simp [seqs, Stmt.steps]
  obtain ⟨s₂, k₂, hl, hk₂, hI⟩ := exec_loop_count W rd (c := 59)
    (b := seqs [mulR dst dst 2, subR 59 59 1])
    (fun j st => st.mem = s.mem ∧ st.regs dst = 2 ^ j ∧
      ∀ r, r ≠ dst → r ≠ 59 → st.regs r = s.regs r) (s.regs e) 2
    (fun j hj st ⟨hm, hd, hf⟩ hc => by
      refine ⟨(seqs [mulR dst dst 2, subR 59 59 1]).eval W rd st,
        (seqs [mulR dst dst 2, subR 59 59 1]).steps W rd st,
        exec_eval W rd _ (loopFree_seqs _ (by simp [Stmt.LoopFree])) st,
        by simp [seqs, Stmt.steps], ?_, ?_⟩
      · have hst2 : st.regs 2 = 2 := by rw [hf 2 hd2.symm (by omega), h2]
        have hst1 : st.regs 1 = 1 := by rw [hf 1 hd1.symm (by omega), h1]
        have hp : 2 ^ (j + 1) < W :=
          lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hW
        refine ⟨by simp [seqs, Stmt.eval, hm], ?_, ?_⟩
        · simp only [seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, ite_eq_right hd59,
            eq_self_iff_true, ite_true, hd, hst2]
          rw [← pow_succ, Nat.mod_eq_of_lt hp]
        · intro r hr1 hr2
          simp [seqs, Stmt.eval, writeWord_apply, hr1, hr2, hf r hr1 hr2]
      · have hst1 : st.regs 1 = 1 := by rw [hf 1 hd1.symm (by omega), h1]
        simp only [seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, eq_self_iff_true, ite_true,
          ite_eq_right hd59.symm, ite_eq_right hd1.symm, hc, hst1]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega)
    (s := s₁) ⟨hs₁m, by rw [hs₁dst, pow_zero], hs₁f⟩ hs₁59
  obtain ⟨hm₂, hd₂, hf₂⟩ := hI
  refine ⟨s₂, 2 + k₂, Exec.seq (hk₁ ▸ hinit) hl, by omega, hm₂, hd₂,
    fun r hr => hf₂ r (fun h => hr (by simp [h])) (fun h => hr (by simp [h]))⟩

/-! ### Allele counts -/

-- The number of slots `s < j` with `testBit P s = b` whose allele at site `i` has code `v`.
def cnt (i P : ℕ) (b : Bool) (v j : ℕ) : ℕ :=
  ∑ s ∈ Finset.range j, if P.testBit s = b ∧ rd .allele i s = v then 1 else 0

theorem cnt_zero (i P : ℕ) (b : Bool) (v : ℕ) : cnt rd i P b v 0 = 0 := by
  simp [cnt]

theorem cnt_succ (i P : ℕ) (b : Bool) (v j : ℕ) :
    cnt rd i P b v (j + 1) =
      cnt rd i P b v j + if P.testBit j = b ∧ rd .allele i j = v then 1 else 0 := by
  simp [cnt, Finset.sum_range_succ]

theorem cnt_le (i P : ℕ) (b : Bool) (v j : ℕ) : cnt rd i P b v j ≤ j := by
  induction j with
  | zero => simp [cnt_zero]
  | succ j ih =>
    rw [cnt_succ]
    split_ifs <;> omega

-- The registers the allele counts may change.
def countsRegs : List ℕ := [16, 17, 18, 19, 20, 21, 22, 23, 24, 51, 52, 53, 54]

theorem countsBody_spec (st : State) (i d P j : ℕ) (hj : j < d)
    (h0 : st.regs 0 = 0) (h1 : st.regs 1 = 1) (h2 : st.regs 2 = 2) (h8 : st.regs 8 = i)
    (h16 : st.regs 16 = j) (h17 : st.regs 17 = d - j) (h18 : st.regs 18 = P / 2 ^ j)
    (h21 : st.regs 21 = cnt rd i P true 1 j) (h22 : st.regs 22 = cnt rd i P true 2 j)
    (h23 : st.regs 23 = cnt rd i P false 1 j) (h24 : st.regs 24 = cnt rd i P false 2 j)
    (ha : rd .allele i j ≤ 2) (hdW : d + 3 < W) (hPW : P < W) :
    (countsBody.eval W rd st).mem = st.mem ∧ (countsBody.eval W rd st).regs 16 = j + 1 ∧
      (countsBody.eval W rd st).regs 17 = d - (j + 1) ∧
      (countsBody.eval W rd st).regs 18 = P / 2 ^ (j + 1) ∧
      (countsBody.eval W rd st).regs 21 = cnt rd i P true 1 (j + 1) ∧
      (countsBody.eval W rd st).regs 22 = cnt rd i P true 2 (j + 1) ∧
      (countsBody.eval W rd st).regs 23 = cnt rd i P false 1 (j + 1) ∧
      (countsBody.eval W rd st).regs 24 = cnt rd i P false 2 (j + 1) ∧
      Frame st (countsBody.eval W rd st) countsRegs ∧ countsBody.steps W rd st ≤ 13 := by
  have c1 := cnt_le rd i P true 1 j
  have c2 := cnt_le rd i P true 2 j
  have c3 := cnt_le rd i P false 1 j
  have c4 := cnt_le rd i P false 2 j
  have hdiv : P / 2 ^ j / 2 = P / 2 ^ (j + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
  have hdivlt : P / 2 ^ (j + 1) < W := lt_of_le_of_lt (Nat.div_le_self _ _) hPW
  have hm16 : (j + 1) % W = j + 1 := Nat.mod_eq_of_lt (by omega)
  have hm17 : (d - j - 1) % W = d - (j + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hm18 : P / 2 ^ j / 2 % W = P / 2 ^ (j + 1) := by rw [hdiv, Nat.mod_eq_of_lt hdivlt]
  rw [cnt_succ, cnt_succ, cnt_succ, cnt_succ]
  generalize hA : rd .allele i j = a at ha ⊢
  rcases Nat.mod_two_eq_zero_or_one (P / 2 ^ j) with hb | hb
  · have htb : P.testBit j = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hb]
      rfl
    have hm19 : P / 2 ^ j % 2 % W = 0 := by rw [hb, Nat.zero_mod]
    interval_cases a <;>
    · simp only [countsBody, seqs, Stmt.eval, Stmt.steps, writeWord_apply, Arithmetic.eval, h0,
        h1, h2, h8, h16, h17, h18, h21, h22, h23, h24, hA, hb, htb, hm16, hm17, hm18, hm19]
      refine ⟨rfl, by simp, by simp, by simp, by simp, by simp, ?_, ?_, ?_, by simp⟩
      · simp
        omega
      · simp
        omega
      · intro r hr
        simp only [countsRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [hr]
  · have htb : P.testBit j = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hb]
      rfl
    have hm19 : P / 2 ^ j % 2 % W = 1 := by rw [hb, Nat.mod_eq_of_lt (by omega)]
    interval_cases a <;>
    · simp only [countsBody, seqs, Stmt.eval, Stmt.steps, writeWord_apply, Arithmetic.eval, h0,
        h1, h2, h8, h16, h17, h18, h21, h22, h23, h24, hA, hb, htb, hm16, hm17, hm18, hm19]
      refine ⟨rfl, by simp, by simp, by simp, ?_, ?_, by simp, by simp, ?_, by simp⟩
      · simp
        omega
      · simp
        omega
      · intro r hr
        simp only [countsRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [hr]

theorem exec_counts (s : State) (i d P : ℕ) (h0 : s.regs 0 = 0) (h1 : s.regs 1 = 1)
    (h2 : s.regs 2 = 2) (h8 : s.regs 8 = i) (h10 : s.regs 10 = d) (h14 : s.regs 14 = P)
    (ha : ∀ k, rd .allele i k ≤ 2) (hdW : d + 3 < W) (hPW : P < W) :
    ∃ s' k, Exec W rd counts s s' k ∧ k ≤ 15 * d + 8 ∧ s'.mem = s.mem ∧
      s'.regs 21 = cnt rd i P true 1 d ∧ s'.regs 22 = cnt rd i P true 2 d ∧
      s'.regs 23 = cnt rd i P false 1 d ∧ s'.regs 24 = cnt rd i P false 2 d ∧
      Frame s s' countsRegs := by
  have hinit := exec_eval W rd countsInit (loopFree_seqs _ (by simp [Stmt.LoopFree])) s
  set s₁ := countsInit.eval W rd s with hs₁
  have hk₁ : countsInit.steps W rd s = 7 := by simp [countsInit, seqs, Stmt.steps]
  have e1 : s₁.mem = s.mem := by simp [hs₁, countsInit, seqs, Stmt.eval]
  have hreg : ∀ r, s₁.regs r = if r = 17 then d else if r = 16 then 0 else if r = 24 then 0
      else if r = 23 then 0 else if r = 22 then 0 else if r = 21 then 0
      else if r = 18 then P else s.regs r := by
    intro r
    simp only [hs₁, countsInit, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h0, h10, h14,
      Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt hPW, Nat.mod_eq_of_lt (show d < W by omega)]
    split_ifs <;> simp_all
  obtain ⟨s₂, k₂, hl, hk₂, hI⟩ := exec_loop_count W rd (c := 17) (b := countsBody)
    (fun j st => st.mem = s.mem ∧ st.regs 16 = j ∧ st.regs 18 = P / 2 ^ j ∧
      st.regs 21 = cnt rd i P true 1 j ∧ st.regs 22 = cnt rd i P true 2 j ∧
      st.regs 23 = cnt rd i P false 1 j ∧ st.regs 24 = cnt rd i P false 2 j ∧
      Frame s st countsRegs) d 13
    (fun j hj st ⟨hm, h16, h18, h21, h22, h23, h24, hf⟩ hc => by
      have hst : ∀ r, r ∉ countsRegs → st.regs r = s.regs r := hf
      obtain ⟨m', r16, r17, r18, r21, r22, r23, r24, hf', hsteps⟩ :=
        countsBody_spec W rd st i d P j hj
          (by rw [hst 0 (by decide), h0]) (by rw [hst 1 (by decide), h1])
          (by rw [hst 2 (by decide), h2]) (by rw [hst 8 (by decide), h8]) h16 hc h18 h21 h22
          h23 h24 (ha j) hdW hPW
      exact ⟨_, _, exec_eval W rd countsBody (loopFree_seqs _ (by simp [Stmt.LoopFree])) st,
        hsteps, ⟨m'.trans hm, r16, r18, r21, r22, r23, r24, hf.trans hf'⟩, r17⟩)
    (s := s₁) ⟨e1, by rw [hreg]; simp, by rw [hreg]; simp, by rw [hreg, cnt_zero]; simp,
      by rw [hreg, cnt_zero]; simp, by rw [hreg, cnt_zero]; simp, by rw [hreg, cnt_zero]; simp,
      fun r hr => by
        simp only [countsRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [hreg]
        simp [hr]⟩
    (by rw [hreg]; simp)
  obtain ⟨hm₂, -, -, r21, r22, r23, r24, hf₂⟩ := hI
  exact ⟨s₂, 7 + k₂, Exec.seq (hk₁ ▸ hinit) hl, by omega, hm₂, r21, r22, r23, r24, hf₂⟩

/-! ### Column cost -/

-- The registers the column cost may change.
def colCostRegs : List ℕ := countsRegs ++ [25, 26, 49, 50]

theorem colCostTail_spec (st : State) (h1W : 1 < W)
    (hW : st.regs 21 + st.regs 22 + st.regs 23 + st.regs 24 < W) :
    (colCostTail.eval W rd st).mem = st.mem ∧
      (colCostTail.eval W rd st).regs 26 =
        min (st.regs 21) (st.regs 22) + min (st.regs 23) (st.regs 24) ∧
      Frame st (colCostTail.eval W rd st) [25, 26, 49, 50] ∧
      colCostTail.steps W rd st ≤ 7 := by
  have m1 : 1 % W = 1 := Nat.mod_eq_of_lt h1W
  have m21 : st.regs 21 % W = st.regs 21 := Nat.mod_eq_of_lt (by omega)
  have m22 : st.regs 22 % W = st.regs 22 := Nat.mod_eq_of_lt (by omega)
  have m23 : st.regs 23 % W = st.regs 23 := Nat.mod_eq_of_lt (by omega)
  have m24 : st.regs 24 % W = st.regs 24 := Nat.mod_eq_of_lt (by omega)
  have mmin : (min (st.regs 21) (st.regs 22) + min (st.regs 23) (st.regs 24)) % W =
      min (st.regs 21) (st.regs 22) + min (st.regs 23) (st.regs 24) :=
    Nat.mod_eq_of_lt (by omega)
  by_cases ha : st.regs 21 ≤ st.regs 22 <;> by_cases hb : st.regs 23 ≤ st.regs 24 <;>
  · simp only [colCostTail, minReg, seqs, Stmt.eval, Stmt.steps, writeWord_apply,
      Arithmetic.eval, ha, hb, ite_true, ite_false, m1, Nat.zero_mod, Nat.add_zero, m21, m22,
      m23, m24]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp [min_def, ha, hb, mmin]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [hr]
    · simp

-- The column cost of the mask `P` at site `i` with `d` slots, from the allele counts.
def cc (i P d : ℕ) : ℕ :=
  min (cnt rd i P true 1 d) (cnt rd i P true 2 d) +
    min (cnt rd i P false 1 d) (cnt rd i P false 2 d)

theorem cc_le (i P d : ℕ) : cc rd i P d ≤ 2 * d := by
  have := cnt_le rd i P true 1 d
  have := cnt_le rd i P false 1 d
  unfold cc
  omega

theorem exec_colCost (s : State) (i d P : ℕ) (h0 : s.regs 0 = 0) (h1 : s.regs 1 = 1)
    (h2 : s.regs 2 = 2) (h8 : s.regs 8 = i) (h10 : s.regs 10 = d) (h14 : s.regs 14 = P)
    (ha : ∀ k, rd .allele i k ≤ 2) (hdW : 4 * d + 3 < W) (hPW : P < W) :
    ∃ s' k, Exec W rd colCost s s' k ∧ k ≤ 15 * d + 15 ∧ s'.mem = s.mem ∧
      s'.regs 26 = cc rd i P d ∧ Frame s s' colCostRegs := by
  obtain ⟨s₁, k₁, hex, hk₁, hm₁, r21, r22, r23, r24, hf₁⟩ :=
    exec_counts W rd s i d P h0 h1 h2 h8 h10 h14 ha (by omega) hPW
  have c1 := cnt_le rd i P true 1 d
  have c2 := cnt_le rd i P true 2 d
  have c3 := cnt_le rd i P false 1 d
  have c4 := cnt_le rd i P false 2 d
  obtain ⟨m', r26, hf', hsteps⟩ := colCostTail_spec W rd s₁ (by omega)
    (by rw [r21, r22, r23, r24]; omega)
  refine ⟨_, k₁ + colCostTail.steps W rd s₁,
    Exec.seq hex (exec_eval W rd colCostTail ?_ s₁), by omega, m'.trans hm₁, ?_, ?_⟩
  · simp [colCostTail, minReg, seqs, Stmt.LoopFree]
  · rw [r26, r21, r22, r23, r24]
    rfl
  · intro r hr
    have h1' : r ∉ [25, 26, 49, 50] := fun h => hr (by simp [colCostRegs, h])
    have h2' : r ∉ countsRegs := fun h => hr (by simp [colCostRegs, h])
    rw [hf' r h1', hf₁ r h2']

end Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program
