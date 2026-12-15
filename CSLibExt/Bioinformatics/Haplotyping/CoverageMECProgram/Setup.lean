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
# The setup of the coverage MEC program

The largest depth, the table stride and the memory layout computed by `setup`.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program

open Cslib.Computability.Machines.MECWordRAM Cslib.Computability.Machines.MECWordRAM.Structured

variable (W : ℕ) (rd : InputField → ℕ → ℕ → ℕ)

-- The largest depth over the sites `j' < j`.
def maxDep (j : ℕ) : ℕ := (Finset.range j).sup fun j' => rd .depth j' 0

theorem maxDep_succ (j : ℕ) : maxDep rd (j + 1) = max (maxDep rd j) (rd .depth j 0) := by
  simp only [maxDep, Finset.range_add_one, Finset.sup_insert]
  exact sup_comm _ _

theorem exec_maxDepth (s : State) (N tmax : ℕ) (h0 : s.regs 0 = 0) (h1 : s.regs 1 = 1)
    (h4 : s.regs 4 = N) (hdep : ∀ j, rd .depth j 0 ≤ tmax) (hNW : N + 1 < W)
    (htW : tmax < W) :
    ∃ s' k, Exec W rd maxDepth s s' k ∧ k ≤ 9 * N + 4 ∧ s'.mem = s.mem ∧
      s'.regs 5 = maxDep rd N ∧ Frame s s' [5, 8, 9, 10, 25] := by
  have hinit := exec_eval W rd (seqs [.lit 5 0, .lit 8 0, movR 9 4])
    (loopFree_seqs _ (by simp [Stmt.LoopFree])) s
  set s₁ := (seqs [.lit 5 0, .lit 8 0, movR 9 4]).eval W rd s with hs₁
  have hk₁ : (seqs [.lit 5 0, .lit 8 0, movR 9 4]).steps W rd s = 3 := by
    simp [seqs, Stmt.steps]
  have hreg : ∀ r, s₁.regs r = if r = 9 then N else if r = 8 then 0 else if r = 5 then 0
      else s.regs r := by
    intro r
    simp only [hs₁, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h0, h4, Nat.zero_mod,
      Nat.add_zero, Nat.mod_eq_of_lt (show N < W by omega)]
    split_ifs <;> simp_all
  have hm₁ : s₁.mem = s.mem := by simp [hs₁, seqs, Stmt.eval]
  obtain ⟨s₂, k₂, hl, hk₂, hI⟩ := exec_loop_count W rd (c := 9) (b := maxDepthBody)
    (fun j st => st.mem = s.mem ∧ st.regs 8 = j ∧ st.regs 5 = maxDep rd j ∧
      Frame s st [5, 8, 9, 10, 25]) N 7
    (fun j hj st ⟨hm, h8, h5, hf⟩ hc => by
      have st0 : st.regs 0 = 0 := by rw [hf 0 (by decide), h0]
      have st1 : st.regs 1 = 1 := by rw [hf 1 (by decide), h1]
      have hd := hdep j
      have hmd : maxDep rd j ≤ tmax := Finset.sup_le fun j' _ => hdep j'
      have md : rd .depth j 0 % W = rd .depth j 0 := Nat.mod_eq_of_lt (by omega)
      have m8 : (j + 1) % W = j + 1 := Nat.mod_eq_of_lt (by omega)
      have m9 : (N - j - 1) % W = N - (j + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h1W : 1 < W := by omega
      refine ⟨maxDepthBody.eval W rd st, maxDepthBody.steps W rd st,
        exec_eval W rd _ (loopFree_seqs _ (by simp [Stmt.LoopFree])) st, ?_, ?_, ?_⟩
      · by_cases hle : rd .depth j 0 ≤ maxDep rd j <;>
          simp [maxDepthBody, seqs, Stmt.steps, Stmt.eval, writeWord_apply, Arithmetic.eval, h8,
            h5, st0, md, hle, Nat.mod_eq_of_lt h1W]
      · refine ⟨by simp [maxDepthBody, seqs, Stmt.eval, hm], ?_, ?_, ?_⟩
        · by_cases hle : rd .depth j 0 ≤ maxDep rd j <;>
            simp [maxDepthBody, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h8, h5, st0,
              st1, md, hle, Nat.mod_eq_of_lt h1W, m8]
        · rw [maxDep_succ]
          by_cases hle : rd .depth j 0 ≤ maxDep rd j
          · simp [maxDepthBody, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h8, h5, st0,
              md, hle, Nat.mod_eq_of_lt h1W]
          · simp [maxDepthBody, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h8, h5, st0,
              md, hle, Nat.mod_eq_of_lt h1W]
            omega
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          rw [← hf r (by simp [hr])]
          by_cases hle : rd .depth j 0 ≤ maxDep rd j <;>
            simp [maxDepthBody, seqs, Stmt.eval, writeWord_apply, hr, hle]
      · by_cases hle : rd .depth j 0 ≤ maxDep rd j <;>
          simp [maxDepthBody, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h8, h5, st0,
            st1, md, hle, Nat.mod_eq_of_lt h1W, hc, m9])
    (s := s₁) ⟨hm₁, by rw [hreg]; simp, by rw [hreg]; simp [maxDep],
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [hreg]
        simp [hr]⟩
    (by rw [hreg]; simp)
  obtain ⟨hm₂, -, h5₂, hf₂⟩ := hI
  exact ⟨s₂, 3 + k₂, Exec.seq (hk₁ ▸ hinit) hl, by omega, hm₂, h5₂, hf₂⟩

-- The value of the global registers after `setup`, for `m` rows, `n` sites and coverage `t`.
structure Globals (st : State) (m n t : ℕ) : Prop where
  r0 : st.regs 0 = 0
  r1 : st.regs 1 = 1
  r2 : st.regs 2 = 2
  r3 : st.regs 3 = m
  r4 : st.regs 4 = n
  r5 : st.regs 5 = t
  r6 : st.regs 6 = 2 ^ t
  r7 : st.regs 7 = 1 + m + (n + n)
  r41 : st.regs 41 = 1 + m + (n + n) + n * 2 ^ t
  r37 : st.regs 37 = 1 + m + (n + n) + n * 2 ^ t + n * 2 ^ t
  r38 : st.regs 38 = 1 + m + (n + n) + n * 2 ^ t + n * 2 ^ t + 2 ^ t
  r39 : st.regs 39 = 1 + m + (n + n) + n * 2 ^ t + n * 2 ^ t + 2 ^ t + 2 ^ t
  r40 : st.regs 40 = 1 + m + (n + n) + n * 2 ^ t + n * 2 ^ t + 2 ^ t + 2 ^ t + 2 ^ t

-- The registers that hold the globals.
def globalRegs : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 37, 38, 39, 40, 41]

theorem Globals.of_frame {st st' : State} {m n t : ℕ} (h : Globals st m n t) {L : List ℕ}
    (hf : Frame st st' L) (hL : ∀ r ∈ L, r ∉ globalRegs) : Globals st' m n t := by
  have e : ∀ r ∈ globalRegs, st'.regs r = st.regs r := fun r hr => hf r fun h' => hL r h' hr
  exact ⟨by rw [e 0 (by decide), h.r0], by rw [e 1 (by decide), h.r1],
    by rw [e 2 (by decide), h.r2], by rw [e 3 (by decide), h.r3], by rw [e 4 (by decide), h.r4],
    by rw [e 5 (by decide), h.r5], by rw [e 6 (by decide), h.r6], by rw [e 7 (by decide), h.r7],
    by rw [e 41 (by decide), h.r41], by rw [e 37 (by decide), h.r37],
    by rw [e 38 (by decide), h.r38], by rw [e 39 (by decide), h.r39],
    by rw [e 40 (by decide), h.r40]⟩

theorem exec_setup (m n t : ℕ) (hrc : ∀ j k, rd .rowCount j k = m)
    (hsc : ∀ j k, rd .siteCount j k = n) (hdep : ∀ j, rd .depth j 0 ≤ t) (hmax : maxDep rd n = t)
    (hW : 1 + m + (n + n) + n * 2 ^ t + n * 2 ^ t + 4 * 2 ^ t + t + n + 2 < W) :
    ∃ s' k, Exec W rd setup ⟨fun _ => 0, fun _ => 0⟩ s' k ∧ k ≤ 9 * n + 4 * t + 24 ∧
      s'.mem = (fun _ => 0) ∧ Globals s' m n t := by
  have hT : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have htT : t < 2 ^ t := Nat.lt_two_pow_self
  set s0 : State := ⟨fun _ => 0, fun _ => 0⟩
  have hhead := exec_eval W rd setupHead (loopFree_seqs _ (by simp [Stmt.LoopFree])) s0
  set s₁ := setupHead.eval W rd s0 with hs₁
  have hk₁ : setupHead.steps W rd s0 = 7 := by simp [setupHead, seqs, Stmt.steps]
  have hreg₁ : ∀ r, s₁.regs r = if r = 7 then 1 + m + (n + n) else if r = 31 then n + n
      else if r = 4 then n else if r = 3 then m else if r = 2 then 2 else if r = 1 then 1
      else 0 := by
    intro r
    simp only [hs₁, setupHead, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, s0, hrc, hsc]
    split_ifs <;> first | rfl | (simp_all; done) | (rw [Nat.mod_eq_of_lt (by omega)]) |
      (simp only [Nat.mod_eq_of_lt (show 1 < W by omega), Nat.mod_eq_of_lt (show 2 < W by omega),
        Nat.mod_eq_of_lt (show m < W by omega), Nat.mod_eq_of_lt (show n < W by omega),
        Nat.mod_eq_of_lt (show 1 + m < W by omega), Nat.mod_eq_of_lt (show n + n < W by omega),
        Nat.mod_eq_of_lt (show 1 + m + (n + n) < W by omega)] <;> simp_all)
  have hm₁ : s₁.mem = fun _ => 0 := by simp [hs₁, setupHead, seqs, Stmt.eval, s0]
  obtain ⟨s₂, k₂, hmd, hk₂, hm₂, h5₂, hf₂⟩ := exec_maxDepth W rd s₁ n t
    (by rw [hreg₁]; simp) (by rw [hreg₁]; simp) (by rw [hreg₁]; simp) hdep (by omega) (by omega)
  have e₂ : ∀ r, r ∉ [5, 8, 9, 10, 25] → s₂.regs r = s₁.regs r := hf₂
  obtain ⟨s₃, k₃, hpw, hk₃, hm₃, h6₃, hf₃⟩ := exec_pow2 W rd 6 5 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s₂
    (by rw [e₂ 0 (by decide), hreg₁]; simp) (by rw [e₂ 1 (by decide), hreg₁]; simp)
    (by rw [e₂ 2 (by decide), hreg₁]; simp) (by rw [h5₂, hmax]; omega)
  have e₃ : ∀ r, r ∉ [6, 59] → s₃.regs r = s₂.regs r := hf₃
  have r3 : ∀ r ∈ [1, 2, 3, 4, 7], s₃.regs r = s₁.regs r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [e₃ r (by rcases hr with h | h | h | h | h <;> simp [h]),
      e₂ r (by rcases hr with h | h | h | h | h <;> simp [h])]
  have s3_5 : s₃.regs 5 = t := by rw [e₃ 5 (by decide), h5₂, hmax]
  have s3_6 : s₃.regs 6 = 2 ^ t := by rw [h6₃, s3_5]
  have s3_4 : s₃.regs 4 = n := by rw [r3 4 (by simp), hreg₁]; simp
  have s3_7 : s₃.regs 7 = 1 + m + (n + n) := by rw [r3 7 (by simp), hreg₁]; simp
  have hbases := exec_eval W rd setupBases (loopFree_seqs _ (by simp [Stmt.LoopFree])) s₃
  set s₄ := setupBases.eval W rd s₃ with hs₄
  have hk₄ : setupBases.steps W rd s₃ = 6 := by simp [setupBases, seqs, Stmt.steps]
  have hmul : n * 2 ^ t < W := by omega
  refine ⟨s₄, 7 + (k₂ + (k₃ + 6)),
    Exec.seq (hk₁ ▸ hhead) (Exec.seq hmd (Exec.seq hpw (hk₄ ▸ hbases))), ?_, ?_, ?_⟩
  · rw [h5₂, hmax] at hk₃
    omega
  · simp [hs₄, setupBases, seqs, Stmt.eval, hm₃, hm₂, hm₁]
  · have r0 : s₃.regs 0 = 0 := by rw [e₃ 0 (by decide), e₂ 0 (by decide), hreg₁]; simp
    have r1 : s₃.regs 1 = 1 := by rw [r3 1 (by simp), hreg₁]; simp
    have r2 : s₃.regs 2 = 2 := by rw [r3 2 (by simp), hreg₁]; simp
    have r3' : s₃.regs 3 = m := by rw [r3 3 (by simp), hreg₁]; simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hs₄, setupBases, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, r0, r1, r2,
      r3', s3_4, s3_5, s3_6, s3_7] <;>
    simp <;>
    (try rw [Nat.mod_eq_of_lt hmul]) <;>
    (try rw [Nat.mod_eq_of_lt (by omega)]) <;>
    (try rw [Nat.mod_eq_of_lt (by omega)]) <;>
    (try rw [Nat.mod_eq_of_lt (by omega)]) <;>
    (try rw [Nat.mod_eq_of_lt (by omega)]) <;>
    (try rw [Nat.mod_eq_of_lt (by omega)]) <;>
    omega

end Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program
