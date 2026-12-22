/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECProgram.Back
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Set

/-!
# The finishing phase

Executions of `finish`: the search for a least-cost mask at the last site, the store of its cost,
and the backtracking along the back pointers from it.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program

open Cslib.Computability.Machines.MECWordRAM Cslib.Computability.Machines.MECWordRAM.Structured

variable {m n : ℕ} (M : FragmentMatrix m n) (rows : Fin n → List (Fin m))

-- The masks along the back pointers from the mask `P` at the site `last`, after `k` steps.
def chainMask (mem : ℕ → ℕ) (BB T last P : ℕ) : ℕ → ℕ
  | 0 => P
  | k + 1 => mem (BB + (last - k) * T + chainMask mem BB T last P k)

-- Masks at all sites, below their bounds, consistent, and with costs following the recurrence.
structure Chain (Q : Fin n → ℕ) : Prop where
  lt : ∀ j, Q j < 2 ^ (rows j).length
  cons : Consistent rows Q
  cost : ∀ j j' : Fin n, j.val = j'.val + 1 →
    maskCost M rows j (Q j) = columnCost M j (maskSet (rows j) (Q j)) + maskCost M rows j' (Q j')

variable {M rows}

theorem chain_of_dpInv (mem : ℕ → ℕ) (B BB T P : ℕ) (hn : 1 ≤ n)
    (hdp : DPInv M rows mem B BB T n) (hP : P < 2 ^ (rows ⟨n - 1, by omega⟩).length) :
    Chain M rows (fun j => chainMask mem BB T (n - 1) P (n - 1 - j.val)) ∧
      ∀ j j' : Fin n, j.val = j'.val + 1 →
        mem (BB + j.val * T + chainMask mem BB T (n - 1) P (n - 1 - j.val)) =
          chainMask mem BB T (n - 1) P (n - 1 - j'.val) := by
  have hstep : ∀ j j' : Fin n, j.val = j'.val + 1 →
      chainMask mem BB T (n - 1) P (n - 1 - j'.val) =
        mem (BB + j.val * T + chainMask mem BB T (n - 1) P (n - 1 - j.val)) := by
    intro j j' hjj
    rw [show n - 1 - j'.val = (n - 1 - j.val) + 1 by have := j.isLt; omega, chainMask,
      show n - 1 - (n - 1 - j.val) = j.val by have := j.isLt; omega]
  have hlt : ∀ k, ∀ j : Fin n, j.val + k = n - 1 →
      chainMask mem BB T (n - 1) P k < 2 ^ (rows j).length := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have hj' : j = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hj']
      exact hP
    | succ k ih =>
      intro j hj
      have hjn : j.val + 1 < n := by omega
      set jn : Fin n := ⟨j.val + 1, hjn⟩
      have h1 := ih jn (by simp [jn]; omega)
      have hb := ((hdp jn (by simp [jn]; omega) _ h1).2 j (by simp [jn])).1
      rw [chainMask, show n - 1 - k = jn.val by simp [jn]; omega]
      exact hb
  have hQlt : ∀ j : Fin n, chainMask mem BB T (n - 1) P (n - 1 - j.val) < 2 ^ (rows j).length :=
    fun j => hlt _ j (by have := j.isLt; omega)
  refine ⟨⟨hQlt, fun i j hij => ?_, fun j j' hjj => ?_⟩, fun j j' hjj => (hstep j j' hjj).symm⟩
  · have hb := (hdp j (by omega) _ (hQlt j)).2 i hij
    rw [hstep j i hij]
    exact hb.2.1
  · have hb := (hdp j (by omega) _ (hQlt j)).2 j' hjj
    rw [hstep j j' hjj]
    exact hb.2.2

-- The bound on the steps of `finish`.
def finishBound (n t : ℕ) : ℕ := 4 * t + 11 * 2 ^ t + n * (backBound t + 2) + 16

theorem exec_finish (h : IndexedCoverage M rows) (W : ℕ) (st : State) (hn : 1 ≤ n)
    (hg : Globals st m n (coverage M))
    (hdp : DPInv M rows st.mem (1 + m + (n + n)) (1 + m + (n + n) + n * 2 ^ coverage M)
      (2 ^ coverage M) n)
    (hW : WordOK W m n (coverage M)) :
    ∃ (st' : State) (k : ℕ) (Q : Fin n → ℕ), Exec W (inputValue M rows) finish st st' k ∧
      k ≤ finishBound n (coverage M) ∧ Chain M rows Q ∧
      BackInv M rows st'.mem st'.mem Q 0 ∧
      st'.mem 0 = maskCost M rows ⟨n - 1, by omega⟩ (Q ⟨n - 1, by omega⟩) ∧
      ∀ P < 2 ^ (rows ⟨n - 1, by omega⟩).length,
        maskCost M rows ⟨n - 1, by omega⟩ (Q ⟨n - 1, by omega⟩) ≤
          maskCost M rows ⟨n - 1, by omega⟩ P := by
  have hWa := hW.addr
  have hWv := hW.val
  set rd := inputValue M rows with hrd
  set t := coverage M with ht
  set T := 2 ^ t with hT
  set B := 1 + m + (n + n) with hB
  set BB := B + n * T with hBB
  set last : Fin n := ⟨n - 1, by omega⟩ with hlast
  set d := (rows last).length with hd
  have hdt : d ≤ t := length_le_coverage h last
  have hpd : 2 ^ d ≤ T := Nat.pow_le_pow_right (by norm_num) hdt
  have htT : t < T := Nat.lt_two_pow_self
  have hlT : (n - 1) * T + T = n * T := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  -- step 1
  set s₁ := (seqs [subR 8 4 1, mulR 45 8 6, .input 10 .depth 8 0]).eval W rd st with hs₁
  have hex₁ := exec_eval W rd (seqs [subR 8 4 1, mulR 45 8 6, .input 10 .depth 8 0])
    (of_decide_eq_true rfl) st
  have hk₁ : (seqs [subR 8 4 1, mulR 45 8 6, .input 10 .depth 8 0]).steps W rd st = 3 := by
    simp [seqs, Stmt.steps]
  have hreg₁ : ∀ r, s₁.regs r = if r = 10 then d else if r = 45 then (n - 1) * T
      else if r = 8 then n - 1 else st.regs r := by
    intro r
    have hdep : rd .depth (n - 1) 0 = d := input_depth M rows (show n - 1 < n by omega) 0
    have h4 : st.regs 4 = n := hg.r4
    have h1 : st.regs 1 = 1 := hg.r1
    have h6 : st.regs 6 = T := hg.r6
    have h0 : st.regs 0 = 0 := hg.r0
    have hn1 : n - 1 < W := by omega
    have hn1T : (n - 1) * T < W := by omega
    have hdW : d < W := by omega
    simp (disch := omega) [hs₁, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval,
      Nat.mod_eq_of_lt, h4, h1, h6, h0, hdep]
  have hm₁ : s₁.mem = st.mem := by simp [hs₁, seqs, Stmt.eval]
  have hg₁ : Globals s₁ m n t := hg.of_frame (L := [8, 10, 45]) (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hreg₁]
    simp [hr]) (by decide)
  -- step 2
  obtain ⟨s₂, k₂, hex₂, hk₂, hm₂, r12, hf₂⟩ := exec_pow2 W rd 12 10 (by decide) (by decide)
    (by decide) (by decide) (by decide) s₁ hg₁.r0 hg₁.r1 hg₁.r2
    (by rw [hreg₁, ite_eq_left rfl]; omega)
  have e₂ : ∀ r, r ∉ [12, 59] → s₂.regs r = s₁.regs r := hf₂
  have s1_10 : s₁.regs 10 = d := by rw [hreg₁]; simp
  rw [s1_10] at r12 hk₂
  have hg₂ : Globals s₂ m n t := hg₁.of_frame e₂ (by decide)
  -- step 3
  set s₃ := (seqs [addR 30 7 45, .load 42 30, .lit 43 0, .lit 14 0, movR 15 12]).eval W rd s₂
    with hs₃
  have hex₃ := exec_eval W rd (seqs [addR 30 7 45, .load 42 30, .lit 43 0, .lit 14 0,
    movR 15 12]) (of_decide_eq_true rfl) s₂
  have hk₃ : (seqs [addR 30 7 45, .load 42 30, .lit 43 0, .lit 14 0, movR 15 12]).steps W rd s₂
      = 5 := by simp [seqs, Stmt.steps]
  have s2_45 : s₂.regs 45 = (n - 1) * T := by rw [e₂ 45 (by decide), hreg₁]; simp
  have hV : ∀ P < 2 ^ d, st.mem (B + (n - 1) * T + P) = maskCost M rows last P :=
    fun P hP => (hdp last (by simp [last]; omega) P hP).1
  have hVW : ∀ P < 2 ^ d, maskCost M rows last P < W := fun P _ => by
    have : maskCost M rows last P ≤ n * t := maskCost_le h last P
    omega
  have hV0 : st.mem (B + (n - 1) * T) = maskCost M rows last 0 := by
    have := hV 0 (Nat.two_pow_pos d)
    rwa [Nat.add_zero] at this
  have hreg₃ : ∀ r, s₃.regs r = if r = 15 then 2 ^ d else if r = 14 then 0 else if r = 43 then 0
      else if r = 42 then maskCost M rows last 0 else if r = 30 then B + (n - 1) * T
      else s₂.regs r := by
    intro r
    have h7' : s₂.regs 7 = B := hg₂.r7
    have h0' : s₂.regs 0 = 0 := hg₂.r0
    have hc0 := hVW 0 (Nat.two_pow_pos d)
    have hBn : B + (n - 1) * T < W := by omega
    have hdW : 2 ^ d < W := by omega
    simp (disch := omega) [hs₃, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval,
      Nat.mod_eq_of_lt, h7', h0', s2_45, r12, hm₂, hm₁, hV0]
  have hm₃ : s₃.mem = st.mem := by simp [hs₃, seqs, Stmt.eval, hm₂, hm₁]
  have g₃ : ∀ r, r ∉ [14, 15, 30, 42, 43] → s₃.regs r = s₂.regs r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hreg₃]
    simp [hr]
  have hg₃ : Globals s₃ m n t := hg₂.of_frame g₃ (by decide)
  -- step 4: the best mask
  obtain ⟨s₄, k₄, hex₄, hk₄, hm₄, r43, r42, hmin, hf₄⟩ := exec_best W rd s₃ B ((n - 1) * T)
    (2 ^ d) (maskCost M rows last) Nat.one_le_two_pow hg₃.r0 hg₃.r1 hg₃.r7
    (by rw [g₃ 45 (by decide), s2_45]) (by rw [hreg₃]; simp) (by rw [hreg₃]; simp)
    (by rw [hreg₃]; simp) (by rw [hreg₃]; simp)
    (fun P hP => by rw [hm₃]; exact hV P hP) hVW (by omega)
  have e₄ : ∀ r, r ∉ [14, 15, 25, 28, 30, 42, 43] → s₄.regs r = s₃.regs r := hf₄
  have hg₄ : Globals s₄ m n t := hg₃.of_frame e₄ (by decide)
  set Ps := s₄.regs 43 with hPs
  -- step 5: the cost and the start of the backtracking
  set s₅ := (seqs [.store 0 42, movR 14 43, movR 9 4]).eval W rd s₄ with hs₅
  have hex₅ := exec_eval W rd (seqs [.store 0 42, movR 14 43, movR 9 4])
    (of_decide_eq_true rfl) s₄
  have hk₅ : (seqs [.store 0 42, movR 14 43, movR 9 4]).steps W rd s₄ = 3 := by
    simp [seqs, Stmt.steps]
  have hcostW : maskCost M rows last Ps < W := hVW Ps r43
  have hm₅ : ∀ a, s₅.mem a = if a = 0 then maskCost M rows last Ps else st.mem a := by
    intro a
    simp only [hs₅, seqs, Stmt.eval, writeWord_apply, hg₄.r0, r42, Nat.mod_eq_of_lt hcostW, hm₄,
      hm₃]
  have r14 : s₅.regs 14 = Ps := by
    have hPsW : s₄.regs 43 < W := by omega
    simp (disch := omega) [hs₅, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, hg₄.r0,
      Nat.mod_eq_of_lt, hPs]
  have r9 : s₅.regs 9 = n := by
    simp [hs₅, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, hg₄.r0, hg₄.r4,
      Nat.mod_eq_of_lt (show n < W by omega)]
  have g₅ : ∀ r, r ∉ [9, 14] → s₅.regs r = s₄.regs r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [hs₅, seqs, Stmt.eval, writeWord_apply, hr]
  have hg₅ : Globals s₅ m n t := hg₄.of_frame g₅ (by decide)
  have r8 : s₅.regs 8 = n - 1 := by
    rw [g₅ 8 (by decide), e₄ 8 (by decide), g₃ 8 (by decide), e₂ 8 (by decide), hreg₁]
    simp
  -- the chain of masks
  obtain ⟨hchain, hptr⟩ := chain_of_dpInv st.mem B BB T Ps hn hdp r43
  set Q : Fin n → ℕ := fun j => chainMask st.mem BB T (n - 1) Ps (n - 1 - j.val) with hQ
  have hQlast : Q last = Ps := by simp [hQ, last, chainMask]
  obtain ⟨s₆, k₆, hex₆, hk₆, hinv₆⟩ := exec_back h W s₅ s₅.mem Q hn hg₅ r8 r9
    (by rw [r14]; exact hQlast.symm) hchain.lt hchain.cons
    (fun j j' hjj => by
      rw [hm₅, ite_eq_right (by omega)]
      exact hptr j j' hjj)
    ⟨fun _ _ => rfl, fun r j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩ hW
  refine ⟨s₆, 3 + (k₂ + (5 + (k₄ + (3 + k₆)))), Q,
    Exec.seq (hk₁ ▸ hex₁) (Exec.seq hex₂ (Exec.seq (hk₃ ▸ hex₃) (Exec.seq hex₄
      (Exec.seq (hk₅ ▸ hex₅) hex₆)))), ?_, hchain, ?_, ?_, ?_⟩
  · unfold finishBound
    rw [← ht] at hk₆
    have : 2 ^ d * 11 ≤ 11 * T := by omega
    omega
  · obtain ⟨h0, hg', hh⟩ := hinv₆
    refine ⟨fun a ha => rfl, hg', hh⟩
  · rw [hinv₆.1 0 (Or.inl rfl), hm₅, ite_eq_left rfl, hQlast]
  · intro P hP
    rw [hQlast, ← r42]
    exact hmin P hP

end Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program
