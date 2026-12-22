/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECProgram.Groups
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Set

/-!
# Backtracking

Executions of the backtracking loop: from the best mask at the last site down to site `0`, each
iteration writes the groups of the rows covering the site and its two majority haplotype values,
and follows the back pointer of the current mask.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program

open Cslib.Computability.Machines.MECWordRAM Cslib.Computability.Machines.MECWordRAM.Structured

variable {m n : ℕ} (M : FragmentMatrix m n) (rows : Fin n → List (Fin m))

-- The memory after backtracking the sites `≥ J` along the masks `Q`: word `0` and the tables are
-- unchanged, the group word of a row covering a site `≥ J` is nonzero exactly when the row lies
-- in the set of that site's mask, and the haplotype words of the sites `≥ J` hold the majorities.
def BackInv (mem memdp : ℕ → ℕ) (Q : Fin n → ℕ) (J : ℕ) : Prop :=
  (∀ a, (a = 0 ∨ 1 + m + (n + n) ≤ a) → mem a = memdp a) ∧
  (∀ (r : Fin m) (j : Fin n), J ≤ j.val → r ∈ coveringRows M j →
    (mem (1 + r.val) ≠ 0 ↔ r ∈ maskSet (rows j) (Q j))) ∧
  (∀ j : Fin n, J ≤ j.val →
    (mem (1 + m + j.val) != 0) = majority M j (coveringRows M j \ maskSet (rows j) (Q j)) ∧
    (mem (1 + m + n + j.val) != 0) = majority M j (maskSet (rows j) (Q j)))

variable {M rows}

theorem bne_ite_le (a b : ℕ) : ((if a ≤ b then 1 else 0) != 0) = decide (a ≤ b) := by
  by_cases h : a ≤ b <;> simp [h]

theorem backHap_spec (W : ℕ) (rd : InputField → ℕ → ℕ → ℕ) (s : State) (I k F1 T1 F0 T0 : ℕ)
    (q1 : s.regs 1 = 1) (q3 : s.regs 3 = m) (q4 : s.regs 4 = n) (q8 : s.regs 8 = I)
    (q9 : s.regs 9 = n - k) (q21 : s.regs 21 = F1) (q22 : s.regs 22 = T1)
    (q23 : s.regs 23 = F0) (q24 : s.regs 24 = T0) (hX : 1 + m + I + n < W) :
    (backHap.eval W rd s).mem = (fun a => if a = 1 + m + I + n then (if F1 ≤ T1 then 1 else 0)
        else if a = 1 + m + I then (if F0 ≤ T0 then 1 else 0) else s.mem a) ∧
      (backHap.eval W rd s).regs 25 = (if n - k ≤ 1 then 1 else 0) ∧
      (∀ r, r ∉ [25, 30, 57, 58] → (backHap.eval W rd s).regs r = s.regs r) ∧
      backHap.steps W rd s = 8 := by
  have h1W : 1 < W := by omega
  have hv : ∀ (c : Prop) [Decidable c], (if c then 1 else 0 : ℕ) % W = if c then 1 else 0 :=
    fun c _ => by split_ifs <;> simp [Nat.mod_eq_of_lt h1W]
  refine ⟨?_, ?_, ?_, by simp [backHap, seqs, Stmt.steps]⟩
  · funext a
    simp (disch := omega) [backHap, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval,
      Nat.mod_eq_of_lt, hv, q1, q3, q4, q8, q21, q22, q23, q24]
  · simp (disch := omega) [backHap, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval,
      Nat.mod_eq_of_lt, hv, q1, q9]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [backHap, seqs, Stmt.eval, writeWord_apply, hr]

theorem exec_backBody (h : IndexedCoverage M rows) (W : ℕ) (st : State) (memdp : ℕ → ℕ)
    (Q : Fin n → ℕ) (k : ℕ) (hk : k < n) (hg : Globals st m n (coverage M))
    (h8 : st.regs 8 = n - 1 - k) (h9 : st.regs 9 = n - k)
    (h14 : st.regs 14 = Q ⟨n - 1 - k, by omega⟩)
    (hQ : ∀ j, Q j < 2 ^ (rows j).length) (hcons : Consistent rows Q)
    (hback : ∀ j j' : Fin n, j.val = j'.val + 1 →
      memdp (1 + m + (n + n) + n * 2 ^ coverage M + j.val * 2 ^ coverage M + Q j) = Q j')
    (hinv : BackInv M rows st.mem memdp Q (n - k)) (hW : WordOK W m n (coverage M)) :
    ∃ st' a, Exec W (inputValue M rows) backBody st st' a ∧ a ≤ 24 * coverage M + 28 ∧
      BackInv M rows st'.mem memdp Q (n - (k + 1)) ∧ Globals st' m n (coverage M) ∧
      st'.regs 8 = n - 1 - (k + 1) ∧ st'.regs 9 = n - (k + 1) ∧
      ∀ hk' : k + 1 < n, st'.regs 14 = Q ⟨n - 1 - (k + 1), by omega⟩ := by
  obtain ⟨hW1, hW2, hW3⟩ := hW
  obtain ⟨hinv0, hinvg, hinvh⟩ := hinv
  set rd := inputValue M rows with hrd
  set t := coverage M with ht
  set T := 2 ^ t with hT
  set I := n - 1 - k with hI
  have hIn : I < n := by omega
  set j0 : Fin n := ⟨I, hIn⟩ with hj0
  set d := (rows j0).length with hd
  set P := Q j0 with hP
  have hdt : d ≤ t := length_le_coverage h j0
  have hpd : 2 ^ d ≤ T := Nat.pow_le_pow_right (by norm_num) hdt
  have hPd : P < 2 ^ d := hQ j0
  have htT : t < T := Nat.lt_two_pow_self
  have hIT : I * T + T ≤ n * T := by
    have := Nat.mul_le_mul_right T (show I + 1 ≤ n by omega)
    rwa [Nat.succ_mul] at this
  -- the depth
  set s₁ := (Stmt.input 10 .depth 8 0).eval W rd st with hs₁
  have hex₁ := exec_eval W rd (.input 10 .depth 8 0) trivial st
  have r10 : s₁.regs 10 = d := by
    have hdep : rd .depth I 0 = d := input_depth M rows hIn 0
    have hdW : d < W := by omega
    simp (disch := omega) [hs₁, Stmt.eval, writeWord_apply, h8, hg.r0, hdep, Nat.mod_eq_of_lt]
  have e₁ : ∀ r, r ≠ 10 → s₁.regs r = st.regs r := by
    intro r hr
    simp [hs₁, Stmt.eval, writeWord_apply, hr]
  have hm₁ : s₁.mem = st.mem := rfl
  -- the groups
  obtain ⟨s₂, k₂, hex₂, hk₂, hgr₂, hf₂⟩ := exec_groups h W s₁ j0 P
    (by rw [e₁ 0 (by decide), hg.r0]) (by rw [e₁ 1 (by decide), hg.r1])
    (by rw [e₁ 2 (by decide), hg.r2]) (by rw [e₁ 8 (by decide), h8]) r10
    (by rw [e₁ 14 (by decide), h14]) (by omega) (by omega)
  have e₂ : ∀ r, r ∉ [16, 17, 18, 19, 30, 32] → s₂.regs r = s₁.regs r := hf₂
  -- the counts
  obtain ⟨s₃, k₃, hex₃, hk₃, hm₃, r21, r22, r23, r24, hf₃⟩ := exec_counts W rd s₂ I d P
    (by rw [e₂ 0 (by decide), e₁ 0 (by decide), hg.r0])
    (by rw [e₂ 1 (by decide), e₁ 1 (by decide), hg.r1])
    (by rw [e₂ 2 (by decide), e₁ 2 (by decide), hg.r2])
    (by rw [e₂ 8 (by decide), e₁ 8 (by decide), h8]) (by rw [e₂ 10 (by decide), r10])
    (by rw [e₂ 14 (by decide), e₁ 14 (by decide), h14]) (fun k => input_allele_le M rows I k)
    (by omega) (by omega)
  have e₃ : ∀ r, r ∉ countsRegs → s₃.regs r = s₂.regs r := hf₃
  have g₃ : ∀ r, r ∉ [10, 16, 17, 18, 19, 20, 21, 22, 23, 24, 30, 32, 51, 52, 53, 54] →
      s₃.regs r = st.regs r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [e₃ r (by simp [countsRegs]; omega), e₂ r (by simp; omega), e₁ r hr.1]
  have hg₃ : Globals s₃ m n t := hg.of_frame (L := [10, 16, 17, 18, 19, 20, 21, 22, 23, 24, 30,
    32, 51, 52, 53, 54]) g₃ (by decide)
  have c1 := cnt_le rd I P true 1 d
  have c2 := cnt_le rd I P true 2 d
  have c3 := cnt_le rd I P false 1 d
  have c4 := cnt_le rd I P false 2 d
  set F1 := cnt rd I P true 1 d
  set T1 := cnt rd I P true 2 d
  set F0 := cnt rd I P false 1 d
  set T0 := cnt rd I P false 2 d
  have s8 : s₃.regs 8 = I := by rw [g₃ 8 (by decide), h8]
  have s9 : s₃.regs 9 = n - k := by rw [g₃ 9 (by decide), h9]
  have s14 : s₃.regs 14 = P := by rw [g₃ 14 (by decide), h14]
  -- the tail
  set sT := backTail.eval W rd s₃ with hsT
  have hexT := exec_eval W rd backTail (of_decide_eq_true rfl) s₃
  have m9 : (n - k - 1) % W = n - (k + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨hHm, hH25, hHf, hHs⟩ := backHap_spec W rd s₃ I k F1 T1 F0 T0 hg₃.r1 hg₃.r3 hg₃.r4 s8
    s9 (by rw [r21]) (by rw [r22]) (by rw [r23]) (by rw [r24]) (by omega)
  set v57 := if F0 ≤ T0 then 1 else 0 with hv57
  set v58 := if F1 ≤ T1 then 1 else 0 with hv58
  set sH := backHap.eval W rd s₃ with hsH
  have hTeq : sT = (subR 9 9 1).eval W rd ((Stmt.ite 25 .skip backPtr).eval W rd sH) := rfl
  have hmem2 : ∀ a, m < a → s₂.mem a = st.mem a := fun a ha => hgr₂.2 a (Or.inr ha)
  -- the memory at the end
  have hTmem : sT.mem = sH.mem := by
    rw [hTeq]
    by_cases h25 : sH.regs 25 = 0 <;>
      simp [Stmt.eval, h25, backPtr, seqs]
  have hTsteps : backTail.steps W rd s₃ ≤ 15 := by
    simp only [backTail, Stmt.steps]
    rw [← hsH, hHs]
    by_cases h25 : sH.regs 25 = 0 <;> simp [Stmt.steps, h25, backPtr, seqs]
  have hH1 : sH.regs 1 = 1 := by rw [hHf 1 (by decide), hg₃.r1]
  have hH9 : sH.regs 9 = n - k := by rw [hHf 9 (by decide), s9]
  have hite9 : ((Stmt.ite 25 .skip backPtr).eval W rd sH).regs 9 = n - k := by
    by_cases h25 : sH.regs 25 = 0 <;>
      simp [Stmt.eval, h25, backPtr, seqs, writeWord_apply, hH9]
  have hite1 : ((Stmt.ite 25 .skip backPtr).eval W rd sH).regs 1 = 1 := by
    by_cases h25 : sH.regs 25 = 0 <;>
      simp [Stmt.eval, h25, backPtr, seqs, writeWord_apply, hH1]
  have hT9 : sT.regs 9 = n - (k + 1) := by
    rw [hTeq]
    generalize (Stmt.ite 25 .skip backPtr).eval W rd sH = Y at hite9 hite1
    simp only [Stmt.eval, writeWord_apply, Arithmetic.eval, ite_true, hite9, hite1]
    exact m9
  have hTf : ∀ r, r ∉ [8, 9, 14, 25, 30, 45, 57, 58] → sT.regs r = s₃.regs r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hTeq]
    by_cases h25 : sH.regs 25 = 0 <;>
      simp [Stmt.eval, h25, backPtr, seqs, writeWord_apply, hr, hHf r (by simp; omega)]
  have hgT : Globals sT m n t := hg₃.of_frame hTf (by decide)
  -- the pointer
  have hT8 : sT.regs 8 = n - 1 - (k + 1) ∧
      ∀ hk' : k + 1 < n, sT.regs 14 = Q ⟨n - 1 - (k + 1), by omega⟩ := by
    rw [hTeq]
    by_cases hk1 : k + 1 < n
    · have h25 : sH.regs 25 = 0 := by rw [hH25, ite_eq_right (by omega)]
      have hH6 : sH.regs 6 = T := by rw [hHf 6 (by decide), hg₃.r6]
      have hH8 : sH.regs 8 = I := by rw [hHf 8 (by decide), s8]
      have hH14 : sH.regs 14 = P := by rw [hHf 14 (by decide), s14]
      have hH41 : sH.regs 41 = 1 + m + (n + n) + n * T := by rw [hHf 41 (by decide), hg₃.r41]
      have hadr : 1 + m + (n + n) + n * T + I * T + P < W := by omega
      have hval : sH.mem (1 + m + (n + n) + n * T + I * T + P) = Q ⟨n - 1 - (k + 1), by omega⟩ := by
        rw [hHm]
        simp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega), hm₃, hmem2 _ (by omega),
          hinv0 _ (Or.inr (by omega))]
        exact hback j0 ⟨n - 1 - (k + 1), by omega⟩ (by simp [j0, hI]; omega)
      have hQW : Q ⟨n - 1 - (k + 1), by omega⟩ < W := by
        have := hQ ⟨n - 1 - (k + 1), by omega⟩
        have := length_le_coverage h ⟨n - 1 - (k + 1), by omega⟩
        have : 2 ^ (rows ⟨n - 1 - (k + 1), by omega⟩).length ≤ T :=
          Nat.pow_le_pow_right (by norm_num) this
        omega
      have hY : (Stmt.ite 25 .skip backPtr).eval W rd sH = backPtr.eval W rd sH := by
        simp [Stmt.eval, h25]
      rw [hY]
      have hIT' : I * T < W := by omega
      have hbase : 1 + m + (n + n) + n * T + I * T < W := by omega
      refine ⟨?_, fun _ => ?_⟩
      · simp (disch := omega) [backPtr, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval,
          Nat.mod_eq_of_lt, hH6, hH8, hH14, hH41, hH1]
        omega
      · simp (disch := omega) [backPtr, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval,
          Nat.mod_eq_of_lt, hH6, hH8, hH14, hH41, hH1, hval]
    · have h25 : sH.regs 25 ≠ 0 := by rw [hH25, ite_eq_left (by omega)]; simp
      refine ⟨?_, fun hk' => absurd hk' hk1⟩
      simp only [Stmt.eval, h25, ite_false, writeWord_apply,
        ite_eq_right (show (8 : ℕ) ≠ 9 by decide)]
      rw [hHf 8 (by decide), s8]
      omega
  refine ⟨sT, 1 + (k₂ + (k₃ + backTail.steps W rd s₃)),
    Exec.seq hex₁ (Exec.seq hex₂ (Exec.seq hex₃ hexT)), by omega, ⟨?_, ?_, ?_⟩, hgT, hT8.1,
    hT9, hT8.2⟩
  · -- word `0` and the tables
    intro a ha
    rw [hTmem, hHm]
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hm₃]
    rcases ha with ha | ha
    · rw [hgr₂.2 a (Or.inl ha), hm₁, hinv0 a (Or.inl ha)]
    · rw [hmem2 a (by omega), hinv0 a (Or.inr ha)]
  · -- the group words
    intro r j hj hr
    have hrw : sT.mem (1 + r.val) = s₂.mem (1 + r.val) := by
      rw [hTmem, hHm]
      simp only
      rw [ite_eq_right (by have := r.isLt; omega), ite_eq_right (by have := r.isLt; omega), hm₃]
    rw [hrw, hgr₂.1 r, List.take_of_length_le le_rfl]
    by_cases hrI : r ∈ rows j0
    · rw [ite_eq_left hrI]
      have hbit : ((if P.testBit ((rows j0).idxOf r) then 1 else 0) ≠ 0) ↔
          r ∈ maskSet (rows j0) P := by
        rw [mem_maskSet]
        by_cases hb : P.testBit ((rows j0).idxOf r) = true <;> simp [hb, hrI]
      rw [hbit]
      have hrc : r ∈ coveringRows M j0 := ((h j0).2 r).mp hrI
      exact hcons.mem_iff' h hrc hr
    · rw [ite_eq_right hrI, hm₁]
      have hjI : j.val ≠ I := fun e => by
        have : j = j0 := Fin.ext e
        subst this
        exact hrI (((h j0).2 r).mpr hr)
      exact hinvg r j (by omega) hr
  · -- the haplotype words
    intro j hj
    have hmaj := majority_eq_cnt h hIn P
    by_cases hjI : j.val = I
    · have e57 : sT.mem (1 + m + I) = v57 := by
        rw [hTmem, hHm]
        simp only
        rw [ite_eq_right (show ¬(1 + m + I = 1 + m + I + n) by omega), ite_true]
      have e58 : sT.mem (1 + m + n + I) = v58 := by
        rw [hTmem, hHm]
        simp only
        rw [ite_eq_left (show 1 + m + n + I = 1 + m + I + n by omega)]
      have hjj : j = j0 := Fin.ext hjI
      subst hjj
      change (sT.mem (1 + m + I) != 0) = _ ∧ (sT.mem (1 + m + n + I) != 0) = _
      rw [e57, e58]
      refine ⟨?_, ?_⟩
      · rw [hv57, bne_ite_le, hmaj.2]
      · rw [hv58, bne_ite_le, hmaj.1]
    · have hold := hinvh j (by omega)
      rw [hTmem, hHm]
      simp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), hm₃,
        hmem2 _ (by omega), hmem2 _ (by omega)]
      exact hold

-- The bound on the steps of one backtracking iteration.
def backBound (t : ℕ) : ℕ := 24 * t + 28

theorem exec_back (h : IndexedCoverage M rows) (W : ℕ) (st : State) (memdp : ℕ → ℕ)
    (Q : Fin n → ℕ) (hn : 1 ≤ n) (hg : Globals st m n (coverage M))
    (h8 : st.regs 8 = n - 1) (h9 : st.regs 9 = n)
    (h14 : st.regs 14 = Q ⟨n - 1, by omega⟩)
    (hQ : ∀ j, Q j < 2 ^ (rows j).length) (hcons : Consistent rows Q)
    (hback : ∀ j j' : Fin n, j.val = j'.val + 1 →
      memdp (1 + m + (n + n) + n * 2 ^ coverage M + j.val * 2 ^ coverage M + Q j) = Q j')
    (hinv : BackInv M rows st.mem memdp Q n) (hW : WordOK W m n (coverage M)) :
    ∃ st' a, Exec W (inputValue M rows) (.loop 9 backBody) st st' a ∧
      a ≤ n * (backBound (coverage M) + 2) + 1 ∧ BackInv M rows st'.mem memdp Q 0 := by
  obtain ⟨st', a, hl, ha, hI⟩ := exec_loop_count W (inputValue M rows) (c := 9) (b := backBody)
    (fun k s => s.regs 8 = n - 1 - k ∧ (∀ hk : k < n, s.regs 14 = Q ⟨n - 1 - k, by omega⟩) ∧
      Globals s m n (coverage M) ∧ BackInv M rows s.mem memdp Q (n - k)) n
    (backBound (coverage M))
    (fun k hk s ⟨s8, s14, sg, sinv⟩ s9 => by
      obtain ⟨s', a, hex, ha, hinv', hg', r8, r9, r14⟩ := exec_backBody h W s memdp Q k hk sg s8
        s9 (s14 hk) hQ hcons hback sinv hW
      exact ⟨s', a, hex, ha, ⟨r8, r14, hg', hinv'⟩, r9⟩)
    (s := st) ⟨by rw [h8]; omega,
      fun _ => by rw [h14]; exact congrArg Q (Fin.ext (Nat.sub_zero _).symm),
      hg, by rw [Nat.sub_zero]; exact hinv⟩
    h9
  obtain ⟨-, -, -, hinv'⟩ := hI
  rw [Nat.sub_self] at hinv'
  exact ⟨st', a, hl, ha, hinv'⟩

end Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program
