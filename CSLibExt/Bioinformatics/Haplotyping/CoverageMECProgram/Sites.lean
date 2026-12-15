/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECKeys
public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECProgram.Input
public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECProgram.Setup
public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECProgram.Clear
public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECProgram.SlotMap
public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECProgram.Marginals
public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECProgram.Extend
public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECProgram.Site0
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# The dynamic program over the sites

The invariant of the cost and back-pointer tables after the sites `< i` (`DPInv`), and the
executions of `siteStep` and `sites` for a fragment matrix with sorted coverage lists.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program

open Cslib.Computability.Machines.MECWordRAM Cslib.Computability.Machines.MECWordRAM.Structured

variable {m n : ℕ} (M : FragmentMatrix m n) (rows : Fin n → List (Fin m))

-- A back pointer `P'` of the mask `P` of site `j`, at the previous site `j'`.
def BackOK (j' j : Fin n) (P P' : ℕ) : Prop :=
  P' < 2 ^ (rows j').length ∧ projKey rows j' j P' = restrKey rows j' j P ∧
    maskCost M rows j P = columnCost M j (maskSet (rows j) P) + maskCost M rows j' P'

-- The cost and back-pointer tables after the sites `< i`, with base `B`, back-pointer base `BB`
-- and stride `T`.
def DPInv (mem : ℕ → ℕ) (B BB T i : ℕ) : Prop :=
  ∀ j : Fin n, j.val < i → ∀ P < 2 ^ (rows j).length,
    mem (B + j.val * T + P) = maskCost M rows j P ∧
      ∀ j' : Fin n, j.val = j'.val + 1 → BackOK M rows j' j P (mem (BB + j.val * T + P))

variable {M rows}

theorem length_le_coverage (h : IndexedCoverage M rows) (j : Fin n) :
    (rows j).length ≤ coverage M := by
  rw [h.length_eq]
  exact card_coveringRows_le_coverage M j

theorem maskCost_le (h : IndexedCoverage M rows) (j : Fin n) (P : ℕ) :
    maskCost M rows j P ≤ n * coverage M := by
  unfold maskCost
  refine (mecPrefix_le_of_subset M j (h.maskSet_subset' j P)).trans ?_
  exact Nat.mul_le_mul_right _ (by have := j.isLt; omega)

theorem rows_inj (h : IndexedCoverage M rows) (j : Fin n) :
    ∀ a < (rows j).length, ∀ b < (rows j).length,
      inputValue M rows .row j a = inputValue M rows .row j b → a = b := by
  intro a ha b hb hab
  rw [input_row M rows j.isLt ha, input_row M rows j.isLt hb] at hab
  have := Fin.ext hab
  exact (h.nodup j).getElem_inj_iff.mp this

theorem mapPart_eq_slotPow (h : IndexedCoverage M rows) (j' j : Fin n) (s : ℕ)
    (hs : s < (rows j').length) :
    mapPart (inputValue M rows) j'.val j.val s (rows j).length = slotPow (rows j') (rows j) s := by
  unfold mapPart slotPow
  rw [List.getElem?_eq_getElem hs]
  dsimp only
  have hrow : ∀ s' (hs' : s' < (rows j).length),
      (inputValue M rows .row j.val s' = inputValue M rows .row j'.val s ↔
        (rows j)[s'] = (rows j')[s]) := by
    intro s' hs'
    rw [input_row M rows j.isLt hs', input_row M rows j'.isLt hs]
    exact ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
  by_cases hm : (rows j')[s] ∈ rows j
  · rw [ite_eq_left hm]
    have hi := List.idxOf_lt_length_iff.mpr hm
    rw [Finset.sum_eq_single (List.idxOf (rows j')[s] (rows j))]
    · rw [ite_eq_left ((hrow _ hi).mpr (List.getElem_idxOf hi))]
    · intro s' hs' hne
      rw [ite_eq_right]
      intro he
      have hs'' := Finset.mem_range.mp hs'
      have e := (hrow s' hs'').mp he
      apply hne
      rw [← e, (h.nodup j).idxOf_getElem s' hs'']
    · intro hn
      exact absurd (Finset.mem_range.mpr hi) hn
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun s' hs' => ?_
    rw [ite_eq_right]
    intro he
    have hs'' := Finset.mem_range.mp hs'
    exact hm ((hrow s' hs'').mp he ▸ List.getElem_mem hs'')

theorem shPart_eq_sharedBit (h : IndexedCoverage M rows) (j' j : Fin n) (s' : ℕ)
    (hs' : s' < (rows j).length) :
    shPart (inputValue M rows) j'.val j.val (rows j').length 0 s' =
      sharedBit (rows j) (rows j') s' := by
  unfold shPart sharedBit
  rw [List.getElem?_eq_getElem hs']
  dsimp only
  congr 1
  apply propext
  constructor
  · rintro (⟨t, ht, he⟩ | ⟨h0, -⟩)
    · rw [input_row M rows j'.isLt ht, input_row M rows j.isLt hs'] at he
      rw [← Fin.ext he]
      exact List.getElem_mem ht
    · omega
  · intro hm
    have hi := List.idxOf_lt_length_iff.mpr hm
    left
    refine ⟨_, hi, ?_⟩
    rw [input_row M rows j'.isLt hi, input_row M rows j.isLt hs', List.getElem_idxOf hi]

-- The registers `siteStep` may change.
def siteRegs : List ℕ :=
  [10, 11, 12, 13, 44, 45, 46, 59, 16, 17, 30] ++ slotRegs ++ margRegs ++ extRegs

-- The word range is large enough for the addresses and values of the program.
structure WordOK (W m n t : ℕ) : Prop where
  addr : 3 * (1 + m + (n + n)) + 4 * (n * 2 ^ t) + 8 * 2 ^ t + 8 * t + 8 < W
  val : n * t + 4 * t + 4 < W
  sum : t * 2 ^ t + 2 ^ t < W

theorem exec_siteStep (h : IndexedCoverage M rows) (W : ℕ) (st : State) (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i < n) (hg : Globals st m n (coverage M)) (h8 : st.regs 8 = i)
    (hdp : DPInv M rows st.mem (1 + m + (n + n)) (1 + m + (n + n) + n * 2 ^ coverage M)
      (2 ^ coverage M) i)
    (hW : WordOK W m n (coverage M)) :
    ∃ st' k, Exec W (inputValue M rows) siteStep st st' k ∧
      k ≤ 2 ^ coverage M * (38 * coverage M + 71) + 15 * (coverage M * coverage M) +
        29 * coverage M + 40 ∧
      DPInv M rows st'.mem (1 + m + (n + n)) (1 + m + (n + n) + n * 2 ^ coverage M)
        (2 ^ coverage M) (i + 1) ∧
      (∀ a < 1 + m + (n + n), st'.mem a = st.mem a) ∧
      Globals st' m n (coverage M) ∧ Frame st st' siteRegs := by
  obtain ⟨hW1, hW2, hW3⟩ := hW
  set rd := inputValue M rows with hrd
  set t := coverage M with ht
  set T := 2 ^ t with hT
  set B := 1 + m + (n + n) with hB
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have htT : t < T := Nat.lt_two_pow_self
  have hip : i - 1 < n := by omega
  set jp : Fin n := ⟨i - 1, hip⟩ with hjp
  set jc : Fin n := ⟨i, hin⟩ with hjc
  have hjpc : jc.val = jp.val + 1 := by simp [jp, jc]; omega
  set dp := (rows jp).length with hdp_def
  set d := (rows jc).length with hd_def
  have hdpt : dp ≤ t := length_le_coverage h jp
  have hdt : d ≤ t := length_le_coverage h jc
  have hpd : 2 ^ d ≤ T := Nat.pow_le_pow_right (by norm_num) hdt
  have hpdp : 2 ^ dp ≤ T := Nat.pow_le_pow_right (by norm_num) hdpt
  have hiT : i * T + T ≤ n * T := by
    have := Nat.mul_le_mul_right T (show i + 1 ≤ n by omega)
    rwa [Nat.succ_mul] at this
  have hiT' : T ≤ i * T := by
    have := Nat.mul_le_mul_right T hi1
    rwa [Nat.one_mul] at this
  have hi1T : (i - 1) * T + T = i * T := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hi1]
  have hdepth : ∀ j (hj : j < n), rd .depth j 0 = (rows ⟨j, hj⟩).length :=
    fun j hj => input_depth M rows hj 0
  have hrow : ∀ j k, rd .row j k < W := fun j k =>
    lt_of_le_of_lt (input_row_le M rows j k) (by omega)
  have hall : ∀ j k, rd .allele j k ≤ 2 := fun j k => input_allele_le M rows j k
  -- the layout
  set BB := B + n * T with hBB
  set MEB := BB + n * T with hMEB
  set ARGB := MEB + T with hARGB
  set MAPB := ARGB + T with hMAPB
  set SHB := MAPB + T with hSHB
  -- step 1: the depths of the two sites
  set s₁ := (seqs [subR 44 8 1, .input 11 .depth 44 0, .input 10 .depth 8 0]).eval W rd st
    with hs₁
  have hex₁ := exec_eval W rd (seqs [subR 44 8 1, .input 11 .depth 44 0, .input 10 .depth 8 0])
    (loopFree_seqs _ (by simp [Stmt.LoopFree])) st
  have hk₁ : (seqs [subR 44 8 1, .input 11 .depth 44 0, .input 10 .depth 8 0]).steps W rd st = 3
    := by simp [seqs, Stmt.steps]
  have hreg₁ : ∀ r, s₁.regs r = if r = 10 then d else if r = 11 then dp
      else if r = 44 then i - 1 else st.regs r := by
    intro r
    simp only [hs₁, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h8, hg.r1, hg.r0,
      Nat.mod_eq_of_lt (show i - 1 < W by omega)]
    rw [hdepth (i - 1) hip, hdepth i hin]
    simp only [Nat.mod_eq_of_lt (show dp < W by omega), Nat.mod_eq_of_lt (show d < W by omega)]
    split_ifs <;> simp_all
  have hm₁ : s₁.mem = st.mem := by simp [hs₁, seqs, Stmt.eval]
  have g₁ : ∀ r, r ∉ [10, 11, 44] → s₁.regs r = st.regs r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hreg₁, ite_eq_right hr.1, ite_eq_right hr.2.1, ite_eq_right hr.2.2]
  -- the powers of two
  obtain ⟨s₂, k₂, hex₂, hk₂, hm₂, r13, hf₂⟩ := exec_pow2 W rd 13 11 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s₁ (by rw [g₁ 0 (by decide), hg.r0])
    (by rw [g₁ 1 (by decide), hg.r1]) (by rw [g₁ 2 (by decide), hg.r2])
    (by rw [hreg₁]; simp; omega)
  have g₂ : ∀ r, r ∉ [13, 59] → s₂.regs r = s₁.regs r := hf₂
  have s1_11 : s₁.regs 11 = dp := by rw [hreg₁]; simp
  rw [s1_11] at r13 hk₂
  obtain ⟨s₃, k₃, hex₃, hk₃, hm₃, r12, hf₃⟩ := exec_pow2 W rd 12 10 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s₂
    (by rw [g₂ 0 (by decide), g₁ 0 (by decide), hg.r0])
    (by rw [g₂ 1 (by decide), g₁ 1 (by decide), hg.r1])
    (by rw [g₂ 2 (by decide), g₁ 2 (by decide), hg.r2])
    (by rw [g₂ 10 (by decide), hreg₁]; simp; omega)
  have g₃ : ∀ r, r ∉ [12, 59] → s₃.regs r = s₂.regs r := hf₃
  have s2_10 : s₂.regs 10 = d := by rw [g₂ 10 (by decide), hreg₁]; simp
  rw [s2_10] at r12 hk₃
  have g₁₂₃ : ∀ r, r ∉ [10, 11, 12, 13, 44, 59] → s₃.regs r = st.regs r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g₃ r (by simp [hr]), g₂ r (by simp [hr]), g₁ r (by simp [hr])]
  -- the table offsets
  set s₄ := (seqs [mulR 45 8 6, subR 46 45 6]).eval W rd s₃ with hs₄
  have hex₄ := exec_eval W rd (seqs [mulR 45 8 6, subR 46 45 6])
    (loopFree_seqs _ (by simp [Stmt.LoopFree])) s₃
  have hk₄ : (seqs [mulR 45 8 6, subR 46 45 6]).steps W rd s₃ = 2 := by
    simp [seqs, Stmt.steps]
  have s3_8 : s₃.regs 8 = i := by rw [g₁₂₃ 8 (by decide), h8]
  have s3_6 : s₃.regs 6 = T := by rw [g₁₂₃ 6 (by decide), hg.r6]
  have r45 : s₄.regs 45 = i * T := by
    simp [hs₄, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, s3_8, s3_6,
      Nat.mod_eq_of_lt (show i * T < W by omega)]
  have r46 : s₄.regs 46 = (i - 1) * T := by
    simp only [hs₄, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, s3_8, s3_6,
      Nat.mod_eq_of_lt (show i * T < W by omega), ite_true,
      show (6 : ℕ) ≠ 45 by decide, ite_false]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hm₄ : s₄.mem = st.mem := by simp [hs₄, seqs, Stmt.eval, hm₃, hm₂, hm₁]
  have g₄ : ∀ r, r ∉ [10, 11, 12, 13, 44, 45, 46, 59] → s₄.regs r = st.regs r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [hs₄, seqs, Stmt.eval, writeWord_apply, ite_eq_right hr.2.2.2.2.2.1,
      ite_eq_right hr.2.2.2.2.2.2.1]
    exact g₁₂₃ r (by simp [hr])
  have e₄ : ∀ r, r ∉ [45, 46] → s₄.regs r = s₃.regs r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [hs₄, seqs, Stmt.eval, writeWord_apply, hr]
  have s4_10 : s₄.regs 10 = d := by
    rw [e₄ 10 (by decide), g₃ 10 (by decide), s2_10]
  have s4_11 : s₄.regs 11 = dp := by
    rw [e₄ 11 (by decide), g₃ 11 (by decide), g₂ 11 (by decide), s1_11]
  have s4_12 : s₄.regs 12 = 2 ^ d := by rw [e₄ 12 (by decide), r12]
  have s4_13 : s₄.regs 13 = 2 ^ dp := by rw [e₄ 13 (by decide), g₃ 13 (by decide), r13]
  have s4_44 : s₄.regs 44 = i - 1 := by
    rw [e₄ 44 (by decide), g₃ 44 (by decide), g₂ 44 (by decide), hreg₁]
    simp
  have s4_8 : s₄.regs 8 = i := by rw [g₄ 8 (by decide), h8]
  have hg₄ : Globals s₄ m n t := hg.of_frame g₄ (by decide)
  -- clearing the slot map and the shared slots
  obtain ⟨s₅, k₅, hex₅, hk₅, hm₅, hf₅⟩ := exec_clear W rd 39 11 (by decide) (by decide)
    (by decide) s₄ MAPB dp hg₄.r0 hg₄.r1 hg₄.r39 s4_11 (by omega)
  have g₅ : ∀ r, r ∉ [16, 17, 30] → s₅.regs r = s₄.regs r := hf₅
  have hg₅ : Globals s₅ m n t := hg₄.of_frame g₅ (by decide)
  obtain ⟨s₆, k₆, hex₆, hk₆, hm₆, hf₆⟩ := exec_clear W rd 40 10 (by decide) (by decide)
    (by decide) s₅ SHB d hg₅.r0 hg₅.r1 hg₅.r40 (by rw [g₅ 10 (by decide), s4_10]) (by omega)
  have g₆ : ∀ r, r ∉ [16, 17, 30] → s₆.regs r = s₄.regs r := fun r hr =>
    (hf₆ r hr).trans (g₅ r hr)
  have hg₆ : Globals s₆ m n t := hg₄.of_frame g₆ (by decide)
  -- the slot map
  obtain ⟨s₇, k₇, hex₇, hk₇, hm₇, hf₇⟩ := exec_slotMap W rd s₆ s₆.mem (i - 1) i MAPB SHB d dp
    (by omega)
    (fun t' ht' => by rw [hm₆, ite_eq_right (by omega), hm₅, ite_eq_left ⟨by omega, by omega⟩])
    (fun t' ht' => by rw [hm₆, ite_eq_left ⟨by omega, by omega⟩]) rfl
    (rows_inj h jc) hg₆.r0 hg₆.r1 hg₆.r2 (by rw [g₆ 8 (by decide), s4_8])
    (by rw [g₆ 10 (by decide), s4_10]) (by rw [g₆ 11 (by decide), s4_11])
    (by rw [g₆ 44 (by decide), s4_44]) hg₆.r39 hg₆.r40 hrow (by omega)
  have g₇ : ∀ r, r ∉ slotRegs → s₇.regs r = s₆.regs r := hf₇
  have hg₇ : Globals s₇ m n t := hg₆.of_frame g₇ (by decide)
  have g₄₇ : ∀ r, r ∉ slotRegs → r ∉ [16, 17, 30] → s₇.regs r = s₄.regs r := fun r h1 h2 =>
    (g₇ r h1).trans (g₆ r h2)
  -- clearing the marginal minima
  obtain ⟨s₈, k₈, hex₈, hk₈, hm₈, hf₈⟩ := exec_clear W rd 37 12 (by decide) (by decide)
    (by decide) s₇ MEB (2 ^ d) hg₇.r0 hg₇.r1 hg₇.r37
    (by rw [g₄₇ 12 (by decide) (by decide), s4_12]) (by omega)
  have g₈ : ∀ r, r ∉ [16, 17, 30] → s₈.regs r = s₇.regs r := hf₈
  have hg₈ : Globals s₈ m n t := hg₇.of_frame g₈ (by decide)
  have g₄₈ : ∀ r, r ∉ slotRegs → r ∉ [16, 17, 30] → s₈.regs r = s₄.regs r := fun r h1 h2 =>
    (g₈ r h2).trans (g₄₇ r h1 h2)
  -- reading memory below the scratch tables
  have hlow8 : ∀ a, a < MEB → s₈.mem a = st.mem a := by
    intro a ha
    rw [hm₈, ite_eq_right (by omega), hm₇]
    unfold outerMem
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hm₆, ite_eq_right (by omega), hm₅, ite_eq_right (by omega),
      hm₄]
  have hmap8 : ∀ s < dp, s₈.mem (MAPB + s) = mapPart rd (i - 1) i s d := by
    intro s hs
    rw [hm₈, ite_eq_right (by omega), hm₇]
    unfold outerMem
    rw [ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  have hsh8 : ∀ s < d, s₈.mem (SHB + s) = shPart rd (i - 1) i dp 0 s := by
    intro s hs
    rw [hm₈, ite_eq_right (by omega), hm₇]
    unfold outerMem
    rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  -- the keys
  have hf_eq : ∀ s < dp, mapPart rd (i - 1) i s d = slotPow (rows jp) (rows jc) s :=
    fun s hs => mapPart_eq_slotPow h jp jc s hs
  have hkey_eq : ∀ P, selSum (fun s => mapPart rd (i - 1) i s d) P dp = projKey rows jp jc P := by
    intro P
    rw [projKey, ← sum_slotPow (h.nodup jp) (h.nodup jc) P, selSum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hf_eq s (Finset.mem_range.mp hs)]
  have hfsum : ∑ s ∈ Finset.range dp, mapPart rd (i - 1) i s d < W := by
    calc ∑ s ∈ Finset.range dp, mapPart rd (i - 1) i s d ≤ ∑ s ∈ Finset.range dp, 2 ^ d :=
          Finset.sum_le_sum fun s hs => (mapPart_lt rd (i - 1) i s d).le
      _ = dp * 2 ^ d := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ t * T := Nat.mul_le_mul hdpt hpd
      _ < W := by omega
  -- the marginal minima
  obtain ⟨s₉, k₉, hex₉, hk₉, hinv₉, hout₉, hf₉⟩ := exec_marginals W rd s₈ s₈.mem B ((i - 1) * T)
    MEB ARGB MAPB (2 ^ d) dp (2 ^ dp) (fun s => mapPart rd (i - 1) i s d)
    (maskCost M rows jp) (by omega) (by omega) (by omega)
    (fun P hP => by rw [hkey_eq]; exact setMask_lt _ _) rfl
    (fun q hq => by rw [hm₈, ite_eq_left ⟨by omega, by omega⟩]) hmap8
    (fun P hP => by
      rw [hlow8 _ (by omega)]
      have := (hdp jp (by simp [jp]; omega) P hP).1
      simpa [jp, Nat.add_assoc] using this)
    hg₈.r0 hg₈.r1 hg₈.r2 hg₈.r7 (by rw [g₄₈ 11 (by decide) (by decide), s4_11])
    (by rw [g₄₈ 13 (by decide) (by decide), s4_13]) hg₈.r37 hg₈.r38 hg₈.r39
    (by rw [g₄₈ 46 (by decide) (by decide), r46]) hfsum
    (fun P _ => by have := maskCost_le h jp P; omega) (by omega)
  have g₉ : ∀ r, r ∉ margRegs → s₉.regs r = s₈.regs r := hf₉
  have hg₉ : Globals s₉ m n t := hg₈.of_frame g₉ (by decide)
  -- every restriction key is set
  have hset : ∀ P < 2 ^ d, ∃ P0 < 2 ^ dp, projKey rows jp jc P0 = restrKey rows jp jc P ∧
      s₉.mem (MEB + restrKey rows jp jc P) = maskCost M rows jp P0 + 1 ∧
      s₉.mem (ARGB + restrKey rows jp jc P) = P0 ∧
      maskCost M rows jp P0 = marginal M jp jc (maskSet (rows jc) P ∩ coveringRows M jp) := by
    intro P hP
    obtain ⟨Ps, hPs, hks, hvs⟩ := exists_maskCost_eq_marginal h (i := jp) (j := jc) P
      Finset.inter_subset_right
    have hq : restrKey rows jp jc P < 2 ^ d := setMask_lt _ _
    rcases hinv₉ _ hq with ⟨-, hnone⟩ | ⟨P0, hP0, hk0, hme, harg, hmin⟩
    · exact absurd (by rw [hkey_eq]; exact hks) (hnone Ps hPs)
    · refine ⟨P0, hP0, by rw [← hkey_eq]; exact hk0, hme, harg, le_antisymm ?_ ?_⟩
      · rw [← hvs]
        exact hmin Ps hPs (by rw [hkey_eq]; exact hks)
      · exact marginal_le_maskCost h (by rw [← hkey_eq]; exact hk0)
  -- the shared slots
  have hg_eq : ∀ P, selPow (fun s => shPart rd (i - 1) i dp 0 s) P d = restrKey rows jp jc P := by
    intro P
    rw [restrKey, ← sum_sharedBit (h.nodup jc) P, selPow]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [shPart_eq_sharedBit h jp jc s (Finset.mem_range.mp hs)]
  -- the extension
  obtain ⟨s₁₀, k₁₀, hex₁₀, hk₁₀, hm₁₀, hf₁₀⟩ := exec_extend W rd s₉ s₉.mem i d (2 ^ d) B (i * T)
    BB MEB ARGB SHB (fun s => shPart rd (i - 1) i dp 0 s) rfl rfl (by omega) (by omega)
    (by omega) (by omega)
    (fun s hs => by rw [hout₉ _ (Or.inr (Or.inl (by omega))), hsh8 s hs])
    (fun s => by unfold shPart; split_ifs <;> simp)
    hg₉.r0 hg₉.r1 hg₉.r2 hg₉.r7
    (by rw [g₉ 8 (by decide), g₄₈ 8 (by decide) (by decide), s4_8])
    (by rw [g₉ 10 (by decide), g₄₈ 10 (by decide) (by decide), s4_10])
    (by rw [g₉ 12 (by decide), g₄₈ 12 (by decide) (by decide), s4_12]) hg₉.r37 hg₉.r38 hg₉.r40
    hg₉.r41 (by rw [g₉ 45 (by decide), g₄₈ 45 (by decide) (by decide), r45]) (hall i)
    (fun P hP => by
      obtain ⟨P0, hP0, -, hme, -, -⟩ := hset P hP
      rw [hg_eq, hme]
      have := maskCost_le h jp P0
      omega)
    (fun P hP => by
      obtain ⟨P0, hP0, -, -, harg, -⟩ := hset P hP
      rw [hg_eq, harg]
      omega)
    (fun P hP => by
      obtain ⟨P0, hP0, -, hme, -, -⟩ := hset P hP
      rw [hg_eq, hme, Nat.add_sub_cancel]
      have := maskCost_le h jp P0
      have := cc_le rd i P d
      omega)
    (by omega)
  have g₁₀ : ∀ r, r ∉ extRegs → s₁₀.regs r = s₉.regs r := hf₁₀
  have hg₁₀ : Globals s₁₀ m n t := hg₉.of_frame g₁₀ (by decide)
  -- the result
  refine ⟨s₁₀, 3 + (k₂ + (k₃ + (2 + (k₅ + (k₆ + (k₇ + (k₈ + (k₉ + k₁₀)))))))),
    Exec.seq (hk₁ ▸ hex₁) (Exec.seq hex₂ (Exec.seq hex₃ (Exec.seq (hk₄ ▸ hex₄)
      (Exec.seq hex₅ (Exec.seq hex₆ (Exec.seq hex₇ (Exec.seq hex₈ (Exec.seq hex₉ hex₁₀)))))))),
    ?_, ?_, ?_, hg₁₀, ?_⟩
  · -- the step count
    have b1 : dp * (15 * d + 9) ≤ 15 * (t * t) + 9 * t :=
      calc dp * (15 * d + 9) ≤ t * (15 * t + 9) := Nat.mul_le_mul hdpt (by omega)
        _ = 15 * (t * t) + 9 * t := by ring
    have b2 : 2 ^ dp * (11 * dp + 23) ≤ T * (11 * t + 23) := Nat.mul_le_mul hpdp (by omega)
    have b3 : 2 ^ d * (27 * d + 42) ≤ T * (27 * t + 42) := Nat.mul_le_mul hpd (by omega)
    have b4 : T * (11 * t + 23) + T * (27 * t + 42) + 6 * T ≤ T * (38 * t + 71) := by ring_nf; omega
    omega
  · -- the tables
    intro j hj P hP
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · -- an earlier site: unchanged
      have hjT : j.val * T + T ≤ i * T := by
        have := Nat.mul_le_mul_right T (show j.val + 1 ≤ i by omega)
        rwa [Nat.succ_mul] at this
      have hPT : P < T := lt_of_lt_of_le hP
        (Nat.pow_le_pow_right (by norm_num) (length_le_coverage h j))
      have hlow10 : ∀ a, (a < B + i * T ∨ (BB ≤ a ∧ a < BB + i * T)) →
          s₁₀.mem a = st.mem a := by
        intro a ha
        rw [hm₁₀]
        unfold extMem
        rw [ite_eq_right (by omega), ite_eq_right (by omega), hout₉ _ (Or.inl (by omega)),
          hlow8 _ (by omega)]
      obtain ⟨h1, h2⟩ := hdp j hj P hP
      refine ⟨by rw [hlow10 _ (Or.inl (by omega)), h1], fun j' hj' => ?_⟩
      rw [hlow10 _ (Or.inr ⟨by omega, by omega⟩)]
      exact h2 j' hj'
    · -- the new site
      have hjc' : j = jc := Fin.ext hj
      subst hjc'
      obtain ⟨P0, hP0, hk0, hme, harg, hmarg⟩ := hset P hP
      have hcc : cc rd i P d = columnCost M jc (maskSet (rows jc) P) :=
        (columnCost_eq_cnt h hin P).symm
      have hval : maskCost M rows jc P = columnCost M jc (maskSet (rows jc) P) +
          maskCost M rows jp P0 := by
        rw [maskCost_succ h hjpc P, hmarg]
      refine ⟨?_, fun j' hj' => ?_⟩
      · rw [hm₁₀]
        unfold extMem
        rw [ite_eq_left ⟨by simp [jc], by simp [jc]; omega⟩]
        simp only [jc, Nat.add_sub_cancel_left]
        rw [hg_eq, hme, Nat.add_sub_cancel, hcc, hval]
      · have hj'p : j' = jp := Fin.ext (by simp [jc, jp] at hj' ⊢; omega)
        subst hj'p
        refine ⟨?_, ?_, ?_⟩ <;> rw [hm₁₀] <;> unfold extMem <;>
          rw [ite_eq_right (by simp [jc]; omega), ite_eq_left ⟨by simp [jc], by simp [jc]; omega⟩] <;>
          simp only [jc, show BB + i * T + P - (BB + i * T) = P by omega] <;> rw [hg_eq, harg]
        · exact hP0
        · exact hk0
        · exact hval
  · intro a ha
    rw [hm₁₀]
    unfold extMem
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hout₉ _ (Or.inl (by omega)), hlow8 _ (by omega)]
  · intro r hr
    simp only [siteRegs, List.mem_append, not_or] at hr
    obtain ⟨⟨⟨hr1, hr2⟩, hr3⟩, hr4⟩ := hr
    rw [g₁₀ r hr4, g₉ r hr3, g₄₈ r hr2 (fun h' => hr1 (by simp at h' ⊢; omega)),
      g₄ r (fun h' => hr1 (by simp at h' ⊢; omega))]

-- The bound on the steps of one `siteStep`.
def siteBound (t : ℕ) : ℕ := 2 ^ t * (38 * t + 71) + 15 * (t * t) + 29 * t + 40

theorem exec_sites (h : IndexedCoverage M rows) (W : ℕ) (st : State) (hn : 1 ≤ n)
    (hg : Globals st m n (coverage M))
    (hdp : DPInv M rows st.mem (1 + m + (n + n)) (1 + m + (n + n) + n * 2 ^ coverage M)
      (2 ^ coverage M) 1)
    (hW : WordOK W m n (coverage M)) :
    ∃ st' k, Exec W (inputValue M rows) sites st st' k ∧
      k ≤ (n - 1) * (siteBound (coverage M) + 4) + 3 ∧
      DPInv M rows st'.mem (1 + m + (n + n)) (1 + m + (n + n) + n * 2 ^ coverage M)
        (2 ^ coverage M) n ∧
      (∀ a < 1 + m + (n + n), st'.mem a = st.mem a) ∧ Globals st' m n (coverage M) := by
  set rd := inputValue M rows with hrd
  have hW1 := hW.addr
  have hinit := exec_eval W rd (seqs [.lit 8 1, subR 9 4 1])
    (loopFree_seqs _ (by simp [Stmt.LoopFree])) st
  set s₁ := (seqs [.lit 8 1, subR 9 4 1]).eval W rd st with hs₁
  have hk₁ : (seqs [.lit 8 1, subR 9 4 1]).steps W rd st = 2 := by simp [seqs, Stmt.steps]
  have hreg : ∀ r, s₁.regs r = if r = 9 then n - 1 else if r = 8 then 1 else st.regs r := by
    intro r
    simp only [hs₁, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, hg.r4, hg.r1,
      Nat.mod_eq_of_lt (show 1 < W by omega), Nat.mod_eq_of_lt (show n - 1 < W by omega)]
    split_ifs <;> simp_all
  have hm₁ : s₁.mem = st.mem := by simp [hs₁, seqs, Stmt.eval]
  have hg₁ : Globals s₁ m n (coverage M) := hg.of_frame (L := [8, 9]) (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hreg]
    simp [hr]) (by decide)
  obtain ⟨s₂, k₂, hl, hk₂, hI⟩ := exec_loop_count W rd (c := 9)
    (b := .seq siteStep (seqs [addR 8 8 1, subR 9 9 1]))
    (fun j sj => sj.regs 8 = j + 1 ∧
      DPInv M rows sj.mem (1 + m + (n + n)) (1 + m + (n + n) + n * 2 ^ coverage M)
        (2 ^ coverage M) (j + 1) ∧
      (∀ a < 1 + m + (n + n), sj.mem a = st.mem a) ∧ Globals sj m n (coverage M))
    (n - 1) (siteBound (coverage M) + 2)
    (fun j hj sj ⟨h8, hdj, hlow, hgj⟩ hc => by
      obtain ⟨sa, ka, hea, hka, hda, hla, hga, hfa⟩ := exec_siteStep h W sj (j + 1) (by omega)
        (by omega) hgj h8 hdj hW
      have ea : ∀ r, r ∉ siteRegs → sa.regs r = sj.regs r := hfa
      set sb := (seqs [addR 8 8 1, subR 9 9 1]).eval W rd sa with hsb
      have a8 : sa.regs 8 = j + 1 := by rw [ea 8 (by decide), h8]
      have a9 : sa.regs 9 = n - 1 - j := by rw [ea 9 (by decide), hc]
      refine ⟨sb, ka + 2, Exec.seq hea ((show (seqs [addR 8 8 1, subR 9 9 1]).steps W rd sa = 2
          by simp [seqs, Stmt.steps]) ▸ exec_eval W rd _
            (loopFree_seqs _ (by simp [Stmt.LoopFree])) sa),
        by unfold siteBound at hka ⊢; omega, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [hsb, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, a8, hga.r1,
          Nat.mod_eq_of_lt (show j + 1 + 1 < W by omega)]
      · have : sb.mem = sa.mem := by simp [hsb, seqs, Stmt.eval]
        rw [this]
        exact hda
      · intro a ha
        have : sb.mem = sa.mem := by simp [hsb, seqs, Stmt.eval]
        rw [this, hla a ha, hlow a ha]
      · exact hga.of_frame (L := [8, 9]) (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp [hsb, seqs, Stmt.eval, writeWord_apply, hr]) (by decide)
      · simp only [hsb, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, a9, hga.r1]
        simp only [show (9 : ℕ) ≠ 8 by decide, ite_false, ite_true]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega)
    (s := s₁) ⟨by rw [hreg]; simp, by rw [hm₁]; exact hdp, fun a _ => by rw [hm₁], hg₁⟩
    (by rw [hreg]; simp)
  obtain ⟨-, hd₂, hl₂, hg₂⟩ := hI
  refine ⟨s₂, 2 + k₂, Exec.seq (hk₁ ▸ hinit) hl, by omega, ?_, hl₂, hg₂⟩
  have e : n - 1 + 1 = n := by omega
  rw [e] at hd₂
  exact hd₂

end Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program
