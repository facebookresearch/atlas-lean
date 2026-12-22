/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECProgram.Finish
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# A coverage-parameterized dynamic program for minimum error correction

The coverage recurrence for `mecPrefix`, and a word-RAM program that runs the dynamic program of
Deng, Cui and Wang over bit masks of the sorted coverage lists, recovers an optimal grouping and
haplotypes by backtracking, and halts within `O((n + 1) 2 ^ t (t + 1))` steps.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program

open Cslib.Computability.Machines.MECWordRAM Cslib.Computability.Machines.MECWordRAM.Structured

variable {m n : ℕ} {M : FragmentMatrix m n} {rows : Fin n → List (Fin m)}

theorem coverage_le_rowCount (M : FragmentMatrix m n) : coverage M ≤ m :=
  Finset.sup_le fun j _ => (Finset.card_le_univ _).trans (by simp)

theorem maxDep_eq (h : IndexedCoverage M rows) : maxDep (inputValue M rows) n = coverage M := by
  unfold maxDep coverage
  apply le_antisymm
  · refine Finset.sup_le fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [input_depth M rows hj']
    exact (length_le_coverage h ⟨j, hj'⟩).trans le_rfl
  · refine Finset.sup_le fun j _ => ?_
    rw [← h.length_eq j]
    have := Finset.le_sup (f := fun j' => inputValue M rows .depth j' 0)
      (Finset.mem_range.mpr j.isLt)
    simpa [input_depth M rows j.isLt] using this

theorem depth_le_coverage (h : IndexedCoverage M rows) (j : ℕ) :
    inputValue M rows .depth j 0 ≤ coverage M := by
  by_cases hj : j < n
  · rw [input_depth M rows hj]
    exact length_le_coverage h _
  · simp [inputValue, hj]

theorem wordOK_of_wordBits (m n t : ℕ) (htm : t ≤ m) :
    WordOK (2 ^ wordBits m n t 1024) m n t := by
  set T := 2 ^ t with hT
  set a := 2 ^ Nat.log2 (m + 1) with ha
  set b := 2 ^ Nat.log2 (n + 1) with hb
  have ha2 : m + 1 < 2 * a := by
    have := Nat.lt_log2_self (n := m + 1)
    rw [pow_succ] at this
    omega
  have hb2 : n + 1 < 2 * b := by
    have := Nat.lt_log2_self (n := n + 1)
    rw [pow_succ] at this
    omega
  have hW : 2 ^ wordBits m n t 1024 = T * a * b * 2 ^ 1024 := by
    unfold wordBits
    rw [pow_add, pow_add, pow_add]
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have htT : t < T := Nat.lt_two_pow_self
  set K := T * ((m + 1) * (n + 1)) with hK
  have hab : (m + 1) * (n + 1) ≤ 4 * (a * b) := by
    calc (m + 1) * (n + 1) ≤ (2 * a) * (2 * b) := Nat.mul_le_mul ha2.le hb2.le
      _ = 4 * (a * b) := by ring
  have hWK : 64 * K ≤ 2 ^ wordBits m n t 1024 := by
    rw [hW]
    have h8 : ∀ e, 8 ≤ e → (2 : ℕ) ^ 8 ≤ 2 ^ e := fun e he => Nat.pow_le_pow_right (by norm_num) he
    calc 64 * K = 64 * (T * ((m + 1) * (n + 1))) := rfl
      _ ≤ 64 * (T * (4 * (a * b))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hab)
      _ = T * a * b * 2 ^ 8 := by ring
      _ ≤ T * a * b * 2 ^ 1024 := Nat.mul_le_mul_left _ (h8 1024 (by norm_num))
  have hmn : (m + 1) * (n + 1) ≤ K := Nat.le_mul_of_pos_left _ hT1
  have hm1 : m + 1 ≤ (m + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hn1 : n + 1 ≤ (m + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hTK : T ≤ K := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  have hnT : n * T ≤ K := by
    calc n * T ≤ ((m + 1) * (n + 1)) * T := Nat.mul_le_mul_right _ (by omega)
      _ = K := by rw [hK, Nat.mul_comm]
  have hnt : n * t ≤ K := (Nat.mul_le_mul_left n htT.le).trans hnT
  have htT' : t * T + T ≤ K := by
    calc t * T + T = (t + 1) * T := by ring
      _ ≤ ((m + 1) * (n + 1)) * T := Nat.mul_le_mul_right _ (by omega)
      _ = K := by rw [hK, Nat.mul_comm]
  refine ⟨?_, ?_, ?_⟩ <;> (try rw [← hT]) <;> omega

theorem dpInv_one (h : IndexedCoverage M rows) (hn : 1 ≤ n) (mem : ℕ → ℕ) (B BB T : ℕ)
    (hmem : ∀ P < 2 ^ (rows ⟨0, by omega⟩).length,
      mem (B + P) = cc (inputValue M rows) 0 P (rows ⟨0, by omega⟩).length) :
    DPInv M rows mem B BB T 1 := by
  intro j hj P hP
  obtain ⟨jv, hjlt⟩ := j
  obtain rfl : jv = 0 := by simp at hj; omega
  refine ⟨?_, fun j' hj' => absurd hj' (by simp only; omega)⟩
  change mem (B + 0 * T + P) = _
  rw [Nat.zero_mul, Nat.add_zero, hmem P hP, maskCost_first h rfl,
    columnCost_eq_cnt h (by omega) P]
  rfl

theorem main_bound (n t d0 k₀ k₁ k₂ k₃ : ℕ) (hd0 : d0 ≤ t)
    (h0 : k₀ ≤ 9 * n + 4 * t + 24)
    (h1 : k₁ ≤ 2 ^ d0 * (15 * d0 + 23) + 4 * d0 + 9)
    (h2 : k₂ ≤ (n - 1) * (siteBound t + 4) + 3)
    (h3 : k₃ ≤ finishBound n t) :
    k₀ + (k₁ + (k₂ + k₃) + 2) + 1 ≤ 300 * ((n + 1) * 2 ^ t * (t + 1)) := by
  set T := 2 ^ t with hT
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have htT : t < T := Nat.lt_two_pow_self
  set G := T * (t + 1) with hG
  have hG1 : t + 1 ≤ G := Nat.le_mul_of_pos_left _ hT1
  have hGT : T ≤ G := Nat.le_mul_of_pos_right _ (by omega)
  have hF : (n + 1) * T * (t + 1) = n * G + G := by rw [hG]; ring
  have hnG : n ≤ n * G := Nat.le_mul_of_pos_right _ (by omega)
  have hs0 : 2 ^ d0 * (15 * d0 + 23) ≤ 23 * G := by
    calc 2 ^ d0 * (15 * d0 + 23) ≤ T * (23 * (t + 1)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hd0) (by omega)
      _ = 23 * G := by rw [hG]; ring
  have hsb : siteBound t + 4 ≤ 130 * G := by
    unfold siteBound
    rw [← hT]
    have e1 : T * (39 * t + 69) ≤ 69 * G := by
      calc T * (39 * t + 69) ≤ T * (69 * (t + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 69 * G := by rw [hG]; ring
    have e2 : t * t ≤ G := by
      calc t * t ≤ T * (t + 1) := Nat.mul_le_mul htT.le (by omega)
        _ = G := rfl
    omega
  have hsites : (n - 1) * (siteBound t + 4) ≤ 130 * (n * G) := by
    calc (n - 1) * (siteBound t + 4) ≤ n * (130 * G) := Nat.mul_le_mul (by omega) hsb
      _ = 130 * (n * G) := by ring
  have hfin : finishBound n t ≤ 31 * G + 30 * (n * G) := by
    unfold finishBound backBound
    rw [← hT]
    have e : n * (24 * t + 28 + 2) ≤ 30 * (n * G) := by
      calc n * (24 * t + 28 + 2) ≤ n * (30 * G) := Nat.mul_le_mul_left _ (by omega)
        _ = 30 * (n * G) := by ring
    omega
  rw [hF]
  omega

theorem exec_main_pos (h : IndexedCoverage M rows) (hn : 1 ≤ n) (W : ℕ)
    (hW : WordOK W m n (coverage M)) :
    ∃ (s' : State) (k : ℕ) (Q : Fin n → ℕ),
      Exec W (inputValue M rows) main ⟨fun _ => 0, fun _ => 0⟩ s' k ∧
      k + 1 ≤ 300 * ((n + 1) * 2 ^ coverage M * (coverage M + 1)) ∧ Chain M rows Q ∧
      BackInv M rows s'.mem s'.mem Q 0 ∧
      s'.mem 0 = maskCost M rows ⟨n - 1, by omega⟩ (Q ⟨n - 1, by omega⟩) ∧
      ∀ P < 2 ^ (rows ⟨n - 1, by omega⟩).length,
        maskCost M rows ⟨n - 1, by omega⟩ (Q ⟨n - 1, by omega⟩) ≤
          maskCost M rows ⟨n - 1, by omega⟩ P := by
  have hWa := hW.addr
  set rd := inputValue M rows with hrd
  set t := coverage M with ht
  set T := 2 ^ t with hT
  set B := 1 + m + (n + n) with hB
  have eT : n * 2 ^ t = n * T := rfl
  have eT' : (2 : ℕ) ^ t = T := rfl
  have et : coverage M = t := rfl
  obtain ⟨s₁, k₁, hex₁, hk₁, hm₁, hg₁⟩ := exec_setup W rd m n t (input_rowCount M rows)
    (input_siteCount M rows) (depth_le_coverage h) (maxDep_eq h) (by omega)
  have hc : s₁.regs 4 ≠ 0 := by rw [hg₁.r4]; omega
  set j0 : Fin n := ⟨0, by omega⟩ with hj0
  set d0 := (rows j0).length with hd0
  have hd0t : d0 ≤ t := length_le_coverage h j0
  have hpd0 : 2 ^ d0 ≤ T := Nat.pow_le_pow_right (by norm_num) hd0t
  obtain ⟨s₂, k₂, hex₂, hk₂, hm₂, -, hf₂⟩ := exec_site0 W rd s₁ B d0
    (input_depth M rows (by omega) 0) hg₁.r0 hg₁.r1 hg₁.r2 hg₁.r7 (input_allele_le M rows 0)
    (by omega)
  have hg₂ : Globals s₂ m n t := hg₁.of_frame hf₂ (by decide)
  have hdp₂ : DPInv M rows s₂.mem B (B + n * T) T 1 := dpInv_one h hn s₂.mem B (B + n * T) T
    (fun P hP => by
      have hP' : P < 2 ^ d0 := hP
      rw [hm₂, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left])
  obtain ⟨s₃, k₃, hex₃, hk₃, hdp₃, -, hg₃⟩ := exec_sites h W s₂ hn hg₂ hdp₂ hW
  obtain ⟨s₄, k₄, Q, hex₄, hk₄, hch, hinv, h0, hmin⟩ := exec_finish h W s₃ hn hg₃ hdp₃ hW
  exact ⟨s₄, k₁ + (k₂ + (k₃ + k₄) + 2), Q,
    Exec.seq hex₁ (Exec.iteTrue hc (Exec.seq hex₂ (Exec.seq hex₃ hex₄))),
    main_bound n t d0 k₁ k₂ k₃ k₄ hd0t hk₁ hk₂ hk₃ hk₄, hch, hinv, h0, hmin⟩

theorem outputs_of_chain (h : IndexedCoverage M rows) (hn : 1 ≤ n) {Q : Fin n → ℕ}
    (hch : Chain M rows Q) (s : Configuration) (hinv : BackInv M rows s.memory s.memory Q 0)
    (h0 : s.memory 0 = maskCost M rows ⟨n - 1, by omega⟩ (Q ⟨n - 1, by omega⟩))
    (hmin : ∀ P < 2 ^ (rows ⟨n - 1, by omega⟩).length,
      maskCost M rows ⟨n - 1, by omega⟩ (Q ⟨n - 1, by omega⟩) ≤
        maskCost M rows ⟨n - 1, by omega⟩ P) :
    s.memory 0 = assemblyCost M (outputGroup m s) (outputHaplotype m n false s)
        (outputHaplotype m n true s) ∧
      (∀ (g' : Fin m → Bool) (h₀' h₁' : Fin n → Bool),
        s.memory 0 ≤ assemblyCost M g' h₀' h₁') ∧
      (∀ i : Fin n, prefixCost M i (outputGroup m s) (outputHaplotype m n false s)
          (outputHaplotype m n true s) =
        mecPrefix M i (restriction (outputGroup m s) (coveringRows M i))) ∧
      (∀ i : Fin n, i.val + 1 = n →
        s.memory 0 = sInf {c | ∃ P : Finset (Fin m),
          P ⊆ coveringRows M i ∧ mecPrefix M i P = c}) := by
  obtain ⟨-, hgr, hhap⟩ := hinv
  set g := outputGroup m s with hg
  set h₀ := outputHaplotype m n false s with hh₀
  set h₁ := outputHaplotype m n true s with hh₁
  set last : Fin n := ⟨n - 1, by omega⟩ with hlast
  have hres : ∀ j : Fin n, restriction g (coveringRows M j) = maskSet (rows j) (Q j) := by
    intro j
    ext r
    simp only [restriction, Finset.mem_filter, hg, outputGroup]
    constructor
    · rintro ⟨hr, hb⟩
      exact (hgr r j (Nat.zero_le _) hr).mp (by simpa using hb)
    · intro hm
      have hr := h.maskSet_subset' j (Q j) hm
      exact ⟨hr, by simpa using (hgr r j (Nat.zero_le _) hr).mpr hm⟩
  have hh1 : ∀ j : Fin n, h₁ j = majority M j (maskSet (rows j) (Q j)) := by
    intro j
    change (s.memory (1 + m + (if true = true then n else 0) + j.val) != 0) = _
    rw [ite_eq_left rfl]
    exact (hhap j (Nat.zero_le _)).2
  have hh0 : ∀ j : Fin n,
      h₀ j = majority M j (coveringRows M j \ maskSet (rows j) (Q j)) := by
    intro j
    change (s.memory (1 + m + (if false = true then n else 0) + j.val) != 0) = _
    rw [ite_eq_right (by decide), Nat.add_zero]
    exact (hhap j (Nat.zero_le _)).1
  have hpre : ∀ (k : ℕ) (j : Fin n), j.val = k →
      prefixCost M j g h₀ h₁ = maskCost M rows j (Q j) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      rw [prefixCost_first M hj, columnError_majority M j g h₀ h₁ (hres j) (hh1 j) (hh0 j),
        maskCost_first h hj]
    | succ k ih =>
      intro j hj
      have hk : k < n := by have := j.isLt; omega
      set j' : Fin n := ⟨k, hk⟩
      have hjj : j.val = j'.val + 1 := by simp [j']; omega
      rw [prefixCost_succ M hjj, ih j' rfl,
        columnError_majority M j g h₀ h₁ (hres j) (hh1 j) (hh0 j), hch.cost j j' hjj, add_comm]
  have hall : ∀ g' h₀' h₁', assemblyCost M g' h₀' h₁' = prefixCost M last g' h₀' h₁' := by
    intro g' h₀' h₁'
    unfold assemblyCost prefixCost
    rw [Finset.filter_true_of_mem fun j _ => (show j ≤ last by
      rw [Fin.le_iff_val_le_val]
      have := j.isLt
      simp only [hlast]
      omega)]
  have hlow : ∀ P ⊆ coveringRows M last, maskCost M rows last (Q last) ≤ mecPrefix M last P := by
    intro P hP
    have hms : maskSet (rows last) (setMask (rows last) P) = P := by
      rw [maskSet_setMask, h.toFinset_eq, Finset.inter_eq_left.mpr hP]
    calc maskCost M rows last (Q last) ≤ maskCost M rows last (setMask (rows last) P) :=
          hmin _ (setMask_lt _ _)
      _ = mecPrefix M last P := by rw [maskCost, hms]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0, hall, hpre _ last rfl]
  · intro g' h₀' h₁'
    rw [h0, hall]
    exact (hlow _ (Finset.filter_subset _ _)).trans (mecPrefix_le M last g' h₀' h₁')
  · intro i
    rw [hpre _ i rfl, hres i]
    rfl
  · intro i hi
    have hil : i = last := Fin.ext (by simp only [hlast]; omega)
    subst hil
    rw [h0]
    apply le_antisymm
    · refine le_csInf ⟨_, maskSet (rows last) (Q last), h.maskSet_subset' _ _, rfl⟩ ?_
      rintro c ⟨P, hP, rfl⟩
      exact hlow P hP
    · exact Nat.sInf_le ⟨maskSet (rows last) (Q last), h.maskSet_subset' _ _, rfl⟩

end Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program

namespace WantedExt.Biology.CoverageMECWanted

open Cslib.Bioinformatics.Haplotyping.CoverageMEC Cslib.Computability.Machines.MECWordRAM
open Cslib.Computability.Machines.MECWordRAM.Structured

/-- **Exact MEC assembly parameterized by spanning coverage.** At a site `i` with `i.val = 0`,
`mecPrefix M i P = columnCost M i P` for every `P ⊆ coveringRows M i`; at consecutive sites `i`,
`j`, `mecPrefix M j P = columnCost M j P + marginal M i j (P ∩ coveringRows M i)`. Some RAM
program and constant `C > 0` satisfy, for every fragment matrix with supplied sorted coverage lists
(`IndexedCoverage`): the run halts within `C * (n + 1) * 2^t * (t + 1)` steps, and within
`4 * C * n * 2^t * t` steps when `n` and `t` are positive, where `t` is the coverage; memory word
`0` holds the cost of the returned grouping and haplotypes, which is at most the cost of every
grouping and pair of haplotypes; the returned grouping and haplotypes cost
`prefixCost M i g h₀ h₁ = mecPrefix M i (restriction g (coveringRows M i))` on every prefix; and
the returned cost equals the least `mecPrefix` at the last site.

The cost model is a word RAM with random-access tables and input; registers and memory
values are reduced modulo `2 ^ wordBits m n t C` at every write. Thus the word width is
`O(t + log(m + 1) + log(n + 1))`, with the same uniform constant `C`. Sorted
coverage lists and the observations at their indexed slots are supplied (`IndexedCoverage`);
constructing these lists by scanning a dense matrix is a separate preprocessing cost.
The bound `C * (n + 1) * 2^t * (t + 1)` holds on every input, `n = 0` or `coverage M = 0`
included. No complementary-haplotype or nonempty-row hypothesis is imposed. Empty groups and
majority ties are allowed.
Source: F. Deng, W. Cui and L. Wang, "A highly accurate heuristic algorithm for the haplotype
assembly problem", BMC Genomics 14(Suppl 2) (2013), S2, Preliminaries (fragment matrix, covering,
coverage, MEC) and Methods, "A dynamic programming algorithm", equations (3) and (4) and
Theorem 1, https://doi.org/10.1186/1471-2164-14-s2-s2. The source states its bound as
`O(n × 2^t × t)` time with no machine model or input representation; it does not prove the
word-RAM form, the supplied coverage lists, the first-site case or that the recovered solution
realizes an optimal prefix at every site, as stated here. -/
theorem coverage_mec :
    (∀ (m n : ℕ) (M : FragmentMatrix m n) (i : Fin n), i.val = 0 →
      ∀ P ⊆ coveringRows M i, mecPrefix M i P = columnCost M i P) ∧
    (∀ (m n : ℕ) (M : FragmentMatrix m n) (i j : Fin n), j.val = i.val + 1 →
      ∀ P ⊆ coveringRows M j,
        mecPrefix M j P = columnCost M j P +
          marginal M i j (P ∩ coveringRows M i)) ∧
    ∃ (program : List Instruction) (C : ℕ), 0 < C ∧
      ∀ (m n : ℕ) (M : FragmentMatrix m n) (rows : Fin n → List (Fin m)),
        IndexedCoverage M rows →
        ∃ steps : ℕ,
          let s := run (2 ^ wordBits m n (coverage M) C) program (inputValue M rows) steps
          let g := outputGroup m s
          let h₀ := outputHaplotype m n false s
          let h₁ := outputHaplotype m n true s
          s.halted = true ∧
          steps ≤ C * (n + 1) * 2 ^ coverage M * (coverage M + 1) ∧
          (0 < n → 0 < coverage M → steps ≤ 4 * C * n * 2 ^ coverage M * coverage M) ∧
          s.memory 0 = assemblyCost M g h₀ h₁ ∧
          (∀ (g' : Fin m → Bool) (h₀' h₁' : Fin n → Bool),
            s.memory 0 ≤ assemblyCost M g' h₀' h₁') ∧
          (∀ i : Fin n, prefixCost M i g h₀ h₁ =
            mecPrefix M i (restriction g (coveringRows M i))) ∧
          (∀ i : Fin n, i.val + 1 = n →
            s.memory 0 = sInf {c | ∃ P : Finset (Fin m),
              P ⊆ coveringRows M i ∧ mecPrefix M i P = c}) := by
  refine ⟨fun m n M i hi P hP => mecPrefix_first M hi hP,
    fun m n M i j hij P hP => mecPrefix_succ M hij hP, Program.program, 1024, by norm_num, ?_⟩
  intro m n M rows h
  have hW := Program.wordOK_of_wordBits m n (coverage M) (Program.coverage_le_rowCount M)
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have ht0 : coverage M = 0 := by simp [coverage]
    have hWa := hW.addr
    obtain ⟨s₁, k₁, hex₁, hk₁, hm₁, hg₁⟩ := Program.exec_setup (2 ^ wordBits m 0 (coverage M) 1024)
      (inputValue M rows) m 0 (coverage M) (Program.input_rowCount M rows)
      (Program.input_siteCount M rows) (Program.depth_le_coverage h) (Program.maxDep_eq h)
      (by omega)
    have hex : Exec (2 ^ wordBits m 0 (coverage M) 1024) (inputValue M rows) Program.main
        ⟨fun _ => 0, fun _ => 0⟩ s₁ (k₁ + (0 + 1)) :=
      Exec.seq hex₁ (Exec.iteFalse hg₁.r4 (Exec.skip s₁))
    have hrun := run_compile_halt (2 ^ wordBits m 0 (coverage M) 1024) (inputValue M rows) hex
    refine ⟨k₁ + (0 + 1) + 1, ?_⟩
    intro s g h₀ h₁
    have hs : s = ⟨Program.main.size, s₁.regs, s₁.mem, true⟩ := hrun
    have hmem0 : s.memory 0 = 0 := by rw [hs]; change s₁.mem 0 = 0; rw [hm₁]
    refine ⟨by rw [hs], ?_, fun hn _ => absurd hn (lt_irrefl 0), ?_, ?_,
      fun i => i.elim0, fun i => i.elim0⟩
    · rw [ht0] at hk₁ ⊢
      norm_num
      omega
    · rw [hmem0]
      simp [assemblyCost]
    · intro g' h₀' h₁'
      rw [hmem0]
      exact Nat.zero_le _
  · obtain ⟨s', k, Q, hex, hk, hch, hinv, h0, hmin⟩ := Program.exec_main_pos h hnpos _ hW
    have hrun := run_compile_halt (2 ^ wordBits m n (coverage M) 1024) (inputValue M rows) hex
    have hrun' : run (2 ^ wordBits m n (coverage M) 1024) Program.program (inputValue M rows)
        (k + 1) = ⟨Program.main.size, s'.regs, s'.mem, true⟩ := hrun
    refine ⟨k + 1, ?_⟩
    rw [hrun']
    intro s g h₀ h₁
    have hs : s = ⟨Program.main.size, s'.regs, s'.mem, true⟩ := rfl
    obtain ⟨o1, o2, o3, o4⟩ := Program.outputs_of_chain h hnpos hch
      ⟨Program.main.size, s'.regs, s'.mem, true⟩ hinv h0 hmin
    have e1 : 1024 * (n + 1) * 2 ^ coverage M * (coverage M + 1) =
        1024 * ((n + 1) * 2 ^ coverage M * (coverage M + 1)) := by ring
    refine ⟨by rw [hs], by omega, fun hn ht => ?_, ?_, ?_, ?_, ?_⟩
    · have e2 : 4 * 1024 * n * 2 ^ coverage M * coverage M =
          1024 * (4 * (n * 2 ^ coverage M * coverage M)) := by ring
      have e3 : (n + 1) * 2 ^ coverage M * (coverage M + 1) ≤
          4 * (n * 2 ^ coverage M * coverage M) := by
        calc (n + 1) * 2 ^ coverage M * (coverage M + 1)
            ≤ (2 * n) * 2 ^ coverage M * (2 * coverage M) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
          _ = 4 * (n * 2 ^ coverage M * coverage M) := by ring
      omega
    · exact o1
    · exact o2
    · exact o3
    · exact o4

end WantedExt.Biology.CoverageMECWanted
