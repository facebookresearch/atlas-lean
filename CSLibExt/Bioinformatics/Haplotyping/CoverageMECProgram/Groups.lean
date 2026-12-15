/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECProgram.Sites
public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECProgram.Best
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Set

/-!
# Writing the groups of the rows covering a site

Executions of `groups` for a fragment matrix with sorted coverage lists: the group word `1 + r`
of every row `r` covering site `i` becomes `1` if `r` lies in the set of the mask `P` and `0`
otherwise.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program

open Cslib.Computability.Machines.MECWordRAM Cslib.Computability.Machines.MECWordRAM.Structured

variable {m n : ℕ} {M : FragmentMatrix m n} {rows : Fin n → List (Fin m)}

-- The group words after the slots `< k` of site `i` with mask `P`.
def GroupsAt (mem mem0 : ℕ → ℕ) (l : List (Fin m)) (P k : ℕ) : Prop :=
  (∀ r : Fin m, mem (1 + r.val) =
    if r ∈ l.take k then (if P.testBit (l.idxOf r) then 1 else 0) else mem0 (1 + r.val)) ∧
  ∀ a, (a = 0 ∨ m < a) → mem a = mem0 a

theorem exec_groups (h : IndexedCoverage M rows) (W : ℕ) (s : State) (i : Fin n) (P : ℕ)
    (h0 : s.regs 0 = 0) (h1 : s.regs 1 = 1) (h2 : s.regs 2 = 2) (h8 : s.regs 8 = i.val)
    (h10 : s.regs 10 = (rows i).length) (h14 : s.regs 14 = P) (hPW : P < W)
    (hW : m + (rows i).length + 2 < W) :
    ∃ s' k, Exec W (inputValue M rows) groups s s' k ∧ k ≤ 9 * (rows i).length + 4 ∧
      GroupsAt s'.mem s.mem (rows i) P (rows i).length ∧
      Frame s s' [16, 17, 18, 19, 30, 32] := by
  set rd := inputValue M rows with hrd
  set d := (rows i).length with hd
  have hinit := exec_eval W rd (seqs [movR 18 14, .lit 16 0, movR 17 10])
    (loopFree_seqs _ (by simp [Stmt.LoopFree])) s
  set s₁ := (seqs [movR 18 14, .lit 16 0, movR 17 10]).eval W rd s with hs₁
  have hk₁ : (seqs [movR 18 14, .lit 16 0, movR 17 10]).steps W rd s = 3 := by
    simp [seqs, Stmt.steps]
  have hreg : ∀ r, s₁.regs r = if r = 17 then d else if r = 16 then 0 else if r = 18 then P
      else s.regs r := by
    intro r
    simp only [hs₁, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h0, h10, h14,
      Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt hPW, Nat.mod_eq_of_lt (show d < W by omega)]
    split_ifs <;> simp_all
  have hm₁ : s₁.mem = s.mem := by simp [hs₁, seqs, Stmt.eval]
  obtain ⟨s₂, k₂, hl, hk₂, hI⟩ := exec_loop_count W rd (c := 17)
    (b := seqs [.input 32 .row 8 16, modR 19 18 2, divR 18 18 2, addR 30 1 32,
      .store 30 19, addR 16 16 1, subR 17 17 1])
    (fun k st => st.regs 16 = k ∧ st.regs 18 = P / 2 ^ k ∧ GroupsAt st.mem s.mem (rows i) P k ∧
      Frame s st [16, 17, 18, 19, 30, 32]) d 7
    (fun k hk st ⟨h16, h18, ⟨hgr, hout⟩, hfr⟩ hc => by
      have st1 : st.regs 1 = 1 := by rw [hfr 1 (by decide), h1]
      have st2 : st.regs 2 = 2 := by rw [hfr 2 (by decide), h2]
      have st8 : st.regs 8 = i.val := by rw [hfr 8 (by decide), h8]
      set r := (rows i)[k] with hr
      have hrow : rd .row i.val k = r.val := input_row M rows i.isLt hk
      have hrm : r.val < m := r.isLt
      have hdiv : P / 2 ^ k / 2 = P / 2 ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
      have hbit : P / 2 ^ k % 2 = if P.testBit k then 1 else 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        rcases Nat.mod_two_eq_zero_or_one (P / 2 ^ k) with hb | hb <;> simp [hb]
      have hdivlt : P / 2 ^ (k + 1) < W := lt_of_le_of_lt (Nat.div_le_self _ _) hPW
      refine ⟨_, _, exec_eval W rd _ (loopFree_seqs _ (by simp [Stmt.LoopFree])) st,
        by simp [seqs, Stmt.steps], ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simp [seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h16, st1,
          Nat.mod_eq_of_lt (show k + 1 < W by omega)]
      · simp [seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h18, st2, hdiv,
          Nat.mod_eq_of_lt hdivlt]
      · intro r'
        simp only [seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h16, h18, st1, st2, st8,
          hrow, Nat.mod_eq_of_lt (show r.val < W by omega),
          Nat.mod_eq_of_lt (show 1 + r.val < W by omega), hbit, ite_true]
        rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append,
          List.mem_singleton]
        by_cases hrr : r' = r
        · subst hrr
          rw [ite_eq_left rfl, ite_eq_left (Or.inr rfl), (h.nodup i).idxOf_getElem k hk]
          split_ifs <;> simp
        · have hne : 1 + r'.val ≠ 1 + r.val := fun e => hrr (Fin.ext (by omega))
          rw [ite_eq_right hne, hgr r']
          simp only [hrr, or_false]
      · intro a ha
        simp only [seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h16, st1, st8, hrow,
          Nat.mod_eq_of_lt (show r.val < W by omega),
          Nat.mod_eq_of_lt (show 1 + r.val < W by omega), ite_true]
        rw [ite_eq_right (by omega), hout a ha]
      · intro r' hr'
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
        rw [← hfr r' (by simp [hr'])]
        simp [seqs, Stmt.eval, writeWord_apply, hr']
      · simp only [seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, hc, st1]
        simp only [show (17 : ℕ) ≠ 16 by decide, show (17 : ℕ) ≠ 30 by decide,
          show (17 : ℕ) ≠ 18 by decide, show (17 : ℕ) ≠ 19 by decide,
          show (17 : ℕ) ≠ 32 by decide, ite_false, ite_true]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega)
    (s := s₁) ⟨by rw [hreg]; simp, by rw [hreg]; simp,
      ⟨fun r => by rw [hm₁]; simp, fun a _ => by rw [hm₁]⟩,
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [hreg]
        simp [hr]⟩
    (by rw [hreg]; simp)
  obtain ⟨-, -, hg₂, hf₂⟩ := hI
  exact ⟨s₂, 3 + k₂, Exec.seq (hk₁ ▸ hinit) hl, by omega, hg₂, hf₂⟩

end Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program
