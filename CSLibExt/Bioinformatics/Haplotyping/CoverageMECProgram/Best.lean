/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECProgram.Basic

/-!
# The best final mask and the group words

Executions of the search for a least-cost mask at the last site and of `groups`, which writes
the bits of a mask to the group words of the rows covering a site.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program

open Cslib.Computability.Machines.MECWordRAM Cslib.Computability.Machines.MECWordRAM.Structured

variable (W : ℕ) (rd : InputField → ℕ → ℕ → ℕ)

theorem exec_best (s : State) (B IT pw : ℕ) (V : ℕ → ℕ) (hpw : 1 ≤ pw)
    (h0 : s.regs 0 = 0) (h1 : s.regs 1 = 1) (h7 : s.regs 7 = B) (h45 : s.regs 45 = IT)
    (h14 : s.regs 14 = 0) (h15 : s.regs 15 = pw) (h42 : s.regs 42 = V 0) (h43 : s.regs 43 = 0)
    (hV : ∀ P < pw, s.mem (B + IT + P) = V P) (hVW : ∀ P < pw, V P < W)
    (hW : B + IT + pw + 2 < W) :
    ∃ s' k, Exec W rd (.loop 15 bestBody) s s' k ∧ k ≤ pw * 11 + 1 ∧ s'.mem = s.mem ∧
      s'.regs 43 < pw ∧ s'.regs 42 = V (s'.regs 43) ∧ (∀ P < pw, s'.regs 42 ≤ V P) ∧
      Frame s s' [14, 15, 25, 28, 30, 42, 43] := by
  obtain ⟨s', k, hl, hk, hm, -, h43', h42', hmin, hf⟩ :=
    exec_loop_count W rd (c := 15) (b := bestBody)
    (fun k st => st.mem = s.mem ∧ st.regs 14 = k ∧ st.regs 43 < pw ∧
      st.regs 42 = V (st.regs 43) ∧ (∀ P < k, st.regs 42 ≤ V P) ∧
      Frame s st [14, 15, 25, 28, 30, 42, 43]) pw 9
    (fun k hk st ⟨hm, h14', h43', h42', hmin, hfr⟩ hc => by
      have st0 : st.regs 0 = 0 := by rw [hfr 0 (by decide), h0]
      have st1 : st.regs 1 = 1 := by rw [hfr 1 (by decide), h1]
      have st7 : st.regs 7 = B := by rw [hfr 7 (by decide), h7]
      have st45 : st.regs 45 = IT := by rw [hfr 45 (by decide), h45]
      have hv : st.mem (B + IT + k) = V k := by rw [hm, hV k hk]
      have hVk := hVW k hk
      have hVb := hVW (st.regs 43) h43'
      have hBk : B + IT + k < W := by omega
      have hkW : k < W := by omega
      refine ⟨bestBody.eval W rd st, bestBody.steps W rd st,
        exec_eval W rd _ (of_decide_eq_true rfl) st, ?_, ?_, ?_⟩
      · by_cases hle : st.regs 42 ≤ V k <;>
        simp (disch := omega) [bestBody, seqs, Stmt.eval, Stmt.steps, writeWord_apply,
          Arithmetic.eval,
          Nat.mod_eq_of_lt, st7, st45, h14', hv, hle]
      · by_cases hle : st.regs 42 ≤ V k
        · have e : ∀ r, r ∉ [14, 15, 25, 28, 30] →
              (bestBody.eval W rd st).regs r = st.regs r := by
            intro r hr
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
            simp (disch := omega) [bestBody, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval,
              Nat.mod_eq_of_lt, Nat.sub_sub, st1, st7, st45, h14', hv, hle, hc, hr]
          have hmem : (bestBody.eval W rd st).mem = s.mem := by
            simp (disch := omega) [bestBody, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval,
              Nat.mod_eq_of_lt, Nat.sub_sub, st1, st7, st45, h14', hle, hc, hm, hV k hk]
          refine ⟨hmem, ?_, ?_, ?_, ?_, ?_⟩
          · simp (disch := omega) [bestBody, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval,
              Nat.mod_eq_of_lt, Nat.sub_sub, st1, st7, st45, h14', hv, hle, hc]
          · rw [e 43 (by decide)]
            exact h43'
          · rw [e 42 (by decide), e 43 (by decide)]
            exact h42'
          · intro P hP
            rw [e 42 (by decide)]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hP with hP | hP
            · exact hmin P hP
            · rw [hP]
              exact hle
          · intro r hr
            rw [← hfr r hr]
            exact e r (fun h => hr (by simp at h ⊢; omega))
        · have hlt : V k < st.regs 42 := by omega
          have r42 : (bestBody.eval W rd st).regs 42 = V k := by
            simp (disch := omega) [bestBody, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval,
              Nat.mod_eq_of_lt, Nat.sub_sub, st0, st1, st7, st45, h14', hv, hle, hc]
          have r43 : (bestBody.eval W rd st).regs 43 = k := by
            simp (disch := omega) [bestBody, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval,
              Nat.mod_eq_of_lt, Nat.sub_sub, st0, st1, st7, st45, h14', hv, hle, hc]
          have hmem : (bestBody.eval W rd st).mem = s.mem := by
            simp (disch := omega) [bestBody, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval,
              Nat.mod_eq_of_lt, Nat.sub_sub, st0, st1, st7, st45, h14', hle, hc, hm, hV k hk]
          refine ⟨hmem, ?_, by rw [r43]; exact hk, by rw [r42, r43], ?_, ?_⟩
          · simp (disch := omega) [bestBody, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval,
              Nat.mod_eq_of_lt, Nat.sub_sub, st0, st1, st7, st45, h14', hv, hle, hc]
          · intro P hP
            rw [r42]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hP with hP | hP
            · exact (hlt.le.trans (hmin P hP))
            · rw [hP]
          · intro r hr
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
            rw [← hfr r (by simp [hr])]
            simp (disch := omega) [bestBody, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval,
              Nat.mod_eq_of_lt, Nat.sub_sub, st0, st1, st7, st45, h14', hv, hle, hc, hr]
      · by_cases hle : st.regs 42 ≤ V k <;>
        simp (disch := omega) [bestBody, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval,
          Nat.mod_eq_of_lt, Nat.sub_sub, st0, st1, st7, st45, h14', hv, hle, hc])
    (s := s) ⟨rfl, h14, by rw [h43]; exact hpw, by rw [h42, h43], fun P hP => absurd hP (by omega),
      Frame.refl _ _⟩ h15
  exact ⟨s', k, hl, by omega, hm, h43', h42', hmin, hf⟩

end Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program
