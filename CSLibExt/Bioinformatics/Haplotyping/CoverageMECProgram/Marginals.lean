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
# The marginal minima

Executions of `marginals`: over the masks `P < 2 ^ dp` of site `I - 1`, with keys `key P`
computed by `proj`, word `MEB + q` ends up one more than the least cost of a mask with key `q`, and
word `ARGB + q` the first such mask.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program

open Cslib.Computability.Machines.MECWordRAM Cslib.Computability.Machines.MECWordRAM.Structured

variable (W : ℕ) (rd : InputField → ℕ → ℕ → ℕ)

-- The marginal table after the masks `< k`: an unset key holds `0`; a set key holds one more
-- than the least cost of the masks `< k` with that key, and its argument.
def MargInv (mem : ℕ → ℕ) (MEB ARGB nq : ℕ) (key V : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ q < nq, (mem (MEB + q) = 0 ∧ ∀ P < k, key P ≠ q) ∨
    (∃ P0 < k, key P0 = q ∧ mem (MEB + q) = V P0 + 1 ∧ mem (ARGB + q) = P0 ∧
      ∀ P < k, key P = q → V P0 ≤ V P)

def margRegs : List ℕ := projRegs ++ [14, 15, 25, 29, 53, 54, 55]

-- The memory outside the marginal tables.
def OutsideMarg (MEB ARGB nq a : ℕ) : Prop :=
  a < MEB ∨ ARGB + nq ≤ a ∨ (MEB + nq ≤ a ∧ a < ARGB)

theorem margTail_spec (st : State) (mem0 : ℕ → ℕ) (B IM1T MEB ARGB nq k npw : ℕ)
    (key V : ℕ → ℕ) (hk : k < npw) (hkey : key k < nq) (hlay : MEB + nq ≤ ARGB)
    (h0 : st.regs 0 = 0) (h1 : st.regs 1 = 1) (h7 : st.regs 7 = B) (h46 : st.regs 46 = IM1T)
    (h37 : st.regs 37 = MEB) (h38 : st.regs 38 = ARGB) (h14 : st.regs 14 = k)
    (h15 : st.regs 15 = npw - k) (h27 : st.regs 27 = key k)
    (hV : st.mem (B + IM1T + k) = V k) (hinv : MargInv st.mem MEB ARGB nq key V k)
    (hframe : ∀ a, OutsideMarg MEB ARGB nq a → st.mem a = mem0 a)
    (hVW : ∀ P < npw, V P + 2 < W) (hW : ARGB + nq + npw + B + IM1T + 2 < W) :
    MargInv (margTail.eval W rd st).mem MEB ARGB nq key V (k + 1) ∧
      (∀ a, OutsideMarg MEB ARGB nq a → (margTail.eval W rd st).mem a = mem0 a) ∧
      (margTail.eval W rd st).regs 14 = k + 1 ∧
      (margTail.eval W rd st).regs 15 = npw - (k + 1) ∧
      Frame st (margTail.eval W rd st) margRegs ∧ margTail.steps W rd st ≤ 16 := by
  set q := key k with hq
  have hVk := hVW k hk
  -- the current entry of the key `q`
  have hcur : st.mem (MEB + q) = 0 ∨ ∃ P0 < k, st.mem (MEB + q) = V P0 + 1 := by
    rcases hinv q hkey with ⟨h, -⟩ | ⟨P0, hP0, -, h, -, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨P0, hP0, h⟩
  have hcurW : st.mem (MEB + q) < W := by
    rcases hcur with h | ⟨P0, hP0, h⟩
    · omega
    · have := hVW P0 (by omega)
      omega
  have h1W : 1 < W := by omega
  -- the state after the comparisons
  set s₁ := margPre.eval W rd st with hs₁
  have r30 : s₁.regs 30 = MEB + q := by
    simp [hs₁, margPre, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h37, h27,
      Nat.mod_eq_of_lt (show MEB + q < W by omega)]
  have r28 : s₁.regs 28 = V k + 1 := by
    simp [hs₁, margPre, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h7, h46, h14, h1,
      Nat.mod_eq_of_lt (show B + IM1T < W by omega),
      Nat.mod_eq_of_lt (show B + IM1T + k < W by omega), hV,
      Nat.mod_eq_of_lt (show V k < W by omega), Nat.mod_eq_of_lt (show V k + 1 < W by omega)]
  have r55 : (s₁.regs 55 = 0) ↔ (st.mem (MEB + q) ≠ 0 ∧ st.mem (MEB + q) ≤ V k + 1) := by
    have e : s₁.regs 55 = ((if st.mem (MEB + q) ≤ 0 then 1 else 0) +
        (1 - if st.mem (MEB + q) ≤ V k + 1 then 1 else 0)) % W := by
      simp only [hs₁, margPre, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h0, h1, h7,
        h46, h14, h37, h27, hV, Nat.mod_eq_of_lt (show B + IM1T < W by omega),
        Nat.mod_eq_of_lt (show B + IM1T + k < W by omega),
        Nat.mod_eq_of_lt (show V k < W by omega), Nat.mod_eq_of_lt (show V k + 1 < W by omega),
        Nat.mod_eq_of_lt (show MEB + q < W by omega), Nat.mod_eq_of_lt hcurW]
      by_cases ha : st.mem (MEB + q) ≤ 0 <;> by_cases hb : st.mem (MEB + q) ≤ V k + 1 <;>
        simp [ha, hb, Nat.mod_eq_of_lt h1W]
    rw [e]
    by_cases ha : st.mem (MEB + q) ≤ 0 <;> by_cases hb : st.mem (MEB + q) ≤ V k + 1 <;>
      simp [ha, hb, Nat.mod_eq_of_lt h1W] <;> omega
  have hm₁ : s₁.mem = st.mem := by simp [hs₁, margPre, seqs, Stmt.eval]
  have e₁ : ∀ r, r ∉ [25, 28, 29, 30, 53, 54, 55] → s₁.regs r = st.regs r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [hs₁, margPre, seqs, Stmt.eval, writeWord_apply, hr]
  have hk₁ : margPre.steps W rd st = 10 := by simp [margPre, seqs, Stmt.steps]
  -- the update
  set s₂ := if s₁.regs 55 = 0 then s₁ else margUpd.eval W rd s₁ with hs₂
  have hupd : ∀ a, s₂.mem a = if s₁.regs 55 = 0 then st.mem a
      else if a = ARGB + q then k else if a = MEB + q then V k + 1 else st.mem a := by
    intro a
    by_cases hu : s₁.regs 55 = 0
    · simp [hs₂, hu, hm₁]
    · have r14 : s₁.regs 14 = k := by rw [e₁ 14 (by decide), h14]
      have r38 : s₁.regs 38 = ARGB := by rw [e₁ 38 (by decide), h38]
      have r27 : s₁.regs 27 = q := by rw [e₁ 27 (by decide), h27]
      simp only [hs₂, hu, ite_false, margUpd, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval,
        r30, r28, r14, r38, r27, hm₁, Nat.mod_eq_of_lt (show V k + 1 < W by omega),
        Nat.mod_eq_of_lt (show k < W by omega), Nat.mod_eq_of_lt (show ARGB + q < W by omega)]
      simp
  have hregs₂ : ∀ r, r ≠ 30 → s₂.regs r = s₁.regs r := by
    intro r hr
    by_cases hu : s₁.regs 55 = 0
    · simp [hs₂, hu]
    · simp [hs₂, hu, margUpd, seqs, Stmt.eval, writeWord_apply, hr]
  have hk₂ : (Stmt.ite 55 margUpd .skip).steps W rd s₁ ≤ 5 := by
    by_cases hu : s₁.regs 55 = 0 <;> simp [Stmt.steps, hu, margUpd, seqs]
  have hev₂ : (Stmt.ite 55 margUpd .skip).eval W rd s₁ = s₂ := by
    by_cases hu : s₁.regs 55 = 0 <;> simp [Stmt.eval, hu, hs₂]
  -- the counters
  have hev : margTail.eval W rd st = margPost.eval W rd s₂ := by
    simp only [margTail, Stmt.eval]
    rw [← hs₁, hev₂]
  have hsteps : margTail.steps W rd st ≤ 16 := by
    simp only [margTail, Stmt.steps]
    rw [← hs₁, hk₁, hev₂]
    simp only [margPost, seqs, Stmt.steps]
    omega
  have s14 : s₂.regs 14 = k := by rw [hregs₂ 14 (by decide), e₁ 14 (by decide), h14]
  have s15 : s₂.regs 15 = npw - k := by rw [hregs₂ 15 (by decide), e₁ 15 (by decide), h15]
  have s1' : s₂.regs 1 = 1 := by rw [hregs₂ 1 (by decide), e₁ 1 (by decide), h1]
  rw [hev]
  refine ⟨?_, ?_, ?_, ?_, ?_, hsteps⟩
  · -- the marginal table after the update
    have hmem : (margPost.eval W rd s₂).mem = s₂.mem := by simp [margPost, seqs, Stmt.eval]
    rw [hmem]
    intro q' hq'
    by_cases hqq : q' = q
    · subst hqq
      rcases hinv q hkey with ⟨hz, hnone⟩ | ⟨P0, hP0, hkP0, hme, harg, hmin⟩
      · -- unset: the entry is set to `k`
        have hu : s₁.regs 55 ≠ 0 := fun h => ((r55.mp h).1 hz)
        right
        refine ⟨k, by omega, rfl, ?_, ?_, ?_⟩
        · rw [hupd, ite_eq_right hu, ite_eq_right (by omega), ite_eq_left rfl]
        · rw [hupd, ite_eq_right hu, ite_eq_left rfl]
        · intro P hP hkP
          rcases Nat.lt_succ_iff_lt_or_eq.mp hP with hP | hP
          · exact absurd hkP (hnone P hP)
          · rw [hP]
      · by_cases hle : V P0 ≤ V k
        · -- no update
          have hu : s₁.regs 55 = 0 := r55.mpr ⟨by omega, by omega⟩
          right
          refine ⟨P0, by omega, hkP0, ?_, ?_, ?_⟩
          · rw [hupd, ite_eq_left hu, hme]
          · rw [hupd, ite_eq_left hu, harg]
          · intro P hP hkP
            rcases Nat.lt_succ_iff_lt_or_eq.mp hP with hP | hP
            · exact hmin P hP hkP
            · rw [hP]
              exact hle
        · -- update to `k`
          have hu : s₁.regs 55 ≠ 0 := fun h => by
            have := (r55.mp h).2
            omega
          right
          refine ⟨k, by omega, rfl, ?_, ?_, ?_⟩
          · rw [hupd, ite_eq_right hu, ite_eq_right (by omega), ite_eq_left rfl]
          · rw [hupd, ite_eq_right hu, ite_eq_left rfl]
          · intro P hP hkP
            rcases Nat.lt_succ_iff_lt_or_eq.mp hP with hP | hP
            · have := hmin P hP hkP
              omega
            · rw [hP]
    · -- other keys are unchanged
      have hA : ∀ a, (a = MEB + q' ∨ a = ARGB + q') → s₂.mem a = st.mem a := by
        intro a ha
        rw [hupd]
        split_ifs <;> first | rfl | omega
      rcases hinv q' hq' with ⟨hz, hnone⟩ | ⟨P0, hP0, hkP0, hme, harg, hmin⟩
      · left
        refine ⟨by rw [hA _ (Or.inl rfl), hz], fun P hP => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hP with hP | hP
        · exact hnone P hP
        · rw [hP]
          exact fun h => hqq h.symm
      · right
        refine ⟨P0, by omega, hkP0, by rw [hA _ (Or.inl rfl), hme],
          by rw [hA _ (Or.inr rfl), harg], fun P hP hkP => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hP with hP | hP
        · exact hmin P hP hkP
        · exact absurd (hP ▸ hkP) (fun h => hqq h.symm)
  · intro a ha
    have hmem : (margPost.eval W rd s₂).mem = s₂.mem := by simp [margPost, seqs, Stmt.eval]
    rw [hmem, hupd]
    unfold OutsideMarg at ha
    split_ifs <;> first | exact hframe a ha | omega
  · simp [margPost, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, s14, s1',
      Nat.mod_eq_of_lt (show k + 1 < W by omega)]
  · simp only [margPost, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, s15, s1']
    simp only [show (15 : ℕ) ≠ 14 by decide, ite_false, ite_true]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · intro r hr
    simp only [margRegs, projRegs, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hr
    simp only [margPost, seqs, Stmt.eval, writeWord_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hregs₂ r (by omega), e₁ r (by simp; omega)]

theorem exec_marginals (s : State) (mem0 : ℕ → ℕ) (B IM1T MEB ARGB MAPB nq dp npw : ℕ)
    (f V : ℕ → ℕ) (hlay : MEB + nq ≤ ARGB) (hlay2 : ARGB + nq ≤ MAPB)
    (hrow : B + IM1T + npw ≤ MEB)
    (hkey : ∀ P < npw, selSum f P dp < nq) (hm : s.mem = mem0)
    (hme : ∀ q < nq, mem0 (MEB + q) = 0) (hmap : ∀ t < dp, mem0 (MAPB + t) = f t)
    (hV : ∀ P < npw, mem0 (B + IM1T + P) = V P)
    (h0 : s.regs 0 = 0) (h1 : s.regs 1 = 1) (h2 : s.regs 2 = 2) (h7 : s.regs 7 = B)
    (h11 : s.regs 11 = dp) (h13 : s.regs 13 = npw) (h37 : s.regs 37 = MEB)
    (h38 : s.regs 38 = ARGB) (h39 : s.regs 39 = MAPB) (h46 : s.regs 46 = IM1T)
    (hsum : ∑ t ∈ Finset.range dp, f t < W) (hVW : ∀ P < npw, V P + 2 < W)
    (hW : ARGB + nq + npw + B + IM1T + MAPB + dp + 2 < W) :
    ∃ s' k, Exec W rd marginals s s' k ∧ k ≤ npw * (11 * dp + 23) + 3 ∧
      MargInv s'.mem MEB ARGB nq (fun P => selSum f P dp) V npw ∧
      (∀ a, OutsideMarg MEB ARGB nq a → s'.mem a = mem0 a) ∧ Frame s s' margRegs := by
  have hinit := exec_eval W rd (seqs [.lit 14 0, movR 15 13])
    (loopFree_seqs _ (by simp [Stmt.LoopFree])) s
  set s₁ := (seqs [.lit 14 0, movR 15 13]).eval W rd s with hs₁
  have hk₁ : (seqs [.lit 14 0, movR 15 13]).steps W rd s = 2 := by simp [seqs, Stmt.steps]
  have hreg : ∀ r, s₁.regs r = if r = 15 then npw else if r = 14 then 0 else s.regs r := by
    intro r
    simp only [hs₁, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h0, h13, Nat.zero_mod,
      Nat.add_zero, Nat.mod_eq_of_lt (show npw < W by omega)]
    split_ifs <;> simp_all
  have hm₁ : s₁.mem = s.mem := by simp [hs₁, seqs, Stmt.eval]
  obtain ⟨s₂, k₂, hl, hk₂, hI⟩ := exec_loop_count W rd (c := 15) (b := .seq proj margTail)
    (fun k st => st.regs 14 = k ∧ MargInv st.mem MEB ARGB nq (fun P => selSum f P dp) V k ∧
      (∀ a, OutsideMarg MEB ARGB nq a → st.mem a = mem0 a) ∧ Frame s st margRegs) npw
    (11 * dp + 21)
    (fun k hk st ⟨h14, hinv, hout, hfr⟩ hc => by
      have hst : ∀ r, r ∉ margRegs → st.regs r = s.regs r := hfr
      obtain ⟨sa, ka, hpa, hka, hma, r27, hfa⟩ := exec_proj W rd st k dp MAPB f
        (by rw [hst 0 (by decide), h0]) (by rw [hst 1 (by decide), h1])
        (by rw [hst 2 (by decide), h2]) (by rw [hst 11 (by decide), h11]) h14
        (by rw [hst 39 (by decide), h39])
        (fun t ht => by
          rw [hout (MAPB + t) (Or.inr (Or.inl (by omega))), hmap t ht]) hsum (by omega)
        (by omega)
      have ha : ∀ r, r ∉ projRegs → sa.regs r = st.regs r := hfa
      have hpm : ∀ r, r ∉ margRegs → sa.regs r = s.regs r := fun r hr =>
        (ha r (fun h => hr (by simp [margRegs, h]))).trans (hst r hr)
      obtain ⟨hinv', hout', r14, r15, hfr', hsteps⟩ := margTail_spec W rd sa mem0 B IM1T MEB
        ARGB nq k npw (fun P => selSum f P dp) V hk (hkey k hk) hlay
        (by rw [hpm 0 (by decide), h0]) (by rw [hpm 1 (by decide), h1])
        (by rw [hpm 7 (by decide), h7]) (by rw [hpm 46 (by decide), h46])
        (by rw [hpm 37 (by decide), h37]) (by rw [hpm 38 (by decide), h38])
        (by rw [ha 14 (by decide), h14]) (by rw [ha 15 (by decide), hc]) r27
        (by rw [hma, hout _ (Or.inl (by omega)), hV k hk]) (by rw [hma]; exact hinv)
        (fun a ha' => by rw [hma]; exact hout a ha') hVW (by omega)
      refine ⟨_, ka + margTail.steps W rd sa,
        Exec.seq hpa (exec_eval W rd margTail ?_ sa), by omega,
        ⟨r14, hinv', hout', ?_⟩, r15⟩
      · simp [margTail, margPre, margUpd, margPost, seqs, Stmt.LoopFree]
      · intro r hr
        rw [hfr' r hr, hpm r hr])
    (s := s₁) ⟨by rw [hreg]; simp,
      fun q hq => Or.inl ⟨by rw [hm₁, hm, hme q hq], fun P hP => absurd hP (by omega)⟩,
      fun a _ => by rw [hm₁, hm],
      fun r hr => by
        simp only [margRegs, projRegs, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false, not_or] at hr
        rw [hreg]
        simp [hr]⟩
    (by rw [hreg]; simp)
  obtain ⟨-, hinv₂, hout₂, hf₂⟩ := hI
  refine ⟨s₂, 2 + k₂, Exec.seq (hk₁ ▸ hinit) hl, ?_, hinv₂, hout₂, hf₂⟩
  have : npw * (11 * dp + 21 + 2) = npw * (11 * dp + 23) := by ring
  omega

end Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program
