/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.CoverageMECProgram.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# The slot map

Executions of `slotMap`: for the rows `rowP s`, `s < dp`, of site `I - 1` and `rowI s'`,
`s' < d`, of site `I`, word `MAPB + s` becomes the sum of `2 ^ s'` over the slots with
`rowI s' = rowP s`, and word `SHB + s'` becomes `1` exactly when some `rowP s` equals `rowI s'`.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program

open Cslib.Computability.Machines.MECWordRAM Cslib.Computability.Machines.MECWordRAM.Structured

variable (W : ℕ) (rd : InputField → ℕ → ℕ → ℕ)

-- The slot-map word of slot `s`, over the slots `s' < k` of site `I`.
def mapPart (ip i s k : ℕ) : ℕ :=
  ∑ s' ∈ Finset.range k, if rd .row i s' = rd .row ip s then 2 ^ s' else 0

-- The shared-slot word of slot `s'` of site `I` after the slots `< s` of site `I - 1`, and the
-- slots `< k` of site `I` for slot `s`.
def shPart (ip i s k s' : ℕ) : ℕ :=
  if (∃ t < s, rd .row ip t = rd .row i s') ∨ (s' < k ∧ rd .row ip s = rd .row i s') then 1 else 0

theorem mapPart_succ (ip i s k : ℕ) :
    mapPart rd ip i s (k + 1) =
      mapPart rd ip i s k + if rd .row i k = rd .row ip s then 2 ^ k else 0 := by
  simp [mapPart, Finset.sum_range_succ]

theorem mapPart_eq_zero_of_inj (ip i s k d : ℕ) (hk : k < d)
    (hinj : ∀ a < d, ∀ b < d, rd .row i a = rd .row i b → a = b)
    (he : rd .row i k = rd .row ip s) : mapPart rd ip i s k = 0 := by
  unfold mapPart
  refine Finset.sum_eq_zero fun s' hs' => ?_
  have hs'k := Finset.mem_range.mp hs'
  rw [ite_eq_right]
  intro h
  have := hinj s' (by omega) k hk (h.trans he.symm)
  omega

theorem mapPart_lt (ip i s k : ℕ) : mapPart rd ip i s k < 2 ^ k := by
  calc mapPart rd ip i s k ≤ ∑ s' ∈ Finset.range k, 2 ^ s' :=
        Finset.sum_le_sum fun s' _ => by split_ifs <;> simp
    _ < 2 ^ k := Nat.geomSum_lt le_rfl fun i hi => Finset.mem_range.mp hi

-- The memory during the inner loop at slot `s` of site `I - 1` and slot `k` of site `I`.
def innerMem (mem0 : ℕ → ℕ) (ip i MAPB SHB d s k : ℕ) (a : ℕ) : ℕ :=
  if a = MAPB + s then mapPart rd ip i s k
  else if MAPB ≤ a ∧ a < MAPB + s then mapPart rd ip i (a - MAPB) d
  else if SHB ≤ a ∧ a < SHB + d then shPart rd ip i s k (a - SHB)
  else mem0 a

theorem slotInner_spec (st : State) (mem0 : ℕ → ℕ) (ip i MAPB SHB d dp s k : ℕ) (hs : s < dp)
    (hk : k < d) (hlay : MAPB + dp ≤ SHB)
    (hinj : ∀ a < d, ∀ b < d, rd .row i a = rd .row i b → a = b)
    (h0 : st.regs 0 = 0) (h1 : st.regs 1 = 1) (h2 : st.regs 2 = 2) (h8 : st.regs 8 = i)
    (h16 : st.regs 16 = s) (h32 : st.regs 32 = rd .row ip s) (h34 : st.regs 34 = k)
    (h35 : st.regs 35 = d - k) (h36 : st.regs 36 = 2 ^ k) (h39 : st.regs 39 = MAPB)
    (h40 : st.regs 40 = SHB) (hm : st.mem = innerMem rd mem0 ip i MAPB SHB d s k)
    (hrow : ∀ j k, rd .row j k < W) (hW : 2 ^ d + SHB + d + 2 < W) :
    (slotInner.eval W rd st).mem = innerMem rd mem0 ip i MAPB SHB d s (k + 1) ∧
      (slotInner.eval W rd st).regs 34 = k + 1 ∧
      (slotInner.eval W rd st).regs 35 = d - (k + 1) ∧
      (slotInner.eval W rd st).regs 36 = 2 ^ (k + 1) ∧
      Frame st (slotInner.eval W rd st) [25, 30, 33, 34, 35, 36, 53, 54] ∧
      slotInner.steps W rd st ≤ 13 := by
  have hpk : 2 ^ (k + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
  have m33 : rd .row i k % W = rd .row i k := Nat.mod_eq_of_lt (hrow i k)
  have m34 : (k + 1) % W = k + 1 := Nat.mod_eq_of_lt (by omega)
  have m35 : (d - k - 1) % W = d - (k + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have m36 : 2 ^ k * 2 % W = 2 ^ (k + 1) := by rw [← pow_succ, Nat.mod_eq_of_lt (by omega)]
  have m1 : 1 % W = 1 := Nat.mod_eq_of_lt (by omega)
  have mpk : 2 ^ k % W = 2 ^ k := Nat.mod_eq_of_lt (by
    have : 2 ^ k ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega)
  have ma : (MAPB + s) % W = MAPB + s := Nat.mod_eq_of_lt (by omega)
  have mb : (SHB + k) % W = SHB + k := Nat.mod_eq_of_lt (by omega)
  by_cases he : rd .row ip s = rd .row i k
  · have hz := mapPart_eq_zero_of_inj rd ip i s k d hk hinj he.symm
    simp only [slotInner, seqs, Stmt.eval, Stmt.steps, writeWord_apply, Arithmetic.eval, h0, h1,
      h2, h8, h16, h32, h34, h35, h36, h39, h40, he, le_refl, ite_true, m33, m34, m35, m36, m1, mpk,
      ma, mb]
    refine ⟨?_, by simp, by simp, by simp, ?_, by simp⟩
    · funext a
      simp only [hm, innerMem]
      rw [mapPart_succ, hz, ite_eq_left he.symm]
      by_cases ha1 : a = SHB + k
      · have : a ≠ MAPB + s := by omega
        simp only [ha1, ite_true, ite_eq_right (show SHB + k ≠ MAPB + s by omega)]
        rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]
        simp [shPart, he]
      · rw [ite_eq_right ha1]
        by_cases ha2 : a = MAPB + s
        · simp [ha2]
        · rw [ite_eq_right ha2, ite_eq_right ha2, ite_eq_right ha2]
          congr 1
          by_cases ha3 : MAPB ≤ a ∧ a < MAPB + s
          · rw [ite_eq_left ha3, ite_eq_left ha3]
          · rw [ite_eq_right ha3, ite_eq_right ha3]
            by_cases ha4 : SHB ≤ a ∧ a < SHB + d
            · rw [ite_eq_left ha4, ite_eq_left ha4]
              unfold shPart
              congr 1
              apply propext
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · exact Or.inr ⟨by omega, h2⟩
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · refine Or.inr ⟨?_, h2⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1 | h1
                  · exact h1
                  · omega
            · rw [ite_eq_right ha4, ite_eq_right ha4]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [hr]
  · simp only [slotInner, seqs, Stmt.eval, Stmt.steps, writeWord_apply, Arithmetic.eval, h0, h1,
      h2, h8, h16, h32, h34, h35, h36, h39, h40, m33, m34, m35, m36]
    have hne : ¬ (rd .row ip s ≤ rd .row i k ∧ rd .row i k ≤ rd .row ip s) := fun h =>
      he (le_antisymm h.1 h.2)
    have h25 : (if rd .row ip s ≤ rd .row i k then 1 else 0) % W *
        ((if rd .row i k ≤ rd .row ip s then 1 else 0) % W) % W = 0 := by
      by_cases ha : rd .row ip s ≤ rd .row i k <;> by_cases hb : rd .row i k ≤ rd .row ip s <;>
        simp_all
    simp only [h25, ite_true]
    refine ⟨?_, by simp, by simp, by simp, ?_, by simp⟩
    · funext a
      simp only [hm, innerMem]
      rw [mapPart_succ, ite_eq_right (Ne.symm he), Nat.add_zero]
      by_cases ha2 : a = MAPB + s
      · simp [ha2]
      · rw [ite_eq_right ha2, ite_eq_right ha2]
        by_cases ha3 : MAPB ≤ a ∧ a < MAPB + s
        · rw [ite_eq_left ha3, ite_eq_left ha3]
        · rw [ite_eq_right ha3, ite_eq_right ha3]
          by_cases ha4 : SHB ≤ a ∧ a < SHB + d
          · rw [ite_eq_left ha4, ite_eq_left ha4]
            unfold shPart
            congr 1
            apply propext
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨by omega, h2⟩
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · refine Or.inr ⟨?_, h2⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1 | h1
                · exact h1
                · exact absurd (h1 ▸ h2) he
          · rw [ite_eq_right ha4, ite_eq_right ha4]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [hr]

-- The memory between iterations of the outer loop, after the slots `< s` of site `I - 1`.
def outerMem (mem0 : ℕ → ℕ) (ip i MAPB SHB d s : ℕ) (a : ℕ) : ℕ :=
  if MAPB ≤ a ∧ a < MAPB + s then mapPart rd ip i (a - MAPB) d
  else if SHB ≤ a ∧ a < SHB + d then shPart rd ip i s 0 (a - SHB)
  else mem0 a

theorem innerMem_zero (mem0 : ℕ → ℕ) (ip i MAPB SHB d dp s : ℕ) (hs : s < dp)
    (hlay : MAPB + dp ≤ SHB) (hmap : mem0 (MAPB + s) = 0) :
    innerMem rd mem0 ip i MAPB SHB d s 0 = outerMem rd mem0 ip i MAPB SHB d s := by
  funext a
  unfold innerMem outerMem
  by_cases ha : a = MAPB + s
  · subst ha
    simp [mapPart, hmap]
    omega
  · rw [ite_eq_right ha]
    congr 1

theorem innerMem_last (mem0 : ℕ → ℕ) (ip i MAPB SHB d dp s : ℕ) (hs : s < dp)
    (hlay : MAPB + dp ≤ SHB) :
    innerMem rd mem0 ip i MAPB SHB d s d = outerMem rd mem0 ip i MAPB SHB d (s + 1) := by
  funext a
  unfold innerMem outerMem
  by_cases ha : a = MAPB + s
  · subst ha
    simp
  · rw [ite_eq_right ha]
    by_cases hb : MAPB ≤ a ∧ a < MAPB + s
    · rw [ite_eq_left hb, ite_eq_left ⟨hb.1, by omega⟩]
    · rw [ite_eq_right hb, ite_eq_right (by omega)]
      by_cases hc : SHB ≤ a ∧ a < SHB + d
      · rw [ite_eq_left hc, ite_eq_left hc]
        unfold shPart
        congr 1
        apply propext
        constructor
        · rintro (⟨t, ht, h⟩ | ⟨-, h⟩)
          · exact Or.inl ⟨t, by omega, h⟩
          · exact Or.inl ⟨s, by omega, h⟩
        · rintro (⟨t, ht, h⟩ | ⟨h, -⟩)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | ht
            · exact Or.inl ⟨t, ht, h⟩
            · exact Or.inr ⟨by omega, ht ▸ h⟩
          · omega
      · rw [ite_eq_right hc, ite_eq_right hc]

def slotRegs : List ℕ := [16, 17, 25, 30, 32, 33, 34, 35, 36, 53, 54]

theorem exec_slotOuter (st : State) (mem0 : ℕ → ℕ) (ip i MAPB SHB d dp s : ℕ) (hs : s < dp)
    (hlay : MAPB + dp ≤ SHB) (hmap : mem0 (MAPB + s) = 0)
    (hinj : ∀ a < d, ∀ b < d, rd .row i a = rd .row i b → a = b)
    (h0 : st.regs 0 = 0) (h1 : st.regs 1 = 1) (h2 : st.regs 2 = 2) (h8 : st.regs 8 = i)
    (h10 : st.regs 10 = d) (h44 : st.regs 44 = ip) (h16 : st.regs 16 = s)
    (h17 : st.regs 17 = dp - s) (h39 : st.regs 39 = MAPB) (h40 : st.regs 40 = SHB)
    (hm : st.mem = outerMem rd mem0 ip i MAPB SHB d s)
    (hrow : ∀ j k, rd .row j k < W) (hW : 2 ^ d + SHB + d + dp + 2 < W) :
    ∃ st' k, Exec W rd slotOuter st st' k ∧ k ≤ 15 * d + 7 ∧
      st'.mem = outerMem rd mem0 ip i MAPB SHB d (s + 1) ∧ st'.regs 16 = s + 1 ∧
      st'.regs 17 = dp - (s + 1) ∧ Frame st st' slotRegs := by
  have hd2 : d < 2 ^ d := Nat.lt_two_pow_self
  have hinit := exec_eval W rd (seqs [.input 32 .row 44 16, .lit 34 0, .lit 36 1, movR 35 10])
    (loopFree_seqs _ (by simp [Stmt.LoopFree])) st
  set s₁ := (seqs [.input 32 .row 44 16, .lit 34 0, .lit 36 1, movR 35 10]).eval W rd st
    with hs₁
  have hk₁ : (seqs [.input 32 .row 44 16, .lit 34 0, .lit 36 1, movR 35 10]).steps W rd st = 4 :=
    by simp [seqs, Stmt.steps]
  have hreg : ∀ r, s₁.regs r = if r = 35 then d else if r = 36 then 1 else if r = 34 then 0
      else if r = 32 then rd .row ip s else st.regs r := by
    intro r
    simp only [hs₁, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h0, h10, h44, h16,
      Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt (hrow ip s),
      Nat.mod_eq_of_lt (show d < W by omega), Nat.mod_eq_of_lt (show 1 < W by omega)]
    split_ifs <;> simp_all
  have hm₁ : s₁.mem = st.mem := by simp [hs₁, seqs, Stmt.eval]
  have e₁ : ∀ r, r ∉ [32, 34, 35, 36] → s₁.regs r = st.regs r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hreg]
    simp [hr]
  obtain ⟨s₂, k₂, hl, hk₂, hI⟩ := exec_loop_count W rd (c := 35) (b := slotInner)
    (fun k sk => sk.mem = innerMem rd mem0 ip i MAPB SHB d s k ∧ sk.regs 34 = k ∧
      sk.regs 36 = 2 ^ k ∧ Frame s₁ sk [25, 30, 33, 34, 35, 36, 53, 54]) d 13
    (fun k hk sk ⟨hmk, h34, h36, hfr⟩ hc => by
      have hst : ∀ r, r ∉ [25, 30, 33, 34, 35, 36, 53, 54] → sk.regs r = s₁.regs r := hfr
      have g : ∀ r, r ∉ [25, 30, 33, 34, 35, 36, 53, 54] → r ∉ [32, 34, 35, 36] →
          sk.regs r = st.regs r := fun r h h' => (hst r h).trans (e₁ r h')
      obtain ⟨m', r34, r35, r36, hf', hsteps⟩ := slotInner_spec W rd sk mem0 ip i MAPB SHB d dp
        s k hs hk hlay hinj (by rw [g 0 (by decide) (by decide), h0])
        (by rw [g 1 (by decide) (by decide), h1]) (by rw [g 2 (by decide) (by decide), h2])
        (by rw [g 8 (by decide) (by decide), h8]) (by rw [g 16 (by decide) (by decide), h16])
        (by rw [hst 32 (by decide), hreg]; simp) h34 hc h36
        (by rw [g 39 (by decide) (by decide), h39]) (by rw [g 40 (by decide) (by decide), h40])
        hmk hrow (by omega)
      exact ⟨_, _, exec_eval W rd slotInner (loopFree_seqs _ (by simp [Stmt.LoopFree])) sk,
        hsteps, ⟨m', r34, r36, hfr.trans hf'⟩, r35⟩)
    (s := s₁) ⟨by rw [hm₁, hm, innerMem_zero rd mem0 ip i MAPB SHB d dp s hs hlay hmap],
      by rw [hreg]; simp, by rw [hreg]; simp, Frame.refl _ _⟩
    (by rw [hreg]; simp)
  obtain ⟨hm₂, -, -, hf₂⟩ := hI
  have e₂ : ∀ r, r ∉ [25, 30, 33, 34, 35, 36, 53, 54] → s₂.regs r = s₁.regs r := hf₂
  have hsuf := exec_eval W rd (seqs [addR 16 16 1, subR 17 17 1])
    (loopFree_seqs _ (by simp [Stmt.LoopFree])) s₂
  set s₃ := (seqs [addR 16 16 1, subR 17 17 1]).eval W rd s₂ with hs₃
  have hk₃ : (seqs [addR 16 16 1, subR 17 17 1]).steps W rd s₂ = 2 := by
    simp [seqs, Stmt.steps]
  have r16 : s₂.regs 16 = s := by rw [e₂ 16 (by decide), e₁ 16 (by decide), h16]
  have r17 : s₂.regs 17 = dp - s := by rw [e₂ 17 (by decide), e₁ 17 (by decide), h17]
  have r1 : s₂.regs 1 = 1 := by rw [e₂ 1 (by decide), e₁ 1 (by decide), h1]
  refine ⟨s₃, 4 + (k₂ + 2), Exec.seq (hk₁ ▸ hinit) (Exec.seq hl (hk₃ ▸ hsuf)), by omega,
    ?_, ?_, ?_, ?_⟩
  · simp only [hs₃, seqs, Stmt.eval]
    rw [hm₂, innerMem_last rd mem0 ip i MAPB SHB d dp s hs hlay]
  · simp [hs₃, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, r16, r1,
      Nat.mod_eq_of_lt (show s + 1 < W by omega)]
  · simp only [hs₃, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, r17, r1]
    simp only [show (17 : ℕ) ≠ 16 by decide, ite_false, ite_true]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · intro r hr
    simp only [slotRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    have h1' : r ∉ [25, 30, 33, 34, 35, 36, 53, 54] := by simp [hr]
    have h2' : r ∉ [32, 34, 35, 36] := by simp [hr]
    simp only [hs₃, seqs, Stmt.eval, writeWord_apply, ite_eq_right hr.1, ite_eq_right hr.2.1]
    rw [e₂ r h1', e₁ r h2']

theorem exec_slotMap (s : State) (mem0 : ℕ → ℕ) (ip i MAPB SHB d dp : ℕ)
    (hlay : MAPB + dp ≤ SHB) (hmap : ∀ t < dp, mem0 (MAPB + t) = 0)
    (hsh : ∀ t < d, mem0 (SHB + t) = 0) (hm : s.mem = mem0)
    (hinj : ∀ a < d, ∀ b < d, rd .row i a = rd .row i b → a = b)
    (h0 : s.regs 0 = 0) (h1 : s.regs 1 = 1) (h2 : s.regs 2 = 2) (h8 : s.regs 8 = i)
    (h10 : s.regs 10 = d) (h11 : s.regs 11 = dp) (h44 : s.regs 44 = ip)
    (h39 : s.regs 39 = MAPB) (h40 : s.regs 40 = SHB)
    (hrow : ∀ j k, rd .row j k < W) (hW : 2 ^ d + SHB + d + dp + 2 < W) :
    ∃ s' k, Exec W rd slotMap s s' k ∧ k ≤ dp * (15 * d + 9) + 3 ∧
      s'.mem = outerMem rd mem0 ip i MAPB SHB d dp ∧ Frame s s' slotRegs := by
  have hinit := exec_eval W rd (seqs [.lit 16 0, movR 17 11])
    (loopFree_seqs _ (by simp [Stmt.LoopFree])) s
  set s₁ := (seqs [.lit 16 0, movR 17 11]).eval W rd s with hs₁
  have hk₁ : (seqs [.lit 16 0, movR 17 11]).steps W rd s = 2 := by simp [seqs, Stmt.steps]
  have hreg : ∀ r, s₁.regs r = if r = 17 then dp else if r = 16 then 0 else s.regs r := by
    intro r
    simp only [hs₁, seqs, Stmt.eval, writeWord_apply, Arithmetic.eval, h0, h11, Nat.zero_mod,
      Nat.add_zero, Nat.mod_eq_of_lt (show dp < W by omega)]
    split_ifs <;> simp_all
  have hm₁ : s₁.mem = s.mem := by simp [hs₁, seqs, Stmt.eval]
  have hout0 : outerMem rd mem0 ip i MAPB SHB d 0 = mem0 := by
    funext a
    unfold outerMem
    rw [ite_eq_right (by omega)]
    by_cases hc : SHB ≤ a ∧ a < SHB + d
    · rw [ite_eq_left hc]
      have h0a : mem0 a = 0 := by
        have := hsh (a - SHB) (by omega)
        rwa [Nat.add_sub_cancel' hc.1] at this
      rw [h0a]
      simp [shPart]
    · rw [ite_eq_right hc]
  obtain ⟨s₂, k₂, hl, hk₂, hI⟩ := exec_loop_count W rd (c := 17) (b := slotOuter)
    (fun j sj => sj.mem = outerMem rd mem0 ip i MAPB SHB d j ∧ sj.regs 16 = j ∧
      Frame s sj slotRegs) dp (15 * d + 7)
    (fun j hj sj ⟨hmj, h16, hfr⟩ hc => by
      have hst : ∀ r, r ∉ slotRegs → sj.regs r = s.regs r := hfr
      obtain ⟨st', k, hex, hk, hm', r16, r17, hf'⟩ := exec_slotOuter W rd sj mem0 ip i MAPB SHB
        d dp j hj hlay (hmap j hj) hinj (by rw [hst 0 (by decide), h0])
        (by rw [hst 1 (by decide), h1]) (by rw [hst 2 (by decide), h2])
        (by rw [hst 8 (by decide), h8]) (by rw [hst 10 (by decide), h10])
        (by rw [hst 44 (by decide), h44]) h16 hc (by rw [hst 39 (by decide), h39])
        (by rw [hst 40 (by decide), h40]) hmj hrow hW
      exact ⟨st', k, hex, hk, ⟨hm', r16, hfr.trans hf'⟩, r17⟩)
    (s := s₁) ⟨by rw [hm₁, hm, hout0], by rw [hreg]; simp,
      fun r hr => by
        simp only [slotRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [hreg]
        simp [hr]⟩
    (by rw [hreg]; simp)
  obtain ⟨hm₂, -, hf₂⟩ := hI
  refine ⟨s₂, 2 + k₂, Exec.seq (hk₁ ▸ hinit) hl, ?_, hm₂, hf₂⟩
  have : dp * (15 * d + 7 + 2) = dp * (15 * d + 9) := by ring
  omega

end Cslib.Bioinformatics.Haplotyping.CoverageMEC.Program
