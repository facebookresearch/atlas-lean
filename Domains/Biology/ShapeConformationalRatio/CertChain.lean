/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.CertBin
public import Domains.Biology.ShapeConformationalRatio.Init

/-! # Soundness of the whole certificate run -/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.Num

open Pv Domains.Biology.ShapeConformationalRatio.Half

/- Invariant of a checkpoint state. -/
def StInv (Ws : ℝ) (st : St) : Prop :=
  Pv.Mem (Aw (Wl st.la)) st.A ∧ Pv.Mem (Bw (Wl st.la)) st.B ∧ Ws ≤ Wl st.la ∧
    (st.lo : ℝ) / Sc ≤ ∫ x in (Ws / 2)..(Wl st.la / 2), gh x ^ 2 / fh x ∧
    ∫ x in (Ws / 2)..(Wl st.la / 2), gh x ^ 2 / fh x ≤ (st.up : ℝ) / Sc

theorem initSt_sound (l0 : ℤ) (hok : (initSt l0).ok = true) :
    Pv.Mem (Aw (Wl l0)) (initSt l0).A ∧ Pv.Mem (Bw (Wl l0)) (initSt l0).B := by
  simp only [initSt, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨h1, h2⟩ := hok
  have hn := mkNode_sound l0
  have hy0 : 1 + xi0 ≤ Yl l0 :=
    memXi1.2.trans ((nat_div_le h2).trans hn.1.1)
  have hy0p : 0 < Yl l0 := Yl_pos l0
  have hg : Pv.Mem (gg (Wl l0)) (Pv.div (Pv.mul (mkNode l0).y (mkNode l0).eny)
      (Pv.mul cSg (mkNode l0).t)) := by
    unfold Wl
    rw [gg_uf_eq_t hy0p]
    exact mem_div (mem_mul hn.1 hn.2.2) (mem_mul memSg hn.2.1) h1
  have hmono := gg_le_of_le hy0
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change ((0 : ℕ) : ℝ) / Sc ≤ Aw (Wl l0)
    simpa using Aw_nonneg (Wl l0)
  · exact (Aw_le_of (W := Wl l0) (G := gg (Wl l0)) (fun v hv => hmono v hv)).trans hg.2
  · change ((0 : ℕ) : ℝ) / Sc ≤ Bw (Wl l0)
    simpa using Bw_nonneg (Wl l0)
  · have := Bw_le_of (W := Wl l0) (G := gg (Wl l0)) (fun v hv => hmono v hv)
    refine this.trans ?_
    exact (mem_div hg memLam cLam_lo_pos).2


theorem runBurn_sound (ls : List ℤ) (n : ℕ) (st : St) (hA : Pv.Mem (Aw (Wl st.la)) st.A)
    (hB : Pv.Mem (Bw (Wl st.la)) st.B) (hlo : st.lo = 0) (hup : st.up = 0)
    (hok : (runBurn ls n st).ok = true) :
    StInv (Wl (runBurn ls n st).la) (runBurn ls n st) := by
  have hna := mkNode_sound st.la
  have hok' := hok
  simp only [runBurn, Bool.and_eq_true] at hok'
  obtain ⟨⟨-, hacc⟩, -⟩ := hok'
  have hinv : PSInv (Wl st.la) ∅ ⟨ls, st.la, mkNode st.la, st.A, st.B, Acc.zero⟩ :=
    ⟨hna, hA, hB, accInv_zero _, Or.inr rfl, le_rfl⟩
  obtain ⟨S', hS', -⟩ := runPanels_sound n _ ∅ hinv hacc
  obtain ⟨-, hA', hB', -⟩ := hS'
  refine ⟨hA', hB', le_rfl, ?_, ?_⟩ <;>
  · simp only [runBurn, hlo, hup]
    simp

theorem runChunk_sound {Ws : ℝ} (ls : List ℤ) (bs : List ℕ) (st : St) (hinv : StInv Ws st)
    (hok : (runChunk ls bs st).ok = true) : StInv Ws (runChunk ls bs st) := by
  obtain ⟨hA, hB, hWs, hlo, hup⟩ := hinv
  have hok' := hok
  simp only [runChunk, Bool.and_eq_true] at hok'
  obtain ⟨hr, -⟩ := hok'
  have hbin : BinInv Ws ⟨ls, st.la, mkNode st.la, st.A, st.B, Acc.zero⟩ st.lo st.up :=
    ⟨mkNode_sound st.la, hA, hB, hWs, rfl, hlo, hup⟩
  obtain ⟨⟨-, hA', hB', hWs', -, hlo', hup'⟩, -⟩ := runBinsGo_sound bs _ _ _ st.ok hbin hr
  exact ⟨hA', hB', hWs', hlo', hup'⟩

set_option linter.flexible false in
theorem verifyChunks_sound {Ws : ℝ} : ∀ (l lc b bc sts : List ℕ) (st stf : St),
    verifyChunks l lc b bc sts st = some stf → StInv Ws st → st.ok = true →
    StInv Ws stf ∧ stf.ok = true := by
  intro l
  induction l with
  | nil =>
    intro lc b bc sts st stf h hinv hok
    cases lc <;> cases b <;> cases bc <;> simp [verifyChunks] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨hinv, hok⟩
  | cons x l ih =>
    intro lc b bc sts st stf h hinv hok
    cases lc with
    | nil => simp [verifyChunks] at h
    | cons y lc =>
    cases b with
    | nil => simp [verifyChunks] at h
    | cons z b =>
    cases bc with
    | nil => simp [verifyChunks] at h
    | cons w bc =>
    simp only [verifyChunks] at h
    split_ifs at h with he
    · have hok' : (runChunk (decodeInts x y) (decodeBins z w) st).ok = true := by
        rw [he]; rfl
      exact ih lc b bc _ _ _ h (he ▸ (runChunk_sound _ _ st hinv hok')) rfl

theorem runCert_sound (l0 : ℤ) (burnL burnN : ℕ) (chL chLc chB chBc sts : List ℕ) (stf : St)
    (h : runCert l0 burnL burnN chL chLc chB chBc sts = some stf) :
    ∃ Ws, Ws = Wl (stOfWords (sts.take 7)).la ∧ StInv Ws stf ∧ stf.ok = true := by
  simp only [runCert] at h
  split_ifs at h with hb
  · have hok1 : (stOfWords (sts.take 7)).ok = true := rfl
    have hburn_ok : (runBurn (decodeInts burnL burnN) burnN (initSt l0)).ok = true := by
      rw [hb]; exact hok1
    have hinit : (initSt l0).ok = true := by
      simp only [runBurn, Bool.and_eq_true] at hburn_ok
      exact hburn_ok.1.1
    have hinit' := initSt_sound l0 hinit
    have hs := runBurn_sound (decodeInts burnL burnN) burnN (initSt l0) hinit'.1 hinit'.2 rfl rfl
      hburn_ok
    rw [hb] at hs
    exact ⟨_, rfl, verifyChunks_sound _ _ _ _ _ _ _ h hs hok1⟩

end Domains.Biology.ShapeConformationalRatio.Num
