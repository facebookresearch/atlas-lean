/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.CertSound

/-! # Soundness of the bin terms -/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.Num

open Pv Domains.Biology.ShapeConformationalRatio.Half

theorem nat_sub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]
    simp only [Nat.cast_zero, sub_nonpos]
    exact_mod_cast h

theorem abs_sub_le_absSub {x y : ℝ} {p n : Pv} (hx : Pv.Mem x p) (hy : Pv.Mem y n) :
    |x - y| ≤ (absSub p n : ℝ) / Sc := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  unfold absSub
  rw [Nat.cast_max, ← max_div_div_right hS.le]
  have h1 : ((p.hi : ℝ) - n.lo) / Sc ≤ ((p.hi - n.lo : ℕ) : ℝ) / Sc :=
    div_le_div_of_nonneg_right (nat_sub_ge _ _) hS.le
  have h2 : ((n.hi : ℝ) - p.lo) / Sc ≤ ((n.hi - p.lo : ℕ) : ℝ) / Sc :=
    div_le_div_of_nonneg_right (nat_sub_ge _ _) hS.le
  have e1 : ((p.hi : ℝ) - n.lo) / Sc = (p.hi : ℝ) / Sc - (n.lo : ℝ) / Sc := sub_div _ _ _
  have e2 : ((n.hi : ℝ) - p.lo) / Sc = (n.hi : ℝ) / Sc - (p.lo : ℝ) / Sc := sub_div _ _ _
  have m1' := le_max_left (((p.hi - n.lo : ℕ) : ℝ) / Sc) (((n.hi - p.lo : ℕ) : ℝ) / Sc)
  have m2' := le_max_right (((p.hi - n.lo : ℕ) : ℝ) / Sc) (((n.hi - p.lo : ℕ) : ℝ) / Sc)
  rw [abs_le]
  constructor
  · linarith [hx.1, hy.2]
  · linarith [hx.2, hy.1]


theorem nat_sub_le (a b : ℕ) : ((a - b : ℕ) : ℝ) ≤ max 0 ((a : ℝ) - b) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]; exact le_max_right _ _
  · rw [Nat.sub_eq_zero_of_le h]; simp

theorem mem_abs_sv {y : ℝ} {sp sn : Pv}
    (h : Sv.Mem y (Sv.sub (Sv.ofPv sp) (Sv.ofPv sn))) :
    Pv.Mem |y| ⟨absSubLo sp sn, absSub sp sn⟩ := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  obtain ⟨h1, h2⟩ := h
  dsimp only [Sv.sub, Sv.ofPv] at h1 h2
  push_cast at h1 h2
  have e1 : ((sp.lo : ℝ) - sn.hi) / Sc = (sp.lo : ℝ) / Sc - (sn.hi : ℝ) / Sc := sub_div _ _ _
  have e2 : ((sp.hi : ℝ) - sn.lo) / Sc = (sp.hi : ℝ) / Sc - (sn.lo : ℝ) / Sc := sub_div _ _ _
  refine ⟨?_, ?_⟩
  · dsimp only
    unfold absSubLo
    rw [Nat.cast_max, ← max_div_div_right hS.le]
    refine max_le ?_ ?_
    · have := div_le_div_of_nonneg_right (nat_sub_le sp.lo sn.hi) hS.le
      rw [← max_div_div_right hS.le, zero_div] at this
      refine this.trans (max_le (abs_nonneg y) (le_trans ?_ (le_abs_self y)))
      exact h1
    · have := div_le_div_of_nonneg_right (nat_sub_le sn.lo sp.hi) hS.le
      rw [← max_div_div_right hS.le, zero_div] at this
      refine this.trans (max_le (abs_nonneg y) (le_trans ?_ (neg_le_abs y)))
      have e3 : ((sn.lo : ℝ) - sp.hi) / Sc = -(((sp.hi : ℝ) - sn.lo) / Sc) := by ring
      rw [e3]
      linarith
  · dsimp only
    unfold absSub
    rw [Nat.cast_max, ← max_div_div_right hS.le]
    have f1 : ((sp.hi : ℝ) - sn.lo) / Sc ≤ ((sp.hi - sn.lo : ℕ) : ℝ) / Sc :=
      div_le_div_of_nonneg_right (nat_sub_ge _ _) hS.le
    have f2 : ((sn.hi : ℝ) - sp.lo) / Sc ≤ ((sn.hi - sp.lo : ℕ) : ℝ) / Sc :=
      div_le_div_of_nonneg_right (nat_sub_ge _ _) hS.le
    have f2' : ((sn.hi : ℝ) - sp.lo) / Sc = -(((sp.lo : ℝ) - sn.hi) / Sc) := by ring
    have m1 := le_max_left (((sp.hi - sn.lo : ℕ) : ℝ) / Sc) (((sn.hi - sp.lo : ℕ) : ℝ) / Sc)
    have m2 := le_max_right (((sp.hi - sn.lo : ℕ) : ℝ) / Sc) (((sn.hi - sp.lo : ℕ) : ℝ) / Sc)
    rw [abs_le]
    constructor
    · linarith
    · linarith

theorem mem_of_sv {x : ℝ} {p n : Pv} (h : Sv.Mem x (Sv.sub (Sv.ofPv p) (Sv.ofPv n)))
    (hx : 0 ≤ x) : Pv.Mem x (Pv.sub p n) := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  obtain ⟨h1, h2⟩ := h
  dsimp only [Sv.sub, Sv.ofPv] at h1 h2
  push_cast at h1 h2
  have e1 : ((p.lo : ℝ) - n.hi) / Sc = (p.lo : ℝ) / Sc - (n.hi : ℝ) / Sc := sub_div _ _ _
  have e2 : ((p.hi : ℝ) - n.lo) / Sc = (p.hi : ℝ) / Sc - (n.lo : ℝ) / Sc := sub_div _ _ _
  refine ⟨?_, ?_⟩
  · change (((p.lo - n.hi : ℕ)) : ℝ) / Sc ≤ x
    have := div_le_div_of_nonneg_right (nat_sub_le p.lo n.hi) hS.le
    rw [← max_div_div_right hS.le, zero_div] at this
    exact this.trans (max_le hx h1)
  · change x ≤ (((p.hi - n.lo : ℕ)) : ℝ) / Sc
    have := div_le_div_of_nonneg_right (nat_sub_ge p.hi n.lo) hS.le
    refine le_trans ?_ this
    exact h2


theorem integral_Icc_half {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in Set.Icc (a / 2) (b / 2), f x = ∫ x in (a / 2)..(b / 2), f x := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

section Bin

variable {Ys Ye : ℝ} {acc : Acc} {tS tE : Pv}

/- On a bin, `W = wp - e` with `wp` in the enclosure `btWp`. -/
theorem exists_wp (hYe : 0 < Ye) (hlt : Ye < Ys) (hS : Pv.Mem (tf Ys) tS)
    (hE : Pv.Mem (tf Ye) tE) {W : ℝ} (hW : W ∈ Set.Icc (uf Ys) (uf Ye)) :
    ∃ wp, Pv.Mem wp (btWp tS tE) ∧ W = wp - (sg0 / xi0 - mu0) := by
  obtain ⟨y, hy, rfl⟩ := exists_y_of_mem hYe hlt.le hW.1 hW.2
  refine ⟨sg0 / xi0 * tf y, ?_, by rw [uf_eq_tf]⟩
  have hy0 : 0 < y := lt_of_lt_of_le hYe hy.1
  have h1 := mem_mul memK hS
  have h2 := mem_mul memK hE
  have hk : 0 ≤ sg0 / xi0 := by norm_num
  refine mem_between h1 h2 ?_ ?_
  · exact mul_le_mul_of_nonneg_left (tf_anti hy0 hy.2) hk
  · exact mul_le_mul_of_nonneg_left (tf_anti hYe hy.1) hk



theorem psi1_bound (hYe : 0 < Ye) (hlt : Ye < Ys) (hS : Pv.Mem (tf Ys) tS)
    (hE : Pv.Mem (tf Ye) tE)
    (hC : ∀ W ∈ Set.Icc (uf Ys) (uf Ye), CrudeAt acc W) :
    ∀ W ∈ Set.Icc (uf Ys) (uf Ye), |Psi' W| ≤ ((btP1 acc tS tE).hi : ℝ) / Sc := by
  intro W hW
  obtain ⟨wp, hwp, hWe⟩ := exists_wp hYe hlt hS hE hW
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hC W hW
  have hg : Pv.Mem (gg W) (btG acc) := ⟨c1, c2⟩
  have hA : Pv.Mem (Aw W) (btA acc) := ⟨c3, c4⟩
  have hB : Pv.Mem (Bw W) (btB acc) := ⟨c5, c6⟩
  have hpos : Pv.Mem (lam0 * wp * gg W + lam0 * (sg0 / xi0 - mu0) * Aw W + lam0 * Bw W * 2)
      (btPos1 acc tS tE) := by
    have h3 := mem_mulNat (mem_mul memLam hB) 2
    push_cast at h3
    exact mem_add (mem_add (mem_mul (mem_mul memLam hwp) hg)
      (mem_mul (mem_mul memLam memEdge) hA)) h3
  have hneg : Pv.Mem (lam0 * (sg0 / xi0 - mu0) * gg W + Aw W + lam0 * wp * Aw W)
      (btNeg1 acc tS tE) :=
    mem_add (mem_add (mem_mul (mem_mul memLam memEdge) hg) hA) (mem_mul (mem_mul memLam hwp) hA)
  have e : Psi' W = (lam0 * wp * gg W + lam0 * (sg0 / xi0 - mu0) * Aw W + lam0 * Bw W * 2) -
      (lam0 * (sg0 / xi0 - mu0) * gg W + Aw W + lam0 * wp * Aw W) := by
    unfold Psi'; rw [hWe]; ring
  rw [e]
  exact abs_sub_le_absSub hpos hneg

theorem psi2_bound (hYe : 0 < Ye) (hlt : Ye < Ys) (hS : Pv.Mem (tf Ys) tS)
    (hE : Pv.Mem (tf Ye) tE)
    (hC : ∀ W ∈ Set.Icc (uf Ys) (uf Ye), CrudeAt acc W) :
    ∀ W ∈ Set.Icc (uf Ys) (uf Ye), |Psi2 W| ≤
      lam0 * ((btWmax tS tE : ℝ) / Sc) * ((acc.g1hi : ℝ) / Sc) +
        (absSub (btPos2 acc tS tE) (btNeg2 acc tS tE) : ℝ) / Sc := by
  intro W hW
  obtain ⟨wp, hwp, hWe⟩ := exists_wp hYe hlt hS hE hW
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hC W hW
  have hS' : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  have hg : Pv.Mem (gg W) (btG acc) := ⟨c1, c2⟩
  have hA : Pv.Mem (Aw W) (btA acc) := ⟨c3, c4⟩
  have hB : Pv.Mem (Bw W) (btB acc) := ⟨c5, c6⟩
  have hl2 : Pv.Mem (lam0 * lam0) btLam2 := mem_mul memLam memLam
  have hpos : Pv.Mem (lam0 * lam0 * (sg0 / xi0 - mu0) * gg W + lam0 * Aw W * 2 +
      lam0 * lam0 * wp * Aw W) (btPos2 acc tS tE) := by
    have h3 := mem_mulNat (mem_mul memLam hA) 2
    push_cast at h3
    exact mem_add (mem_add (mem_mul (mem_mul hl2 memEdge) hg) h3) (mem_mul (mem_mul hl2 hwp) hA)
  have hneg : Pv.Mem (lam0 * lam0 * wp * gg W + lam0 * lam0 * (sg0 / xi0 - mu0) * Aw W +
      lam0 * lam0 * Bw W * 2) (btNeg2 acc tS tE) := by
    have h3 := mem_mulNat (mem_mul hl2 hB) 2
    push_cast at h3
    exact mem_add (mem_add (mem_mul (mem_mul hl2 hwp) hg) (mem_mul (mem_mul hl2 memEdge) hA)) h3
  have e : Psi2 W = lam0 * W * gg' W +
      ((lam0 * lam0 * (sg0 / xi0 - mu0) * gg W + lam0 * Aw W * 2 + lam0 * lam0 * wp * Aw W) -
       (lam0 * lam0 * wp * gg W + lam0 * lam0 * (sg0 / xi0 - mu0) * Aw W +
        lam0 * lam0 * Bw W * 2)) := by
    unfold Psi2; rw [hWe]; ring
  rw [e]
  have hrest := abs_sub_le_absSub hpos hneg
  have hWabs : |W| ≤ (btWmax tS tE : ℝ) / Sc := by
    rw [hWe]
    have hwp0 := hwp.nonneg
    have he0 := memEdge.nonneg
    have h1 : wp ≤ (btWmax tS tE : ℝ) / Sc := by
      refine hwp.2.trans (nat_div_le ?_)
      exact le_max_left _ _
    have h2 : (sg0 / xi0 - mu0) ≤ (btWmax tS tE : ℝ) / Sc :=
      memEdge.2.trans (nat_div_le (le_max_right _ _))
    rw [abs_le]
    constructor <;> linarith
  have hgp : |gg' W| ≤ (acc.g1hi : ℝ) / Sc := c7
  have hlamW : |lam0 * W * gg' W| ≤ lam0 * ((btWmax tS tE : ℝ) / Sc) * ((acc.g1hi : ℝ) / Sc) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ lam0)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hWabs (by norm_num)) hgp (abs_nonneg _)
      (by positivity)
  calc _ ≤ |lam0 * W * gg' W| + _ := abs_add_le _ _
    _ ≤ _ := add_le_add hlamW hrest

theorem a1_bound (hC : ∀ W ∈ Set.Icc (uf Ys) (uf Ye), CrudeAt acc W) :
    ∀ W ∈ Set.Icc (uf Ys) (uf Ye),
      |lam0 * (gg W - Aw W)| ≤ lam0 * ((absSub (btG acc) (btA acc) : ℝ) / Sc) := by
  intro W hW
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hC W hW
  have hg : Pv.Mem (gg W) (btG acc) := ⟨c1, c2⟩
  have hA : Pv.Mem (Aw W) (btA acc) := ⟨c3, c4⟩
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ lam0)]
  exact mul_le_mul_of_nonneg_left (abs_sub_le_absSub hg hA) (by norm_num)



theorem binTerms_sound (hYe : 0 < Ye) (hlt : Ye < Ys) (hS : Pv.Mem (tf Ys) tS)
    (hE : Pv.Mem (tf Ye) tE)
    (hinv : AccInv (uf Ys) (uf Ye) (Set.Icc (uf Ys) (uf Ye)) acc)
    (hok : (binTerms acc tS tE).2.2 = true) :
    ((binTerms acc tS tE).1 : ℝ) / Sc ≤ ∫ x in (uf Ys / 2)..(uf Ye / 2), gh x ^ 2 / fh x ∧
      ∫ x in (uf Ys / 2)..(uf Ye / 2), gh x ^ 2 / fh x ≤ ((binTerms acc tS tE).2.1 : ℝ) / Sc := by
  obtain ⟨hP, hSi, hC⟩ := hinv
  simp only [binTerms, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨-, hMlo⟩, hAlo⟩ := hok
  have hab : uf Ys < uf Ye := uf_strictAnti hYe hlt
  have hS' : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  -- the width of the bin
  have hT : Pv.Mem (uf Ye - uf Ys) (btT tS tE) := by
    rw [uf_sub_eq]; exact mem_mul memK (mem_sub hE hS (tf_anti hYe hlt.le))
  -- increment of `P`
  have hx0 : 0 ≤ Pw (uf Ye) - Pw (uf Ys) := by
    have := Pw_diff_ge hab.le (Alo := 0) (fun W hW => Aw_nonneg W)
    simpa using this
  have hM0 := mem_of_sv hP hx0
  have hMlow : Pv.Mem ((uf Ye - uf Ys) * ((acc.Alo : ℝ) / Sc))
      (Pv.mul (btT tS tE) ⟨acc.Alo, acc.Alo⟩) := mem_mul hT ⟨le_rfl, le_rfl⟩
  have hMhigh : Pv.Mem ((uf Ye - uf Ys) * ((acc.Ahi : ℝ) / Sc))
      (Pv.mul (btT tS tE) ⟨acc.Ahi, acc.Ahi⟩) := mem_mul hT ⟨le_rfl, le_rfl⟩
  have hlo := Pw_diff_ge (a := uf Ys) (b := uf Ye) (Alo := (acc.Alo : ℝ) / Sc) hab.le
    (fun W hW => (hC W hW).2.2.1)
  have hhi := Pw_diff_le (a := uf Ys) (b := uf Ye) (Ahi := (acc.Ahi : ℝ) / Sc) hab.le
    (fun W hW => (hC W hW).2.2.2.1)
  have hM : Pv.Mem (Pw (uf Ye) - Pw (uf Ys)) (btM acc tS tE) :=
    mem_inter hM0 (mem_between hMlow hMhigh hlo hhi)
  have hxpos : 0 < Pw (uf Ye) - Pw (uf Ys) := by
    refine lt_of_lt_of_le ?_ hM.1
    have : (0 : ℝ) < (btM acc tS tE).lo := by exact_mod_cast hMlo
    positivity
  -- increment of `Ψ`
  have hD := mem_abs_sv hSi
  have hDD : Pv.Mem (|Psi (uf Ye) - Psi (uf Ys)| * |Psi (uf Ye) - Psi (uf Ys)|)
      (Pv.mul (btD acc) (btD acc)) := mem_mul hD hD
  have hy2 : |Psi (uf Ye) - Psi (uf Ys)| * |Psi (uf Ye) - Psi (uf Ys)| =
      (Psi (uf Ye) - Psi (uf Ys)) ^ 2 := by rw [abs_mul_abs_self]; ring
  rw [hy2] at hDD
  have hLow : Pv.Mem (4 * (Psi (uf Ye) - Psi (uf Ys)) ^ 2 / (Pw (uf Ye) - Pw (uf Ys)))
      (btLow acc tS tE) := by
    have := mem_div (mem_mulNat hDD 4) hM hMlo
    have e : 4 * (Psi (uf Ye) - Psi (uf Ys)) ^ 2 / (Pw (uf Ye) - Pw (uf Ys)) =
        (Psi (uf Ye) - Psi (uf Ys)) ^ 2 * ((4 : ℕ) : ℝ) / (Pw (uf Ye) - Pw (uf Ys)) := by
      push_cast; ring
    rw [e]; exact this
  -- oscillation of `rW`
  have hAlo' : (0 : ℝ) < (acc.Alo : ℝ) / Sc := by
    have : (0 : ℝ) < acc.Alo := by exact_mod_cast hAlo
    positivity
  have hP1 := psi1_bound hYe hlt hS hE hC
  have hP2 := psi2_bound hYe hlt hS hE hC
  have hA1 := a1_bound (Ys := Ys) (Ye := Ye) hC
  have hosc := rW_osc (a := uf Ys) (b := uf Ye) hab.le hAlo' (fun W hW => (hC W hW).2.2.1)
    hP1 hP2 hA1
  set P1 : ℝ := ((btP1 acc tS tE).hi : ℝ) / Sc with hP1def
  set P2 : ℝ := lam0 * ((btWmax tS tE : ℝ) / Sc) * ((acc.g1hi : ℝ) / Sc) +
    (absSub (btPos2 acc tS tE) (btNeg2 acc tS tE) : ℝ) / Sc with hP2def
  set A1 : ℝ := lam0 * ((absSub (btG acc) (btA acc) : ℝ) / Sc) with hA1def
  set Alo : ℝ := (acc.Alo : ℝ) / Sc with hAlodef
  have hP2m : Pv.Mem P2 (btP2 acc tS tE) := by
    refine mem_add (mem_mul (mem_mul memLam ⟨le_rfl, le_rfl⟩) ⟨le_rfl, le_rfl⟩) ⟨le_rfl, le_rfl⟩
  have hP1m : Pv.Mem P1 (btP1 acc tS tE) := ⟨le_rfl, le_rfl⟩
  have hA1m : Pv.Mem A1 (btA1 acc) := mem_mul memLam ⟨le_rfl, le_rfl⟩
  have hAm : Pv.Mem Alo (btAlo acc) := ⟨le_rfl, le_rfl⟩
  have hRm : Pv.Mem ((P2 / Alo + P1 * A1 / (Alo * Alo)) * ((2 : ℕ) : ℝ)) (btR acc tS tE) :=
    mem_mulNat (mem_add (mem_div hP2m hAm hAlo) (mem_divSq (mem_mul hP1m hA1m) hAlo)) 2
  have hρm := mem_mul hRm hT
  set ρ : ℝ := 2 * (P2 / Alo + P1 * A1 / Alo ^ 2) * (uf Ye - uf Ys) with hρdef
  have hρe : (P2 / Alo + P1 * A1 / (Alo * Alo)) * ((2 : ℕ) : ℝ) * (uf Ye - uf Ys) = ρ := by
    rw [hρdef]; push_cast; ring
  rw [hρe] at hρm
  have hρ0 : 0 ≤ ρ := hρm.nonneg
  have hρ2 := mem_mul hρm hρm
  have hUp : Pv.Mem (4 * (Psi (uf Ye) - Psi (uf Ys)) ^ 2 / (Pw (uf Ye) - Pw (uf Ys)) +
      (Pw (uf Ye) - Pw (uf Ys)) * (ρ * ρ)) (btUp acc tS tE) :=
    mem_add hLow (mem_mul hM hρ2)
  have hbl := bin_lower_W hab hxpos
  have hbu := bin_upper_W hab hxpos hρ0 hosc
  rw [integral_Icc_half hab.le] at hbl hbu
  refine ⟨?_, ?_⟩
  · exact (hLow.1).trans hbl
  · refine hbu.trans ?_
    have := hUp.2
    have e : (Pw (uf Ye) - Pw (uf Ys)) * ρ ^ 2 = (Pw (uf Ye) - Pw (uf Ys)) * (ρ * ρ) := by ring
    rw [e]; exact this



/- Invariant at bin boundaries. -/
def BinInv (Ws : ℝ) (ps : PS) (lo up : ℕ) : Prop :=
  NodeSound ps.la ps.na ∧ Pv.Mem (Aw (Wl ps.la)) ps.A ∧ Pv.Mem (Bw (Wl ps.la)) ps.B ∧
    Ws ≤ Wl ps.la ∧ ps.acc = Acc.zero ∧
    (lo : ℝ) / Sc ≤ ∫ x in (Ws / 2)..(Wl ps.la / 2), gh x ^ 2 / fh x ∧
    ∫ x in (Ws / 2)..(Wl ps.la / 2), gh x ^ 2 / fh x ≤ (up : ℝ) / Sc

theorem runBinsGo_ok_mono : ∀ (bs : List ℕ) (ps : PS) (lo up : ℕ) (ok : Bool),
    (runBinsGo bs ps lo up ok).2.2.2 = true → ok = true := by
  intro bs
  induction bs with
  | nil => intro ps lo up ok h; exact h
  | cons n bs ih =>
    intro ps lo up ok h
    have := ih _ _ _ _ h
    simp only [Bool.and_eq_true] at this
    exact this.1.1

theorem integrable_F_interval (a b : ℝ) :
    IntervalIntegrable (fun x => gh x ^ 2 / fh x) volume a b :=
  integrable_F.intervalIntegrable

theorem runBinsGo_sound {Ws : ℝ} : ∀ (bs : List ℕ) (ps : PS) (lo up : ℕ) (ok : Bool),
    BinInv Ws ps lo up → (runBinsGo bs ps lo up ok).2.2.2 = true →
    BinInv Ws (runBinsGo bs ps lo up ok).1 (runBinsGo bs ps lo up ok).2.1
      (runBinsGo bs ps lo up ok).2.2.1 ∧
    (runBinsGo bs ps lo up ok).1.ls = ps.ls.drop bs.sum ∧ bs.sum ≤ ps.ls.length := by
  intro bs
  induction bs with
  | nil =>
    intro ps lo up ok h _
    exact ⟨h, rfl, Nat.zero_le _⟩
  | cons n bs ih =>
    intro ps lo up ok h hok
    obtain ⟨hna, hA, hB, hWs, hacc0, hlo, hup⟩ := h
    have hdef : runBinsGo (n :: bs) ps lo up ok =
        runBinsGo bs { runPanels n ps with acc := Acc.zero }
          (lo + (binTerms (runPanels n ps).acc ps.na.t (runPanels n ps).na.t).1)
          (up + (binTerms (runPanels n ps).acc ps.na.t (runPanels n ps).na.t).2.1)
          (ok && (binTerms (runPanels n ps).acc ps.na.t (runPanels n ps).na.t).2.2 &&
            decide (0 < n)) := rfl
    rw [hdef] at hok ⊢
    have hok1 := runBinsGo_ok_mono bs _ _ _ _ hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1
    obtain ⟨⟨-, htt2⟩, hn⟩ := hok1
    have hacc_ok : (runPanels n ps).acc.ok = true := by
      simp only [binTerms, Bool.and_eq_true, decide_eq_true_eq] at htt2
      exact htt2.1.1
    have hinv : PSInv (Wl ps.la) ∅ ps :=
      ⟨hna, hA, hB, by rw [hacc0]; exact accInv_zero _, Or.inr rfl, le_rfl⟩
    obtain ⟨S', hS', hdrop, hlen, hW, hWlt⟩ := runPanels_sound n ps ∅ hinv hacc_ok
    have hstrict := hWlt hn
    obtain ⟨hna', hA', hB', hacc', hcov', hWs'⟩ := hS'
    have hsub : Set.Icc (Wl ps.la) (Wl (runPanels n ps).la) ⊆ S' := by
      rcases hcov' with h | h
      · exact h
      · exact absurd h (ne_of_gt hstrict)
    have hinv2 : AccInv (uf (Yl ps.la)) (uf (Yl (runPanels n ps).la))
        (Set.Icc (uf (Yl ps.la)) (uf (Yl (runPanels n ps).la))) (runPanels n ps).acc :=
      ⟨hacc'.1, hacc'.2.1, fun W hW => hacc'.2.2 W (hsub hW)⟩
    have hlt : Yl (runPanels n ps).la < Yl ps.la := by
      by_contra hcon
      have := uf_anti (Yl_pos ps.la) (not_lt.1 hcon)
      exact absurd hstrict (not_lt.2 this)
    have hbin := binTerms_sound (Yl_pos _) hlt hna.2.1 hna'.2.1 hinv2 htt2
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (integrable_F_interval (Ws / 2) (Wl ps.la / 2))
      (integrable_F_interval (Wl ps.la / 2) (Wl (runPanels n ps).la / 2))
    have hS0 : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
    have hWle : Ws ≤ Wl (runPanels n ps).la := hWs.trans hstrict.le
    have hbin' : BinInv Ws { runPanels n ps with acc := Acc.zero }
        (lo + (binTerms (runPanels n ps).acc ps.na.t (runPanels n ps).na.t).1)
        (up + (binTerms (runPanels n ps).acc ps.na.t (runPanels n ps).na.t).2.1) := by
      refine ⟨hna', hA', hB', hWle, rfl, ?_, ?_⟩
      · change _ ≤ ∫ x in (Ws / 2)..(uf (Yl (runPanels n ps).la) / 2), gh x ^ 2 / fh x
        simp only [Wl] at hlo hadd
        push_cast
        rw [add_div]
        linarith [hbin.1]
      · change ∫ x in (Ws / 2)..(uf (Yl (runPanels n ps).la) / 2), gh x ^ 2 / fh x ≤ _
        simp only [Wl] at hup hadd
        push_cast
        rw [add_div]
        linarith [hbin.2]
    obtain ⟨hres, hls, hlen2⟩ := ih _ _ _ _ hbin' hok
    refine ⟨hres, ?_, ?_⟩
    · rw [hls]
      change (runPanels n ps).ls.drop bs.sum = _
      rw [hdrop, List.drop_drop]
      simp [List.sum_cons]
    · have : (runPanels n ps).ls.length = ps.ls.length - n := by rw [hdrop]; simp
      simp only [List.sum_cons]
      change n + bs.sum ≤ _
      have h2 : bs.sum ≤ (runPanels n ps).ls.length := hlen2
      omega

end Bin

end Domains.Biology.ShapeConformationalRatio.Num
