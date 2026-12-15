/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.Cert
public import Domains.Biology.ShapeConformationalRatio.Info
public import Domains.Biology.ShapeConformationalRatio.PanelReal

/-! # Soundness of the certificate computation -/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.Num

open Pv Domains.Biology.ShapeConformationalRatio.Half

theorem memLam : Pv.Mem lam0 cLam := by
  have h : (lam0 : ℝ) = ((146797 : ℕ) : ℝ) / ((100000 : ℕ) : ℝ) := by norm_num [lam0]
  rw [h]; exact mem_const 146797 100000 (by norm_num)

theorem memXi : Pv.Mem xi0 cXi := by
  have h : (xi0 : ℝ) = ((762581 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ) := by norm_num [xi0]
  rw [h]; exact mem_const 762581 1000000 (by norm_num)

theorem memSg : Pv.Mem sg0 cSg := by
  have h : (sg0 : ℝ) = ((492536 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ) := by norm_num [sg0]
  rw [h]; exact mem_const 492536 10000000 (by norm_num)

theorem memMu : Pv.Mem mu0 cMu := by
  have h : (mu0 : ℝ) = ((395857 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ) := by norm_num [mu0]
  rw [h]; exact mem_const 395857 10000000 (by norm_num)

theorem memOne : Pv.Mem 1 cOne := mem_one

theorem cXi_lo_pos : 0 < cXi.lo := by
  unfold cXi Pv.const Sc; norm_num

theorem cSg_lo_pos : 0 < cSg.lo := by
  unfold cSg Pv.const Sc; norm_num

theorem memK : Pv.Mem (sg0 / xi0) cK := mem_div memSg memXi cXi_lo_pos

theorem cK_lo_pos : 0 < cK.lo := by
  unfold cK Pv.div cSg cXi Pv.const Sc cdiv; norm_num


/-! ### Nodes -/

/- The real coordinate of an integer node. -/
def ellR (l : ℤ) : ℝ := (l : ℝ) / 100000000

/- The node values enclose `y = e^ℓ`, `t = e^{-ξℓ}`, `e^{-y}`. -/
def NodeSound (l : ℤ) (nd : NV) : Prop :=
  Pv.Mem (Real.exp (ellR l)) nd.y ∧ Pv.Mem (tf (Real.exp (ellR l))) nd.t ∧
    Pv.Mem (Real.exp (-Real.exp (ellR l))) nd.eny

theorem tf_exp (u : ℝ) : tf (Real.exp u) = Real.exp (-(xi0 * u)) := by
  unfold tf
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1; ring

theorem mem_lAbs (l : ℤ) : Pv.Mem |ellR l| (lAbs l) := by
  have := mem_const l.natAbs 100000000 (by norm_num)
  have e : |ellR l| = ((l.natAbs : ℕ) : ℝ) / ((100000000 : ℕ) : ℝ) := by
    unfold ellR
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 100000000)]
    congr 1
    have h1 : (((l.natAbs : ℕ) : ℤ) : ℝ) = ((|l| : ℤ) : ℝ) := by rw [Int.natCast_natAbs]
    push_cast at h1
    simp
  rw [e]; exact this

theorem mkNode_sound (l : ℤ) : NodeSound l (mkNode l) := by
  unfold mkNode
  have hl := mem_lAbs l
  have hxi := mem_mul memXi hl
  split_ifs with h
  · have hab : |ellR l| = ellR l := abs_of_nonneg (by unfold ellR; positivity)
    rw [hab] at hl hxi
    have hy := expPosIv_sound hl
    refine ⟨hy, ?_, ?_⟩
    · rw [tf_exp]; exact expNegIv_sound hxi
    · exact expNegIv_sound hy
  · have hab : |ellR l| = -ellR l := abs_of_neg (by
      unfold ellR; have : (l : ℝ) < 0 := by exact_mod_cast not_le.1 h
      linarith)
    rw [hab] at hl hxi
    have hy : Pv.Mem (Real.exp (ellR l)) (expNegIv (lAbs l)) := by
      have := expNegIv_sound hl; simpa using this
    refine ⟨hy, ?_, expNegIv_sound hy⟩
    rw [tf_exp]
    have := expPosIv_sound hxi
    convert this using 2; ring


/-! ### Generic enclosure lemmas -/

theorem mem_inter {x : ℝ} {a b : Pv} (ha : Pv.Mem x a) (hb : Pv.Mem x b) :
    Pv.Mem x ⟨max a.lo b.lo, min a.hi b.hi⟩ := by
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_max, ← max_div_div_right (Nat.cast_nonneg _)]; exact max_le ha.1 hb.1
  · rw [Nat.cast_min, ← min_div_div_right (Nat.cast_nonneg _)]; exact le_min ha.2 hb.2

theorem mem_between {u v z : ℝ} {a b : Pv} (hu : Pv.Mem u a) (hv : Pv.Mem v b) (huz : u ≤ z)
    (hzv : z ≤ v) : Pv.Mem z ⟨a.lo, b.hi⟩ := ⟨hu.1.trans huz, hzv.trans hv.2⟩

theorem mem_hull_left {x : ℝ} {a b : Pv} (h : Pv.Mem x a) : Pv.Mem x (Pv.hull a b) := by
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ h.1
    exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_left _ _) (by exact_mod_cast
        Sc_pos.le)
  · refine le_trans h.2 ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) (by exact_mod_cast
        Sc_pos.le)

theorem mem_hull_right {x : ℝ} {a b : Pv} (h : Pv.Mem x b) : Pv.Mem x (Pv.hull a b) := by
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ h.1
    exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) (by exact_mod_cast
        Sc_pos.le)
  · refine le_trans h.2 ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) (by exact_mod_cast
        Sc_pos.le)

theorem mem_max {x y : ℝ} {a b : Pv} (hx : Pv.Mem x a) (hy : Pv.Mem y b) :
    Pv.Mem (max x y) ⟨max a.lo b.lo, max a.hi b.hi⟩ := by
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_max, ← max_div_div_right (Nat.cast_nonneg _)]; exact max_le_max hx.1 hy.1
  · rw [Nat.cast_max, ← max_div_div_right (Nat.cast_nonneg _)]; exact max_le_max hx.2 hy.2


/-! ### Constants -/

theorem memC1 : Pv.Mem (lam0 * (sg0 / xi0)) cC1 := mem_mul memLam memK
theorem memEdge : Pv.Mem (sg0 / xi0 - mu0) cEdge :=
  mem_sub memK memMu (by norm_num [sg0, xi0, mu0])
theorem memXi1 : Pv.Mem (1 + xi0) cXi1 := mem_add memOne memXi
theorem memLS : Pv.Mem (lam0 * sg0) cLS := mem_mul memLam memSg

theorem cLam_lo_pos : 0 < cLam.lo := by unfold cLam Pv.const Sc; norm_num

/-! ### One panel: time quantities -/

/- Real-variable form of node soundness. -/
def NSR (y : ℝ) (nd : NV) : Prop :=
  Pv.Mem y nd.y ∧ Pv.Mem (tf y) nd.t ∧ Pv.Mem (Real.exp (-y)) nd.eny

theorem uf_sub_eq (ya yb : ℝ) : uf yb - uf ya = sg0 / xi0 * (tf yb - tf ya) := by
  rw [uf_eq_tf, uf_eq_tf]; ring

section PanelSound

variable {ya yb c : ℝ} {na nb nc : NV} {A B : Pv}

theorem mem_dt (hyb : 0 < yb) (hba : yb ≤ ya) (hna : NSR ya na) (hnb : NSR yb nb) :
    Pv.Mem (tf yb - tf ya) (ppDt na nb) := mem_sub hnb.2.1 hna.2.1 (tf_anti hyb hba)

theorem mem_dy (hba : yb ≤ ya) (hna : NSR ya na) (hnb : NSR yb nb) :
    Pv.Mem (ya - yb) (ppDy na nb) := mem_sub hna.1 hnb.1 hba

theorem mem_tau (hyb : 0 < yb) (hba : yb ≤ ya) (hna : NSR ya na) (hnb : NSR yb nb) :
    Pv.Mem (uf yb - uf ya) (ppTau na nb) := by
  rw [uf_sub_eq]; exact mem_mul memK (mem_dt hyb hba hna hnb)

theorem mem_lt (hyb : 0 < yb) (hba : yb ≤ ya) (hna : NSR ya na) (hnb : NSR yb nb) :
    Pv.Mem (lam0 * (uf yb - uf ya)) (ppLt na nb) := by
  rw [uf_sub_eq]
  have := mem_mul memC1 (mem_dt hyb hba hna hnb)
  have e : lam0 * (sg0 / xi0 * (tf yb - tf ya)) = lam0 * (sg0 / xi0) * (tf yb - tf ya) := by ring
  rw [e]; exact this

theorem mem_q (hyb : 0 < yb) (hba : yb ≤ ya) (hna : NSR ya na) (hnb : NSR yb nb) :
    Pv.Mem (Real.exp (-(lam0 * (uf yb - uf ya)))) (ppQ na nb) :=
  expNegIv_sound (mem_lt hyb hba hna hnb)

theorem q_le_one (hyb : 0 < yb) (hba : yb ≤ ya) :
    Real.exp (-(lam0 * (uf yb - uf ya))) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have := uf_anti hyb hba
  have h0 : (0 : ℝ) ≤ lam0 := by norm_num
  nlinarith [mul_nonneg h0 (sub_nonneg.2 this)]

theorem mem_omq (hyb : 0 < yb) (hba : yb ≤ ya) (hna : NSR ya na) (hnb : NSR yb nb) :
    Pv.Mem (1 - Real.exp (-(lam0 * (uf yb - uf ya)))) (ppOmq na nb) :=
  mem_sub memOne (mem_q hyb hba hna hnb) (q_le_one hyb hba)



/- The true increment of `A` across the panel. -/
def PAr (ya yb : ℝ) : ℝ := Aw (uf yb) - Real.exp (-(lam0 * (uf yb - uf ya))) * Aw (uf ya)

theorem PAr_eq (hyb : 0 < yb) (hba : yb ≤ ya) :
    PAr ya yb = lam0 * Real.exp (-(lam0 * uf yb)) * ∫ y in yb..ya, Hf y := by
  unfold PAr
  have := panel_A hyb hba
  linarith

theorem mem_Ihi (hyb : 0 < yb) (hba : yb < ya) (hna : NSR ya na) (hnb : NSR yb nb)
    (hok : 0 < (Pv.add (ppDy na nb) (ppLt na nb)).lo) :
    Pv.Mem ((ya - yb) * (Real.exp (-yb) - Real.exp (-ya) * Real.exp (-(lam0 * (uf yb - uf ya)))) /
      ((ya - yb) + lam0 * (uf yb - uf ya))) (ppIhi na nb) := by
  have hq := mem_q hyb hba.le hna hnb
  have hle : Real.exp (-ya) * Real.exp (-(lam0 * (uf yb - uf ya))) ≤ Real.exp (-yb) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := uf_anti hyb hba.le
    have h0 : (0 : ℝ) ≤ lam0 := by norm_num
    nlinarith [mul_nonneg h0 (sub_nonneg.2 this)]
  exact mem_div (mem_mul (mem_dy hba.le hna hnb) (mem_sub hnb.2.2 (mem_mul hna.2.2 hq) hle))
    (mem_add (mem_dy hba.le hna hnb) (mem_lt hyb hba.le hna hnb)) hok

theorem ppDphi_lo_pos (nc : NV) : 0 < (ppDphi nc).lo := by
  change 0 < Sc + (Pv.mul cLS (Pv.div nc.t nc.y)).lo
  exact Nat.add_pos_left Sc_pos _

theorem mem_dphi (hc : 0 < c) (hnc : NSR c nc) (hcy : 0 < nc.y.lo) :
    Pv.Mem (1 + lam0 * sg0 * c ^ (-xi0 - 1)) (ppDphi nc) := by
  rw [rpow_neg_sub_one hc]
  exact mem_add memOne (mem_mul memLS (mem_div hnc.2.1 hnc.1 hcy))

theorem mem_Ilo (hyb : 0 < yb) (hbc : yb ≤ c) (hca : c ≤ ya) (hna : NSR ya na)
    (hnb : NSR yb nb) (hnc : NSR c nc) (hcy : 0 < nc.y.lo) :
    Pv.Mem (Real.exp (-c) * Real.exp (-(lam0 * (uf yb - uf c))) *
      (Real.exp ((1 + lam0 * sg0 * c ^ (-xi0 - 1)) * (c - yb)) -
        Real.exp (-((1 + lam0 * sg0 * c ^ (-xi0 - 1)) * (ya - c)))) /
      (1 + lam0 * sg0 * c ^ (-xi0 - 1))) (ppIlo na nb nc) := by
  have hc : 0 < c := lt_of_lt_of_le hyb hbc
  have hm := mem_dphi hc hnc hcy
  have hm0 : 0 < 1 + lam0 * sg0 * c ^ (-xi0 - 1) := by
    have : 0 < c ^ (-xi0 - 1) := Real.rpow_pos_of_pos hc _
    positivity
  have hH : Pv.Mem (Real.exp (-c) * Real.exp (-(lam0 * (uf yb - uf c)))) (ppHc nb nc) := by
    refine mem_mul hnc.2.2 (expNegIv_sound ?_)
    rw [uf_sub_eq]
    have := mem_mul memC1 (mem_sub hnb.2.1 hnc.2.1 (tf_anti hyb hbc))
    have e : lam0 * (sg0 / xi0 * (tf yb - tf c)) = lam0 * (sg0 / xi0) * (tf yb - tf c) := by ring
    rw [e]; exact this
  have hE1 := expPosIv_sound (mem_mul hm (mem_sub hnc.1 hnb.1 hbc))
  have hE2 := expNegIv_sound (mem_mul hm (mem_sub hna.1 hnc.1 hca))
  have hle : Real.exp (-((1 + lam0 * sg0 * c ^ (-xi0 - 1)) * (ya - c))) ≤
      Real.exp ((1 + lam0 * sg0 * c ^ (-xi0 - 1)) * (c - yb)) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : 0 ≤ (1 + lam0 * sg0 * c ^ (-xi0 - 1)) * (ya - c) :=
      mul_nonneg hm0.le (by linarith)
    have h2 : 0 ≤ (1 + lam0 * sg0 * c ^ (-xi0 - 1)) * (c - yb) :=
      mul_nonneg hm0.le (by linarith)
    linarith
  exact mem_div (mem_mul hH (mem_sub hE1 hE2 hle)) hm (ppDphi_lo_pos nc)



theorem mem_Glo (_hyb : 0 < yb) (_hba : yb ≤ ya) (hna : NSR ya na) (hnb : NSR yb nb)
    (hok : 0 < (Pv.mul cSg nb.t).lo) :
    Pv.Mem (yb * Real.exp (-ya) / (sg0 * tf yb)) (ppGlo na nb) :=
  mem_div (mem_mul hnb.1 hna.2.2) (mem_mul memSg hnb.2.1) hok

theorem mem_Ghi (_hya : 0 < ya) (hna : NSR ya na) (hnb : NSR yb nb)
    (hok : 0 < (Pv.mul cSg na.t).lo) :
    Pv.Mem (ya * Real.exp (-yb) / (sg0 * tf ya)) (ppGhi na nb) :=
  mem_div (mem_mul hna.1 hnb.2.2) (mem_mul memSg hna.2.1) hok

/- `a ≤ b` bounds of `gg` on a panel, in the form used by the split lemmas. -/
theorem gg_panel (hyb : 0 < yb) (hba : yb ≤ ya) :
    ∀ v, uf ya ≤ v → v ≤ uf ya + (uf yb - uf ya) →
      yb * Real.exp (-ya) / (sg0 * tf yb) ≤ gg v ∧ gg v ≤ ya * Real.exp (-yb) / (sg0 * tf ya) :=
  fun v h1 h2 => gg_range hyb hba h1 (by linarith)

theorem mem_PA (hyb : 0 < yb) (hbc : yb ≤ c) (hca : c ≤ ya) (hba : yb < ya)
    (hna : NSR ya na) (hnb : NSR yb nb) (hnc : NSR c nc)
    (hok : (panelStep na nb nc A B).ok = true) :
    Pv.Mem (PAr ya yb) (ppPA na nb nc) := by
  simp only [panelStep, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  have hya : 0 < ya := hyb.trans hba
  have hlam : 0 < lam0 := by norm_num
  -- the y-quadrature enclosure
  have hy : Pv.Mem (PAr ya yb) (ppPAy na nb nc) := by
    refine mem_between (mem_mul memLam (mem_Ilo hyb hbc hca hna hnb hnc h2))
      (mem_mul memLam (mem_Ihi hyb hba hna hnb h1)) ?_ ?_
    · rw [PAr_eq hyb hba.le]
      refine le_trans (le_of_eq ?_) (quad_lower hyb hba.le hbc hca)
      ring
    · rw [PAr_eq hyb hba.le]
      refine le_trans (quad_upper hyb hba) (le_of_eq ?_)
      ring
  have hg : Pv.Mem (PAr ya yb) (ppPAg na nb) := by
    have hb := Aw_split_bounds (a := uf ya) (τ := uf yb - uf ya)
      (glo := yb * Real.exp (-ya) / (sg0 * tf yb)) (ghi := ya * Real.exp (-yb) / (sg0 * tf ya))
      (sub_nonneg.2 (uf_anti hyb hba.le)) (gg_panel hyb hba.le)
    rw [show uf ya + (uf yb - uf ya) = uf yb by ring] at hb
    exact mem_between (mem_mul (mem_Glo hyb hba.le hna hnb h3) (mem_omq hyb hba.le hna hnb))
      (mem_mul (mem_Ghi hya hna hnb h4) (mem_omq hyb hba.le hna hnb)) hb.1 hb.2
  exact mem_inter hy hg

/- The true increment of `B` across the panel. -/
def PBr (ya yb : ℝ) : ℝ :=
  Bw (uf yb) - Real.exp (-(lam0 * (uf yb - uf ya))) * (Bw (uf ya) + (uf yb - uf ya) * Aw (uf ya))

theorem mem_EB (hyb : 0 < yb) (hba : yb ≤ ya) (hna : NSR ya na) (hnb : NSR yb nb) :
    Pv.Mem ((1 - Real.exp (-(lam0 * (uf yb - uf ya))) * (1 + lam0 * (uf yb - uf ya))) / lam0)
      (ppEB na nb) := by
  have hq := mem_q hyb hba hna hnb
  have hle : Real.exp (-(lam0 * (uf yb - uf ya))) * (1 + lam0 * (uf yb - uf ya)) ≤ 1 := by
    set x := lam0 * (uf yb - uf ya) with hx
    have h := Real.add_one_le_exp x
    have hpos := Real.exp_pos (-x)
    have : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left (show 1 + x ≤ Real.exp x by linarith) hpos.le]
  exact mem_div (mem_sub memOne (mem_mul hq (mem_add memOne (mem_lt hyb hba hna hnb))) hle)
    memLam cLam_lo_pos

theorem mem_PB (hyb : 0 < yb) (hba : yb ≤ ya) (hna : NSR ya na) (hnb : NSR yb nb)
    (h3 : 0 < (Pv.mul cSg nb.t).lo) (h4 : 0 < (Pv.mul cSg na.t).lo) :
    Pv.Mem (PBr ya yb) (ppPB na nb) := by
  have hya : 0 < ya := lt_of_lt_of_le hyb hba
  have hb := Bw_split_bounds (a := uf ya) (τ := uf yb - uf ya)
    (glo := yb * Real.exp (-ya) / (sg0 * tf yb)) (ghi := ya * Real.exp (-yb) / (sg0 * tf ya))
    (sub_nonneg.2 (uf_anti hyb hba)) (gg_panel hyb hba)
  rw [show uf ya + (uf yb - uf ya) = uf yb by ring] at hb
  have hEB := mem_EB hyb hba hna hnb
  exact mem_between (mem_mul (mem_hull_left (mem_Glo hyb hba hna hnb h3)) hEB)
    (mem_mul (mem_hull_right (mem_Ghi hya hna hnb h4)) hEB) hb.1 hb.2



/- What a panel step certifies. -/
def PSound (ya yb : ℝ) (po : PO) : Prop :=
  Pv.Mem (Aw (uf yb)) po.A ∧ Pv.Mem (Bw (uf yb)) po.B ∧
  Sv.Mem (Pw (uf yb) - Pw (uf ya)) (Sv.sub (Sv.ofPv po.dPpos) (Sv.ofPv po.dPneg)) ∧
  Sv.Mem (Psi (uf yb) - Psi (uf ya)) (Sv.sub (Sv.ofPv po.dSpos) (Sv.ofPv po.dSneg)) ∧
  Pv.Mem (uf yb - uf ya) po.tau ∧
  ∀ W ∈ Set.Icc (uf ya) (uf yb),
    (po.glo.lo : ℝ) / Sc ≤ gg W ∧ gg W ≤ (po.ghi.hi : ℝ) / Sc ∧
    (po.Alo : ℝ) / Sc ≤ Aw W ∧ Aw W ≤ (po.Ahi : ℝ) / Sc ∧
    (po.Blo : ℝ) / Sc ≤ Bw W ∧ Bw W ≤ (po.Bhi : ℝ) / Sc ∧
    |gg' W| ≤ (po.g1hi.hi : ℝ) / Sc

theorem panelStep_sound (hyb : 0 < yb) (hbc : yb ≤ c) (hca : c ≤ ya) (hba : yb < ya)
    (hna : NSR ya na) (hnb : NSR yb nb) (hnc : NSR c nc)
    (hok : (panelStep na nb nc A B).ok = true)
    (hA : Pv.Mem (Aw (uf ya)) A) (hB : Pv.Mem (Bw (uf ya)) B) :
    PSound ya yb (panelStep na nb nc A B) := by
  have hok' := hok
  simp only [panelStep, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok'
  have hya : 0 < ya := hyb.trans hba
  have hq := mem_q hyb hba.le hna hnb
  have hτ := mem_tau hyb hba.le hna hnb
  have hPA := mem_PA hyb hbc hca hba hna hnb hnc hok
  have hPB := mem_PB hyb hba.le hna hnb h3 h4
  have hω := mem_omq hyb hba.le hna hnb
  have hNA := mem_mul hω hA
  have hNB := mem_mul hω hB
  set q := Real.exp (-(lam0 * (uf yb - uf ya))) with hqdef
  have hAeq : Aw (uf yb) = q * Aw (uf ya) + PAr ya yb := by unfold PAr; ring
  have hBeq : Bw (uf yb) = q * Bw (uf ya) +
      (q * ((uf yb - uf ya) * Aw (uf ya)) + PBr ya yb) := by
    unfold PBr; ring
  have hglo := mem_Glo hyb hba.le hna hnb h3
  have hghi := mem_Ghi hya hna hnb h4
  refine ⟨?_, ?_, ?_, ?_, hτ, ?_⟩
  · rw [hAeq]; exact mem_add (mem_mul hq hA) hPA
  · rw [hBeq]; exact mem_add (mem_mul hq hB) (mem_add (mem_mul hq (mem_mul hτ hA)) hPB)
  · -- the increment of `P`
    have hdG : Pv.Mem (Real.exp (-yb) - Real.exp (-ya)) (Pv.sub nb.eny na.eny) :=
      mem_sub hnb.2.2 hna.2.2 (Real.exp_le_exp.2 (by linarith))
    have e : Pw (uf yb) - Pw (uf ya) =
        (Real.exp (-yb) - Real.exp (-ya)) + (1 - q) * Aw (uf ya) / lam0 - PAr ya yb / lam0 := by
      unfold Pw
      rw [Gc_uf hyb, Gc_uf hya]
      have : Aw (uf yb) = q * Aw (uf ya) + PAr ya yb := hAeq
      rw [this]; ring
    rw [e]
    exact Sv.mem_sub (Sv.mem_ofPv (mem_add hdG (mem_div hNA memLam cLam_lo_pos)))
      (Sv.mem_ofPv (mem_div hPA memLam cLam_lo_pos))
  · -- the increment of `Ψ`
    have hWp := mem_mul memK hnb.2.1
    have hWp' : sg0 / xi0 * tf yb = uf yb + (sg0 / xi0 - mu0) := by rw [uf_eq_tf]; ring
    have e : Psi (uf yb) - Psi (uf ya) =
        ((sg0 / xi0 * tf yb) * PAr ya yb + (sg0 / xi0 - mu0) * ((1 - q) * Aw (uf ya)) +
          ((uf yb - uf ya) * Aw (uf ya) + ((1 - q) * Bw (uf ya)) * 2)) -
        (((sg0 / xi0 * tf yb) * ((1 - q) * Aw (uf ya)) + (sg0 / xi0 - mu0) * PAr ya yb) +
          (q * ((uf yb - uf ya) * Aw (uf ya)) + PBr ya yb) * 2) := by
      rw [hWp']
      unfold Psi PAr PBr
      ring
    rw [e]
    exact Sv.mem_sub
      (Sv.mem_ofPv (mem_add (mem_add (mem_mul hWp hPA) (mem_mul memEdge hNA))
        (mem_add (mem_mul hτ hA) (mem_mulNat hNB 2))))
      (Sv.mem_ofPv (mem_add (mem_add (mem_mul hWp hNA) (mem_mul memEdge hPA))
        (mem_mulNat (mem_add (mem_mul hq (mem_mul hτ hA)) hPB) 2)))
  · intro W hW
    have hb : ∀ v, uf ya ≤ v → v ≤ uf yb →
        yb * Real.exp (-ya) / (sg0 * tf yb) ≤ gg v ∧
          gg v ≤ ya * Real.exp (-yb) / (sg0 * tf ya) :=
      fun v h1 h2 => gg_panel hyb hba.le v h1 (by linarith)
    have hgW := hb W hW.1 hW.2
    obtain ⟨hAl, hAu⟩ := Apart_lower hW.1 hW.2 hb
    have hBl := Bpart_lower hW.1 hW.2
    have hgh0 : 0 ≤ ya * Real.exp (-yb) / (sg0 * tf ya) := by
      have := tf_pos hya
      positivity
    have hBu := Bpart_bound hW.1 hW.2 hgh0 (fun v h1 h2 => (hb v h1 h2).2)
    rw [← hqdef] at hAl hAu hBl
    have hS : (0 : ℝ) ≤ Sc := by exact_mod_cast Sc_pos.le
    refine ⟨hglo.1.trans hgW.1, hgW.2.trans hghi.2, ?_, ?_, ?_, ?_, ?_⟩
    · refine le_trans ?_ hAl
      change ((min A.lo (Pv.add (Pv.mul (ppOmq na nb) (ppGlo na nb)) (Pv.mul (ppQ na nb) A)).lo : ℕ)
          : ℝ) / Sc ≤ _
      rw [Nat.cast_min, ← min_div_div_right (Nat.cast_nonneg _)]
      refine min_le_min hA.1 ?_
      have := (mem_add (mem_mul hω hglo) (mem_mul hq hA)).1
      refine this.trans (le_of_eq ?_)
      ring
    · refine hAu.trans ?_
      change _ ≤ ((max A.hi (Pv.add (Pv.mul (ppOmq na nb) (ppGhi na nb))
          (Pv.mul (ppQ na nb) A)).hi : ℕ) : ℝ) / Sc
      rw [Nat.cast_max, ← max_div_div_right (Nat.cast_nonneg _)]
      refine max_le_max hA.2 ?_
      have := (mem_add (mem_mul hω hghi) (mem_mul hq hA)).2
      refine le_trans (le_of_eq ?_) this
      ring
    · refine le_trans ?_ hBl
      exact (mem_mul hq hB).1
    · refine hBu.trans ?_
      have hm := mem_add hB (mem_add (mem_mul hτ hA)
        (mem_mul hghi (mem_divNat (mem_mul memLam (mem_mul hτ hτ)) (by norm_num : 0 < 2))))
      refine le_trans (le_of_eq ?_) hm.2
      push_cast
      ring
    · obtain ⟨y, hy, rfl⟩ := exists_y_of_mem hyb hba.le hW.1 hW.2
      refine (abs_gg'_uf_le hyb hy.1 hy.2).trans ?_
      exact (mem_div (mem_mul hghi (mem_max hna.1 memXi1)) (mem_mul memSg hna.2.1) h4).2

end PanelSound


/-! ### Accumulators over several panels -/

theorem nat_div_le {a b : ℕ} (h : a ≤ b) : (a : ℝ) / Sc ≤ (b : ℝ) / Sc :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by exact_mod_cast Sc_pos.le)

/- The crude bounds recorded in an accumulator hold at `W`. -/
def CrudeAt (acc : Acc) (W : ℝ) : Prop :=
  (acc.glo : ℝ) / Sc ≤ gg W ∧ gg W ≤ (acc.ghi : ℝ) / Sc ∧
  (acc.Alo : ℝ) / Sc ≤ Aw W ∧ Aw W ≤ (acc.Ahi : ℝ) / Sc ∧
  (acc.Blo : ℝ) / Sc ≤ Bw W ∧ Bw W ≤ (acc.Bhi : ℝ) / Sc ∧
  |gg' W| ≤ (acc.g1hi : ℝ) / Sc

/- Invariant of an accumulator after panels from `Ws` to `Wc`, crude bounds valid on `S`. -/
def AccInv (Ws Wc : ℝ) (S : Set ℝ) (acc : Acc) : Prop :=
  Sv.Mem (Pw Wc - Pw Ws) (Sv.sub (Sv.ofPv acc.dPpos) (Sv.ofPv acc.dPneg)) ∧
  Sv.Mem (Psi Wc - Psi Ws) (Sv.sub (Sv.ofPv acc.dSpos) (Sv.ofPv acc.dSneg)) ∧
  ∀ W ∈ S, CrudeAt acc W

theorem sv_acc {x y : ℝ} {p1 n1 p2 n2 : Pv} (hx : Sv.Mem x (Sv.sub (Sv.ofPv p1) (Sv.ofPv n1)))
    (hy : Sv.Mem y (Sv.sub (Sv.ofPv p2) (Sv.ofPv n2))) :
    Sv.Mem (x + y) (Sv.sub (Sv.ofPv (Pv.add p1 p2)) (Sv.ofPv (Pv.add n1 n2))) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  dsimp only [Sv.sub, Sv.ofPv, Pv.add] at *
  push_cast at *
  have e1 : ((p1.lo : ℝ) + p2.lo - ((n1.hi : ℝ) + n2.hi)) / Sc =
      ((p1.lo : ℝ) - n1.hi) / Sc + ((p2.lo : ℝ) - n2.hi) / Sc := by ring
  have e2 : ((p1.hi : ℝ) + p2.hi - ((n1.lo : ℝ) + n2.lo)) / Sc =
      ((p1.hi : ℝ) - n1.lo) / Sc + ((p2.hi : ℝ) - n2.lo) / Sc := by ring
  refine ⟨?_, ?_⟩ <;> dsimp only <;> push_cast
  · rw [e1]; linarith
  · rw [e2]; linarith

set_option exponentiation.threshold 500 in
theorem accInv_zero (Ws : ℝ) : AccInv Ws Ws ∅ Acc.zero := by
  refine ⟨?_, ?_, fun W hW => absurd hW (Set.notMem_empty W)⟩ <;>
  · simp [Sv.Mem, Sv.sub, Sv.ofPv, Acc.zero, Pv.zero]

theorem accInv_step {Ws Wc Wn : ℝ} {S : Set ℝ} {acc : Acc} {po : PO} {ya yb : ℝ} {ok : Bool}
    (hWc : Wc = uf ya) (hWn : Wn = uf yb) (hacc : AccInv Ws Wc S acc) (hpo : PSound ya yb po) :
    AccInv Ws Wn (S ∪ Set.Icc Wc Wn) (stepAcc acc po ok) := by
  subst hWc hWn
  obtain ⟨hP, hS, hC⟩ := hacc
  obtain ⟨-, -, hPo, hSo, -, hCo⟩ := hpo
  refine ⟨?_, ?_, ?_⟩
  · have := sv_acc hP hPo
    rw [show Pw (uf ya) - Pw Ws + (Pw (uf yb) - Pw (uf ya)) = Pw (uf yb) - Pw Ws by ring] at this
    exact this
  · have := sv_acc hS hSo
    have e : Psi (uf ya) - Psi Ws + (Psi (uf yb) - Psi (uf ya)) = Psi (uf yb) - Psi Ws := by ring
    rw [e] at this
    exact this
  · intro W hW
    rcases hW with hW | hW
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hC W hW
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (nat_div_le (min_le_left _ _)).trans h1
      · exact h2.trans (nat_div_le (le_max_left _ _))
      · exact (nat_div_le (min_le_left _ _)).trans h3
      · exact h4.trans (nat_div_le (le_max_left _ _))
      · exact (nat_div_le (min_le_left _ _)).trans h5
      · exact h6.trans (nat_div_le (le_max_left _ _))
      · exact h7.trans (nat_div_le (le_max_left _ _))
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hCo W hW
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (nat_div_le (min_le_right _ _)).trans h1
      · exact h2.trans (nat_div_le (le_max_right _ _))
      · exact (nat_div_le (min_le_right _ _)).trans h3
      · exact h4.trans (nat_div_le (le_max_right _ _))
      · exact (nat_div_le (min_le_right _ _)).trans h5
      · exact h6.trans (nat_div_le (le_max_right _ _))
      · exact h7.trans (nat_div_le (le_max_right _ _))


/-! ### Chains of panels -/

/- The real `y`-coordinate of an integer node. -/
def Yl (l : ℤ) : ℝ := Real.exp (ellR l)

/- The `W`-coordinate of an integer node. -/
def Wl (l : ℤ) : ℝ := uf (Yl l)

theorem Yl_pos (l : ℤ) : 0 < Yl l := Real.exp_pos _

theorem Yl_lt {la lb : ℤ} (h : lb < la) : Yl lb < Yl la := by
  unfold Yl ellR
  refine Real.exp_lt_exp.2 ?_
  have : (lb : ℝ) < la := by exact_mod_cast h
  linarith

theorem Wl_lt {la lb : ℤ} (h : lb < la) : Wl la < Wl lb :=
  uf_strictAnti (Yl_pos lb) (Yl_lt h)

/- Coverage: `S` contains `[Ws, Wc]`, or the interval is trivial. -/
def Cov (Ws Wc : ℝ) (S : Set ℝ) : Prop := Set.Icc Ws Wc ⊆ S ∨ Wc = Ws

/- Invariant of the panel runner. -/
def PSInv (Ws : ℝ) (S : Set ℝ) (ps : PS) : Prop :=
  NodeSound ps.la ps.na ∧ Pv.Mem (Aw (Wl ps.la)) ps.A ∧ Pv.Mem (Bw (Wl ps.la)) ps.B ∧
    AccInv Ws (Wl ps.la) S ps.acc ∧ Cov Ws (Wl ps.la) S ∧ Ws ≤ Wl ps.la

theorem stepP_ok_mono (ps : PS) : (stepP ps).acc.ok = true → ps.acc.ok = true := by
  obtain ⟨ls, la, na, A, B, acc⟩ := ps
  cases ls with
  | nil => simp [stepP]
  | cons lb ls =>
    simp only [stepP, stepAcc, Bool.and_eq_true]
    exact fun h => h.1

theorem runPanels_ok_mono (n : ℕ) :
    ∀ ps : PS, (runPanels n ps).acc.ok = true → ps.acc.ok = true := by
  induction n with
  | zero => intro ps h; exact h
  | succ n ih => intro ps h; exact stepP_ok_mono ps (ih _ h)

theorem stepP_sound {Ws : ℝ} {S : Set ℝ} (ps : PS) (h : PSInv Ws S ps)
    (hok : (stepP ps).acc.ok = true) :
    ∃ lb ls', ps.ls = lb :: ls' ∧ (stepP ps).ls = ls' ∧ lb < ps.la ∧ (stepP ps).la = lb ∧
      PSInv Ws (S ∪ Set.Icc (Wl ps.la) (Wl (stepP ps).la)) (stepP ps) := by
  obtain ⟨ls, la, na, A, B, acc⟩ := ps
  obtain ⟨hna, hA, hB, hacc, hcov, hWs⟩ := h
  cases ls with
  | nil => simp [stepP] at hok
  | cons lb ls =>
    simp only [stepP, stepAcc, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨-, ⟨⟨hlt, hev⟩, hpo⟩⟩ := hok
    refine ⟨lb, ls, rfl, rfl, hlt, rfl, ?_⟩
    have hsum : la + lb = 2 * ((la + lb) / 2) := by omega
    have hlcr : ellR ((la + lb) / 2) = (ellR la + ellR lb) / 2 := by
      unfold ellR
      have : ((la + lb : ℤ) : ℝ) = 2 * (((la + lb) / 2 : ℤ) : ℝ) := by exact_mod_cast hsum
      push_cast at this
      linarith
    have hlbr : ellR lb < ellR la := by
      unfold ellR
      have : (lb : ℝ) < la := by exact_mod_cast hlt
      linarith
    have h1 : Yl lb ≤ Yl ((la + lb) / 2) := by
      unfold Yl; exact Real.exp_le_exp.2 (by rw [hlcr]; linarith)
    have h2 : Yl ((la + lb) / 2) ≤ Yl la := by
      unfold Yl; exact Real.exp_le_exp.2 (by rw [hlcr]; linarith)
    have hs := panelStep_sound (c := Yl ((la + lb) / 2)) (Yl_pos lb) h1 h2 (Yl_lt hlt) hna
      (mkNode_sound lb) (mkNode_sound ((la + lb) / 2)) hpo hA hB
    have hlt' := Wl_lt hlt
    refine ⟨mkNode_sound lb, hs.1, hs.2.1, accInv_step rfl rfl hacc hs, ?_, ?_⟩
    · rcases hcov with hc | hc
      · left
        intro x hx
        by_cases hxl : x ≤ Wl la
        · exact Or.inl (hc ⟨hx.1, hxl⟩)
        · exact Or.inr ⟨le_of_not_ge hxl, hx.2⟩
      · left
        intro x hx
        exact Or.inr ⟨hc.trans_le hx.1, hx.2⟩
    · exact hWs.trans hlt'.le


theorem runPanels_sound {Ws : ℝ} (n : ℕ) : ∀ (ps : PS) (S : Set ℝ), PSInv Ws S ps →
    (runPanels n ps).acc.ok = true →
    ∃ S', PSInv Ws S' (runPanels n ps) ∧ (runPanels n ps).ls = ps.ls.drop n ∧
      n ≤ ps.ls.length ∧ Wl ps.la ≤ Wl (runPanels n ps).la ∧
      (0 < n → Wl ps.la < Wl (runPanels n ps).la) := by
  induction n with
  | zero =>
    intro ps S h _
    exact ⟨S, h, rfl, Nat.zero_le _, le_rfl, fun h => absurd h (lt_irrefl _)⟩
  | succ n ih =>
    intro ps S h hok
    have hok1 : (stepP ps).acc.ok = true := runPanels_ok_mono n _ hok
    obtain ⟨lb, ls', hls, hls2, hlt, hla, hinv⟩ := stepP_sound ps h hok1
    obtain ⟨S', hS', hdrop, hlen, hW, hWlt⟩ := ih (stepP ps) _ hinv hok
    have hstrict : Wl ps.la < Wl (stepP ps).la := by
      rw [hla]; exact Wl_lt hlt
    refine ⟨S', hS', ?_, ?_, ?_, fun _ => lt_of_lt_of_le hstrict hW⟩
    · change (runPanels n (stepP ps)).ls = _
      rw [hdrop, hls2, hls]; rfl
    · rw [hls2] at hlen; rw [hls]; simpa using hlen
    · exact hstrict.le.trans hW

end Domains.Biology.ShapeConformationalRatio.Num
