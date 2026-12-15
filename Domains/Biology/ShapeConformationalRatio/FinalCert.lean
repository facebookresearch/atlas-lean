/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.CertChain
public import Domains.Biology.ShapeConformationalRatio.CertData
public import Domains.Biology.ShapeConformationalRatio.TailJ

/-! # `2.145 ≤ I(1/2) ≤ 2.155` -/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.Num

open Pv Domains.Biology.ShapeConformationalRatio.Half
    WantedExt.Biology.ShapeConformationalRatioWanted

/- The node used to bound the right tail. -/
def lq : ℤ := -830000000

/- Checks on the end nodes and on the node `lq` (see `certCheck_sound`). -/
def endsOK (l1 lend : ℤ) : Bool :=
  decide (39 * Sc ≤ (mkNode l1).y.lo) &&
  decide (99 * Sc ≤ (Pv.sub (Pv.mul cK (mkNode lend).t) cEdge).lo) &&
  decide ((mkNode lq).y.hi * 10000 ≤ 3 * Sc) &&
  decide ((Pv.mul cK (mkNode lq).t).hi ≤ 39 * Sc + cEdge.lo)

/- The whole certificate check. -/
def certCheck : Bool :=
  match runCert ((ckL0 : ℤ) - 2 ^ 31) ckBurnL ckBurnN ckLs ckLc ckBs ckBc ckSt with
  | some s => s.ok && decide (21455 * Sc ≤ s.lo * 10000) && decide (s.up * 10000 ≤ 21500 * Sc) &&
      endsOK (stOfWords (ckSt.take 7)).la s.la
  | none => false

theorem info_lower_of {a b : ℝ} (hab : a ≤ b) {L : ℝ}
    (hL : L ≤ ∫ x in (a / 2)..(b / 2), gh x ^ 2 / fh x) : L ≤ information (1 / 2) := by
  refine hL.trans ?_
  have h0 : a / 2 ≤ b / 2 := by linarith
  rw [intervalIntegral.integral_of_le h0, information_half]
  exact setIntegral_le_integral integrable_F
    (Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (fh_nonneg x))

theorem info_upper_of {a b : ℝ} (hab : a ≤ b) {U TL TR : ℝ}
    (hU : ∫ x in (a / 2)..(b / 2), gh x ^ 2 / fh x ≤ U)
    (hTL : ∫ x in Set.Iic (a / 2), gh x ^ 2 / fh x ≤ TL)
    (hTR : ∫ x in Set.Ioi (b / 2), gh x ^ 2 / fh x ≤ TR) :
    information (1 / 2) ≤ TL + U + TR := by
  have h0 : a / 2 ≤ b / 2 := by linarith
  have hsplit : ∫ x, gh x ^ 2 / fh x =
      (∫ x in Set.Iic (a / 2), gh x ^ 2 / fh x) + (∫ x in (a / 2)..(b / 2), gh x ^ 2 / fh x) +
        ∫ x in Set.Ioi (b / 2), gh x ^ 2 / fh x := by
    rw [intervalIntegral.integral_of_le h0]
    have u1 := setIntegral_union (μ := volume) (f := fun x => gh x ^ 2 / fh x)
      (Set.Iic_disjoint_Ioc le_rfl : Disjoint (Set.Iic (a / 2)) (Set.Ioc (a / 2) (b / 2)))
      measurableSet_Ioc integrable_F.integrableOn integrable_F.integrableOn
    rw [Set.Iic_union_Ioc_eq_Iic h0] at u1
    have u2 := setIntegral_union (μ := volume) (f := fun x => gh x ^ 2 / fh x)
      (Set.Iic_disjoint_Ioi le_rfl : Disjoint (Set.Iic (b / 2)) (Set.Ioi (b / 2)))
      measurableSet_Ioi integrable_F.integrableOn integrable_F.integrableOn
    rw [Set.Iic_union_Ioi, Measure.restrict_univ] at u2
    rw [u2, u1]
  rw [information_half, hsplit]
  linarith

theorem nat_add_le_of_le_sub {c a b : ℕ} (h : c ≤ a - b) (hc : 0 < c) : c + b ≤ a := by
  omega

theorem certCheck_sound (h : certCheck = true) :
    2.145 ≤ information (1 / 2) ∧ information (1 / 2) ≤ 2.155 := by
  unfold certCheck at h
  cases hc : runCert ((ckL0 : ℤ) - 2 ^ 31) ckBurnL ckBurnN ckLs ckLc ckBs ckBc ckSt with
  | none => rw [hc] at h; simp at h
  | some s =>
    rw [hc] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, endsOK] at h
    obtain ⟨⟨⟨hsok, hlo⟩, hup⟩, ⟨⟨⟨hs39, he99⟩, hy3⟩, hu39⟩⟩ := h
    obtain ⟨Ws, hWs, ⟨hA, hB, hWle, hlo', hup'⟩, hok⟩ := runCert_sound _ _ _ _ _ _ _ _ s hc
    have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
    set l1 := (stOfWords (ckSt.take 7)).la with hl1
    -- the start of the numerical range
    have hY1 : 39 ≤ Yl l1 := by
      have hn := mkNode_sound l1
      have h1 : (39 : ℝ) ≤ ((mkNode l1).y.lo : ℝ) / Sc := by
        rw [le_div_iff₀ hS]; exact_mod_cast hs39
      exact h1.trans hn.1.1
    -- the end of the numerical range
    have hWe : 99 ≤ Wl s.la := by
      have hn := mkNode_sound s.la
      have h2 := nat_add_le_of_le_sub he99 (by unfold Sc; positivity)
      have h3 : (99 : ℝ) * Sc + (cEdge.hi : ℝ) ≤ ((Pv.mul cK (mkNode s.la).t).lo : ℝ) := by
        exact_mod_cast h2
      have h4 : ((Pv.mul cK (mkNode s.la).t).lo : ℝ) / Sc ≤ sg0 / xi0 * tf (Yl s.la) :=
        (mem_mul memK hn.2.1).1
      have h5 := memEdge.2
      have h3' : (99 : ℝ) + (cEdge.hi : ℝ) / Sc ≤ ((Pv.mul cK (mkNode s.la).t).lo : ℝ) / Sc := by
        rw [← sub_nonneg]
        have e : ((Pv.mul cK (mkNode s.la).t).lo : ℝ) / Sc - (99 + (cEdge.hi : ℝ) / Sc) =
            (((Pv.mul cK (mkNode s.la).t).lo : ℝ) - 99 * Sc - cEdge.hi) / Sc := by
          field_simp; ring
        rw [e]; exact div_nonneg (by linarith) hS.le
      unfold Wl; rw [uf_eq_tf]
      linarith
    -- the node for the right tail
    have hq := mkNode_sound lq
    have hYq0 : 0 < Yl lq := Yl_pos lq
    have hYq : Yl lq ≤ 3e-4 := by
      have h1 : ((mkNode lq).y.hi : ℝ) * 10000 ≤ 3 * Sc := by exact_mod_cast hy3
      have h2 : ((mkNode lq).y.hi : ℝ) / Sc ≤ 3e-4 := by
        rw [div_le_iff₀ hS]; linarith
      exact hq.1.2.trans h2
    have hYu : uf (Yl lq) ≤ 39 := by
      have h1 : ((Pv.mul cK (mkNode lq).t).hi : ℝ) ≤ 39 * Sc + (cEdge.lo : ℝ) := by
        exact_mod_cast hu39
      have h2 : ((Pv.mul cK (mkNode lq).t).hi : ℝ) / Sc ≤ 39 + (cEdge.lo : ℝ) / Sc := by
        rw [div_le_iff₀ hS]
        have : (39 + (cEdge.lo : ℝ) / Sc) * Sc = 39 * Sc + cEdge.lo := by field_simp
        rw [this]; exact h1
      have h4 : sg0 / xi0 * tf (Yl lq) ≤ ((Pv.mul cK (mkNode lq).t).hi : ℝ) / Sc :=
        (mem_mul memK hq.2.1).2
      have h5 := memEdge.1
      rw [uf_eq_tf]
      linarith
    have hTL := TL_bound hY1
    have hTR := TR_bound (X := Wl s.la / 2) (by linarith) hYq0 hYq hYu
    have hWs2 : Ws / 2 = uf (Yl l1) / 2 := by rw [hWs]; rfl
    rw [hWs2] at hlo' hup'
    have hlo2 : (2.1455 : ℝ) ≤ (s.lo : ℝ) / Sc := by
      have : (21455 : ℝ) * Sc ≤ (s.lo : ℝ) * 10000 := by exact_mod_cast hlo
      rw [le_div_iff₀ hS]; linarith
    have hup2 : (s.up : ℝ) / Sc ≤ 2.15 := by
      have : (s.up : ℝ) * 10000 ≤ 21500 * Sc := by exact_mod_cast hup
      rw [div_le_iff₀ hS]; linarith
    have hWle' : uf (Yl l1) ≤ Wl s.la := by
      have : Wl l1 ≤ Wl s.la := hWs ▸ hWle
      exact this
    constructor
    · have := info_lower_of hWle' hlo'
      linarith
    · have := info_upper_of hWle' hup' hTL hTR
      linarith


set_option maxRecDepth 100000 in
theorem certCheck_true : certCheck = true := by decide +kernel

theorem information_half_bounds :
    2.145 ≤ information (1 / 2) ∧ information (1 / 2) ≤ 2.155 :=
  certCheck_sound certCheck_true

end Domains.Biology.ShapeConformationalRatio.Num
