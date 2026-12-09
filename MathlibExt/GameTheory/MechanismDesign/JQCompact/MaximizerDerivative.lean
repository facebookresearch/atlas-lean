/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQCompact.MaximizerAtom
public import MathlibExt.GameTheory.MechanismDesign.HullRaiseKink
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! # The right derivative of the receipt at the binding price is zero

The family of `JQCompact.Chop`: base curves `rᵢ` continuous and concave on `[0, 1]` with
`rᵢ(0) ≥ 0`, nondecreasing on `[0, aᵢ]` and linear from `(aᵢ, rᵢ(aᵢ))` to `(1, 0)`, `0 < aᵢ < 1`
(the shape of Lemma 2), a special buyer with endpoint revenue `r₀ ≥ 0`, and parameters
`xᵢ = (cᵢ, dᵢ)`. The instance at `x` is `chopLaws x`: the value law of `(r₀ + ∑ dᵢ)(1 - q)` and the
value laws of `hullChop rᵢ aᵢ cᵢ dᵢ`. `F(p)` denotes the expected receipt of the common posted
price `p`, `∫ anonymousReceipt p ∂(Measure.pi (chopLaws x))`; (C0) is `F(p) ≤ 1` at every finite
price `p > 1`. Prices `β` below are finite; nothing is assumed or concluded about `β = ∞`. The
strict endpoint-revenue condition `(r₀ + ∑ dᵢ) + ∑ᵢ gᵢ(0) < 1` (`gᵢ = hullChop rᵢ aᵢ cᵢ dᵢ`) is a
separate hypothesis wherever it is used, not part of (C0).

* `hasDerivWithinAt_zero_of_isLexMax`: at the maximizer, with `F(β) = 1` at a finite `β > 1`,
  `F < 1` above `β` and the strict endpoint condition, `HasDerivWithinAt F 0 (Ici β) β`. Above `β`
  every buyer sells along a rational formula (`sellers_of_isLexMax`,
  `pos_intercept_of_seller_of_isLexMax`), so `F` has a right derivative `d ≤ 0` there; `d < 0` is
  excluded by the second bullet for a kinked seller and otherwise by a finite price just below `β`
  with receipt above `1`. The conclusion is a derivative statement, not a consequence of upper
  semicontinuity or of `β` being the last binding price alone.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, §4.3, Case I.2 and Definition 2 (`∂₊AP(β) = 0`).
-/

open MeasureTheory Set Filter Topology Asymptotics
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.JQCompact

variable {n : ℕ} {r : Fin n → ℝ → ℝ} {a : Fin n → ℝ} {r₀ : ℝ}

/-- Selling probabilities are antitone in the price. -/
private lemma sellQuantile_anti {f : ℝ → ℝ} (h0 : 0 ≤ f 0) {p p' : ℝ} (hpp : p ≤ p') :
    sellQuantile f p' ≤ sellQuantile f p :=
  csSup_le_csSup (bddAbove_sellSet p) ⟨0, zero_mem_sellSet h0 p'⟩ fun _ hq =>
    ⟨hq.1, le_trans (mul_le_mul_of_nonneg_right hpp hq.1.1) hq.2⟩

private theorem prod_sub_prod_le_sum : ∀ {n : ℕ} (x y : Fin n → ℝ), (∀ i, 0 ≤ y i) →
    (∀ i, y i ≤ x i) → (∀ i, x i ≤ 1) → ∏ i, x i - ∏ i, y i ≤ ∑ i, (x i - y i)
  | 0, _, _, _, _, _ => by simp
  | n + 1, x, y, hy, hyx, hx1 => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have ih := prod_sub_prod_le_sum (fun i => x i.succ) (fun i => y i.succ) (fun i => hy _)
      (fun i => hyx _) (fun i => hx1 _)
    have hX : ∏ i : Fin n, x i.succ ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => (hy _).trans (hyx _)) (fun i _ => hx1 _)
    have hY : 0 ≤ ∏ i : Fin n, y i.succ := Finset.prod_nonneg fun i _ => hy _
    have h0 := hy 0
    have h01 := hyx 0
    have hx0 := hx1 0
    have hS : 0 ≤ ∑ i : Fin n, (x i.succ - y i.succ) :=
      Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hyx _)
    have e : x 0 * ∏ i : Fin n, x i.succ - y 0 * ∏ i : Fin n, y i.succ =
        (x 0 - y 0) * ∏ i : Fin n, x i.succ +
          y 0 * (∏ i : Fin n, x i.succ - ∏ i : Fin n, y i.succ) := by
      ring
    have h1 := mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr h01)
    have h2 := mul_le_mul_of_nonneg_left ih h0
    have h3 : y 0 * ∑ i : Fin n, (x i.succ - y i.succ) ≤ ∑ i : Fin n, (x i.succ - y i.succ) := by
      nlinarith
    linarith

/-- The receipt when buyer `j` sells with probability `c_j/(p - m_j)`. -/
private noncomputable def ratAP {N : ℕ} (c m : Fin N → ℝ) (p : ℝ) : ℝ :=
  p * (1 - ∏ j, (1 - c j / (p - m j)))

private lemma differentiableAt_ratAP {N : ℕ} (c m : Fin N → ℝ) {β : ℝ} (hm : ∀ j, m j < β) :
    DifferentiableAt ℝ (ratAP c m) β := by
  have hfac : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      DifferentiableAt ℝ (fun p : ℝ => 1 - c j / (p - m j)) β := by
    intro j _
    have hne : β - m j ≠ 0 := sub_ne_zero.mpr (hm j).ne'
    have hd : DifferentiableAt ℝ (fun p : ℝ => p - m j) β :=
      differentiableAt_id.sub (differentiableAt_const (m j))
    have hq : DifferentiableAt ℝ (fun p : ℝ => c j / (p - m j)) β :=
      (differentiableAt_const (c j)).div hd hne
    exact (differentiableAt_const (1 : ℝ)).sub hq
  have hprod : DifferentiableAt ℝ (fun p : ℝ => ∏ j, (1 - c j / (p - m j))) β :=
    DifferentiableAt.fun_finsetProd hfac
  have hall : DifferentiableAt ℝ (fun p : ℝ => p * (1 - ∏ j, (1 - c j / (p - m j)))) β :=
    differentiableAt_id.mul ((differentiableAt_const (1 : ℝ)).sub hprod)
  exact hall

/-- The receipt of curve laws in closed form. -/
private lemma receipt_eq {N : ℕ} (rr : Fin N → ℝ → ℝ) (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i))
    (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1)) (h0 : ∀ i, 0 ≤ rr i 0) (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) =
      p * (1 - ∏ i, (1 - sellQuantile (rr i) p)) := by
  rw [expectedAnonymousRevenue_eq]
  congr 2
  exact Finset.prod_congr rfl fun i _ => by rw [valueLaw_real_Iio (hr i) (hc i) (h0 i) p]

/-- **B1.** If every buyer sells `c_j/(p - m_j)` at all prices `p ≥ β`, with `m_j < β`, the
receipt has a right derivative at `β`: that of the rational formula. -/
private lemma hasDerivWithinAt_receipt_of_rational {N : ℕ} {rr : Fin N → ℝ → ℝ}
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) {c m : Fin N → ℝ} {β : ℝ} (hm : ∀ j, m j < β)
    (hform : ∀ j, ∀ p ≥ β, sellQuantile (rr j) p = c j / (p - m j)) :
    HasDerivWithinAt (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)))
      (deriv (ratAP c m) β) (Ici β) β := by
  have hd : HasDerivAt (ratAP c m) (deriv (ratAP c m) β) β :=
    (differentiableAt_ratAP c m hm).hasDerivAt
  have heq : ∀ p, β ≤ p →
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) = ratAP c m p := by
    intro p hp
    have h' : ∀ j, sellQuantile (rr j) p = c j / (p - m j) := fun j => hform j p hp
    rw [receipt_eq rr hr hc h0]
    unfold ratAP
    simp only [h']
  exact (hd.hasDerivWithinAt (s := Ici β)).congr (fun p hp => heq p hp) (heq β le_rfl)

private lemma jq_Ici_diff_singleton (β : ℝ) : Ici β \ {β} = Ioi β := by
  ext p
  simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
  constructor
  · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 (Ne.symm h2)
  · intro h; exact ⟨h.le, h.ne'⟩

/-- **B2.** A right derivative at a point that weakly maximizes the function on the right is
`≤ 0`. -/
private theorem deriv_nonpos_of_max {f : ℝ → ℝ} {β d : ℝ} (hd : HasDerivWithinAt f d (Ici β) β)
    (hmax : ∀ p > β, f p ≤ f β) : d ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have ht := hasDerivWithinAt_iff_tendsto_slope.mp hd
  rw [jq_Ici_diff_singleton] at ht
  have hev : ∀ᶠ p in 𝓝[>] β, d / 2 < slope f β p := ht.eventually_const_lt (half_lt_self hpos)
  obtain ⟨p, hslope, hp⟩ := (hev.and (self_mem_nhdsWithin : Ioi β ∈ 𝓝[>] β)).exists
  rw [slope_def_field] at hslope
  have hpβ : 0 < p - β := sub_pos.mpr hp
  have hle : (f p - f β) / (p - β) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [hmax p hp]) hpβ.le
  linarith [half_pos hpos]

private lemma rational_form_of_seller {g : ℝ → ℝ} {β m : ℝ} (hgc : ConcaveOn ℝ (Icc 0 1) g)
    (hgcont : ContinuousOn g (Icc 0 1)) (hg0nn : 0 ≤ g 0) (hg1 : g 1 = 0) (hβ0 : 0 < β)
    (hQ : 0 < sellQuantile g β) (hm : ∀ q ∈ Icc 0 (sellQuantile g β), g q = g 0 + m * q)
    (htf : ∀ p > β, (valueLaw g).real (Iio p) = 1 - g 0 / (p - m)) (hg0 : 0 < g 0) :
    m < β ∧ ∀ p ≥ β, sellQuantile g p = g 0 / (p - m) := by
  have hβQ : β * sellQuantile g β = g 0 + m * sellQuantile g β := mul_sellQuantile_eq_of_affine
    hgcont hg0nn hg1
    hβ0 hQ hm
  have hmβ : m < β := by
    by_contra hge
    push Not at hge
    have : β * sellQuantile g β ≤ m * sellQuantile g β := mul_le_mul_of_nonneg_right hge hQ.le
    linarith
  refine ⟨hmβ, fun p hp => ?_⟩
  rcases eq_or_lt_of_le hp with heq | hlt
  · rw [← heq, eq_div_iff (sub_ne_zero.mpr hmβ.ne')]
    linear_combination hβQ
  · have h := htf p hlt
    rw [valueLaw_real_Iio hgc hgcont hg0nn] at h
    linarith

private lemma rational_form_of_nonseller {g : ℝ → ℝ} {β : ℝ} (hc : ContinuousOn g (Icc 0 1))
    (hg0 : 0 ≤ g 0) (hQ : ¬ 0 < sellQuantile g β) :
    ∀ p ≥ β, sellQuantile g p = 0 / (p - 0) := by
  intro p hp
  rw [zero_div]
  have h1 : sellQuantile g p ≤ sellQuantile g β :=
    csSup_le_csSup (bddAbove_sellSet β) ⟨0, zero_mem_sellSet hg0 p⟩ fun _ hq =>
      ⟨hq.1, le_trans (mul_le_mul_of_nonneg_right hp hq.1.1) hq.2⟩
  have h2 : 0 ≤ sellQuantile g p := (sellQuantile_mem hc hg0 p).1.1
  push Not at hQ
  linarith

private lemma rat_gap {c Q m β p ε : ℝ} (hcQ : c = Q * (β - m)) (hQ : 0 ≤ Q) (hε : 0 < ε)
    (hD : (β - m) / 2 ≤ p - m) (hβm : m < β) (hp : p ≤ β) :
    0 ≤ c / (p - m) - (c + ε * Q) / (p - m + ε) ∧
      c / (p - m) - (c + ε * Q) / (p - m + ε) ≤ ε * Q * (β - p) / ((β - m) ^ 2 / 4) := by
  have hD0 : 0 < p - m := by linarith
  have hDε : 0 < p - m + ε := by linarith
  have key : c / (p - m) - (c + ε * Q) / (p - m + ε) =
      ε * Q * (β - p) / ((p - m) * (p - m + ε)) := by
    rw [div_sub_div _ _ hD0.ne' hDε.ne']
    congr 1
    rw [hcQ]; ring
  have hnum : 0 ≤ ε * Q * (β - p) := mul_nonneg (mul_nonneg hε.le hQ) (by linarith)
  rw [key]
  refine ⟨div_nonneg hnum (mul_pos hD0 hDε).le, ?_⟩
  have hβm' : 0 < β - m := by linarith
  have hsq : 0 < (β - m) ^ 2 / 4 := by positivity
  have hden : (β - m) ^ 2 / 4 ≤ (p - m) * (p - m + ε) := by
    have h1 : (β - m) ^ 2 / 4 ≤ (p - m) * (p - m) := by
      have h0' : 0 ≤ (β - m) / 2 := by linarith
      have := mul_le_mul hD hD h0' hD0.le
      nlinarith
    nlinarith
  exact div_le_div_of_nonneg_left hnum hsq hden

/-- **B4.** A negative right derivative of the rational formula contradicts feasibility below
`β`. -/
private theorem neg_deriv_infeasible {N : ℕ} {rr : Fin N → ℝ → ℝ}
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ j, 0 ≤ rr j 0) {β : ℝ}
    (hβ : 1 < β) {c m Q : Fin N → ℝ} (hm : ∀ j, m j < β) (hQ0 : ∀ j, 0 ≤ Q j)
    (hQ1 : ∀ j, Q j < 1) (hcQ : ∀ j, c j = Q j * (β - m j))
    (hform : ∀ j, ∀ p ≥ β, sellQuantile (rr j) p = c j / (p - m j))
    (hlow : ∀ ε > 0, ∀ᶠ p in 𝓝[<] β, ∀ j,
      (c j + ε * Q j) / (p - m j + ε) ≤ sellQuantile (rr j) p)
    (hAPβ : ∫ v, anonymousReceipt β v ∂Measure.pi (fun i => valueLaw (rr i)) = 1)
    (hfeas : ∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) ≤ 1)
    (hd : deriv (ratAP c m) β < 0) : False := by
  set d0 := deriv (ratAP c m) β with hd0def
  have hβ0 : 0 < β := by linarith
  have hφd : HasDerivAt (ratAP c m) d0 β := (differentiableAt_ratAP c m hm).hasDerivAt
  have hφβ : ratAP c m β = 1 := by
    rw [← hAPβ, receipt_eq rr hr hc h0]
    have h' : ∀ j, sellQuantile (rr j) β = c j / (β - m j) := fun j => hform j β le_rfl
    unfold ratAP
    simp only [h']
  -- the left slope
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (show β ∉ Iio β from lt_irrefl β)).mp
    (hφd.hasDerivWithinAt (s := Iio β))
  have hslope : ∀ᶠ p in 𝓝[<] β, slope (ratAP c m) β p < d0 / 2 :=
    ht.eventually (gt_mem_nhds (by linarith))
  -- constants
  set C := ∑ j, Q j / ((β - m j) ^ 2 / 4) with hCdef
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => div_nonneg (hQ0 j) (by
    have : 0 < β - m j := by linarith [hm j]
    positivity)
  set ε := (-d0) / (4 * β * (C + 1)) with hεdef
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hεC : β * (ε * C) ≤ -d0 / 4 := by
    have hpos : 0 < 4 * β * (C + 1) := by positivity
    have hε' : ε * (4 * β * (C + 1)) = -d0 := div_mul_cancel₀ _ hpos.ne'
    nlinarith [mul_nonneg hε.le hβ0.le]
  -- thresholds
  have hthr : ∀ j, ∀ᶠ p in 𝓝[<] β, (β + m j) / 2 < p ∧ m j + c j < p := by
    intro j
    have h1 : (β + m j) / 2 < β := by linarith [hm j]
    have h2 : m j + c j < β := by
      rw [hcQ j]
      have : 0 < β - m j := by linarith [hm j]
      nlinarith [hQ1 j]
    filter_upwards [Ioo_mem_nhdsLT h1, Ioo_mem_nhdsLT h2] with p hp1 hp2
    exact ⟨hp1.1, hp2.1⟩
  have hone : ∀ᶠ p in 𝓝[<] β, 1 < p := by
    filter_upwards [Ioo_mem_nhdsLT hβ] with p hp
    exact hp.1
  obtain ⟨p, ⟨⟨⟨hsl, hall⟩, hp1⟩, hlowp⟩, hpβ⟩ :=
    ((((hslope.and (eventually_all.mpr hthr)).and hone).and (hlow ε hε)).and
      (self_mem_nhdsWithin : Iio β ∈ 𝓝[<] β)).exists
  have hpβ' : p < β := hpβ
  have hpβ0 : 0 < β - p := by linarith
  -- per-buyer facts at `p`
  have hgap : ∀ j, 0 ≤ c j / (p - m j) - (c j + ε * Q j) / (p - m j + ε) ∧
      c j / (p - m j) - (c j + ε * Q j) / (p - m j + ε) ≤
        ε * Q j * (β - p) / ((β - m j) ^ 2 / 4) := fun j =>
    rat_gap (hcQ j) (hQ0 j) hε (by linarith [(hall j).1]) (hm j) hpβ'.le
  have hy1 : ∀ j, c j / (p - m j) ≤ 1 := fun j => by
    have hpos : 0 < p - m j := by linarith [(hall j).1, hm j]
    rw [div_le_one hpos]; linarith [(hall j).2]
  have hc0 : ∀ j, 0 ≤ c j := fun j => by
    rw [hcQ j]; exact mul_nonneg (hQ0 j) (by linarith [hm j])
  have hq0 : ∀ j, 0 ≤ (c j + ε * Q j) / (p - m j + ε) := fun j =>
    div_nonneg (by have := hc0 j; have := mul_nonneg hε.le (hQ0 j); linarith)
      (by linarith [(hall j).1, hm j])
  have hs1 : ∀ j, sellQuantile (rr j) p ≤ 1 := fun j =>
    csSup_le ⟨0, zero_mem_sellSet (h0 j) p⟩ fun _ hq => hq.1.2
  -- `AP(p) ≥ p (1 - ∏ (1 - q_j))`
  have hAPq : p * (1 - ∏ j, (1 - (c j + ε * Q j) / (p - m j + ε))) ≤
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) := by
    rw [receipt_eq rr hr hc h0]
    refine mul_le_mul_of_nonneg_left (sub_le_sub_left (Finset.prod_le_prod₀
      (fun j _ => sub_nonneg.mpr (hs1 j)) (fun j _ => by linarith [hlowp j])) 1) (by linarith)
  -- the product gap
  have hprod : ∏ j, (1 - (c j + ε * Q j) / (p - m j + ε)) - ∏ j, (1 - c j / (p - m j)) ≤
      ∑ j, ((1 - (c j + ε * Q j) / (p - m j + ε)) - (1 - c j / (p - m j))) :=
    prod_sub_prod_le_sum (fun j => 1 - (c j + ε * Q j) / (p - m j + ε))
      (fun j => 1 - c j / (p - m j)) (fun j => by linarith [hy1 j])
      (fun j => by linarith [(hgap j).1]) (fun j => by linarith [hq0 j])
  have hsum : ∑ j, ((1 - (c j + ε * Q j) / (p - m j + ε)) - (1 - c j / (p - m j))) ≤
      ε * (β - p) * C := by
    calc ∑ j, ((1 - (c j + ε * Q j) / (p - m j + ε)) - (1 - c j / (p - m j)))
        = ∑ j, (c j / (p - m j) - (c j + ε * Q j) / (p - m j + ε)) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j, ε * Q j * (β - p) / ((β - m j) ^ 2 / 4) :=
          Finset.sum_le_sum fun j _ => (hgap j).2
      _ = ε * (β - p) * C := by
          rw [hCdef, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  -- the rational formula just below `β`
  have hφlow : 1 + (-d0 / 2) * (β - p) < ratAP c m p := by
    have h := hsl
    rw [slope_def_field, hφβ] at h
    have hneg : p - β < 0 := by linarith
    rw [div_lt_iff_of_neg hneg] at h
    linarith
  have hφp : ratAP c m p = p * (1 - ∏ j, (1 - c j / (p - m j))) := rfl
  -- combine
  have hcomb := mul_le_mul_of_nonneg_left (hprod.trans hsum) (by linarith : (0 : ℝ) ≤ p)
  have e1 : p * (1 - ∏ j, (1 - (c j + ε * Q j) / (p - m j + ε))) =
      p * (1 - ∏ j, (1 - c j / (p - m j))) -
        p * (∏ j, (1 - (c j + ε * Q j) / (p - m j + ε)) - ∏ j, (1 - c j / (p - m j))) := by
    ring
  have h3 : p * (ε * C) ≤ -d0 / 4 :=
    (mul_le_mul_of_nonneg_right hpβ'.le (mul_nonneg hε.le hC)).trans hεC
  have h4 : p * (ε * (β - p) * C) = (β - p) * (p * (ε * C)) := by ring
  have h5 : (β - p) * (p * (ε * C)) ≤ (β - p) * (-d0 / 4) := mul_le_mul_of_nonneg_left h3 hpβ0.le
  have h6 : 0 < (-d0 / 4) * (β - p) := mul_pos (by linarith) hpβ0
  have : 1 < ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) := by
    rw [hφp] at hφlow
    linarith
  linarith [hfeas p hp1]

/-- A seller without a kink sells at least `(g(0) + εQ)/(p - m + ε)` just below `β`. -/
private theorem lower_of_noKink {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f) (h0 : 0 ≤ f 0)
    {β Q m : ℝ}
    (hQ : Q ∈ Ioo (0 : ℝ) 1) (hsell : sellQuantile f β = Q)
    (haff : ∀ q ∈ Icc 0 Q, f q = f 0 + m * q) (hβQ : β * Q = f 0 + m * Q) (hmβ : m < β)
    (hnk : ¬ rightSlope f Q < m) :
    ∀ ε > 0, ∀ᶠ p in 𝓝[<] β, (f 0 + ε * Q) / (p - m + ε) ≤ sellQuantile f p := by
  intro ε hε
  have hle : rightSlope f Q ≤ m := by
    have h := le_support hf hQ (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    rw [haff Q ⟨hQ.1.le, le_rfl⟩] at h
    have h1 : rightSlope f Q * Q ≤ m * Q := by linarith
    exact le_of_mul_le_mul_right h1 hQ.1
  have heq : rightSlope f Q = m := le_antisymm hle (not_lt.mp hnk)
  have hder : HasDerivWithinAt f m (Ioi Q) Q := heq ▸ hasDerivWithinAt_rightSlope
    (hf.subset Ioc_subset_Icc_self (convex_Ioc 0 1)) hQ
  have hlo := (hasDerivWithinAt_iff_isLittleO.mp hder).bound hε
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hlo
  have hu' : Q < u := hu
  have hbound : ∀ q ∈ Ioo Q u, f Q + (m - ε) * (q - Q) ≤ f q := by
    intro q hq
    have h' : ‖f q - f Q - (q - Q) • m‖ ≤ ε * ‖q - Q‖ := hsub hq
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_pos (sub_pos.mpr hq.1)] at h'
    linarith [(abs_le.mp h').1]
  have hnum : f 0 + ε * Q = Q * (β - m + ε) := by linarith
  have hden : β - m + ε ≠ 0 := by linarith
  have htend : Tendsto (fun p : ℝ => (f 0 + ε * Q) / (p - m + ε)) (𝓝 β) (𝓝 Q) := by
    have hcont : ContinuousAt (fun p : ℝ => (f 0 + ε * Q) / (p - m + ε)) β :=
      continuousAt_const.div ((continuousAt_id.sub continuousAt_const).add continuousAt_const)
        hden
    have h := hcont.tendsto
    have hval : (f 0 + ε * Q) / (β - m + ε) = Q := by
      rw [hnum, mul_div_assoc, div_self hden, mul_one]
    rwa [hval] at h
  have hev1 : ∀ᶠ p in 𝓝[<] β, (f 0 + ε * Q) / (p - m + ε) < min u 1 :=
    (htend.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (lt_min hu' hQ.2))
  have hev2 : ∀ᶠ p in 𝓝[<] β, m - ε < p := by
    filter_upwards [Ioo_mem_nhdsLT (by linarith : m - ε < β)] with p hp
    exact hp.1
  filter_upwards [hev1, hev2, self_mem_nhdsWithin] with p h1 h2 h3
  have hpβ : p < β := h3
  have hpos : 0 < p - m + ε := by linarith
  set qp := (f 0 + ε * Q) / (p - m + ε) with hqpdef
  have hqQ : Q ≤ qp := by
    rw [hqpdef, le_div_iff₀ hpos, hnum]
    have := mul_le_mul_of_nonneg_left (by linarith : p - m + ε ≤ β - m + ε) hQ.1.le
    linarith
  have hq1 : qp ≤ 1 := (h1.trans_le (min_le_right _ _)).le
  have hqu : qp < u := h1.trans_le (min_le_left _ _)
  rcases eq_or_lt_of_le hqQ with hEq | hLt
  · rw [← hEq, ← hsell]; exact sellQuantile_anti h0 hpβ.le
  · refine le_csSup (bddAbove_sellSet p) ⟨⟨by linarith [hQ.1], hq1⟩, ?_⟩
    have hb := hbound qp ⟨hLt, hqu⟩
    rw [haff Q ⟨hQ.1.le, le_rfl⟩] at hb
    have hid : qp * (p - m + ε) = f 0 + ε * Q := div_mul_cancel₀ _ hpos.ne'
    have e1 : f 0 + ε * Q + (m - ε) * qp = p * qp := by linear_combination (-1 : ℝ) * hid
    have e2 : f 0 + m * Q + (m - ε) * (qp - Q) = f 0 + ε * Q + (m - ε) * qp := by ring
    change p * qp ≤ f qp
    linarith

/-- The equal-revenue buyer sells at least `(b + εQ₀)/(p + b + ε)`, `Q₀ = b/(β + b)`, below `β`. -/
private theorem lower_equalRevenue {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 < β) :
    ∀ ε > 0, ∀ᶠ p in 𝓝[<] β, (b + ε * (b / (β + b))) / (p - -b + ε) ≤
      sellQuantile (fun q => b * (1 - q)) p := by
  intro ε hε
  filter_upwards [Ioo_mem_nhdsLT hβ] with p hp
  rw [sellQuantile_equalRevenue hb hp.1, sub_neg_eq_add]
  set Q := b / (β + b) with hQdef
  have hβb : 0 < β + b := by linarith
  have hpb : 0 < p + b := by linarith [hp.1]
  have hQ0 : 0 ≤ Q := div_nonneg hb hβb.le
  have hQb : Q * (β + b) = b := div_mul_cancel₀ _ hβb.ne'
  have hle : Q * (p + b) ≤ b := by
    have := mul_le_mul_of_nonneg_left (by linarith [hp.2] : p + b ≤ β + b) hQ0
    linarith
  rw [div_le_div_iff₀ (by linarith) hpb]
  have k1 : (b + ε * Q) * (p + b) = b * (p + b) + ε * (Q * (p + b)) := by ring
  have k2 : b * (p + b + ε) = b * (p + b) + ε * b := by ring
  rw [k1, k2]
  linarith [mul_le_mul_of_nonneg_left hle hε.le]

/-- A buyer with `c = 0`, `Q = 0` trivially satisfies the lower bound. -/
private theorem lower_nonseller {f : ℝ → ℝ} (h0 : 0 ≤ f 0) {β : ℝ} :
    ∀ ε > 0, ∀ᶠ p in 𝓝[<] β, (0 + ε * 0) / (p - 0 + ε) ≤ sellQuantile f p := fun _ _ =>
  Filter.Eventually.of_forall fun p => by
    rw [mul_zero, add_zero, zero_div]
    exact le_csSup (bddAbove_sellSet p) (zero_mem_sellSet h0 p)

/-- **The right derivative of the receipt at the binding price is zero.** Let base curves `r i`
be concave and continuous on `[0, 1]` with `r i 0 ≥ 0`, `a i ∈ (0, 1)`, monotone on `[0, a i]`,
and linear `r i (a i) * (1 - q) / (1 - a i)` on `[a i, 1]`. Given `r₀ ≥ 0`, `IsLexMax r a r₀ x`,
strict endpoint sum `(r₀ + ∑ i, (x i).2) + ∑ i, g_i(0) < 1` (where `g_i = hullChop (r i) (a i)
(x i).1 (x i).2`), and a finite price `β > 1` where the independent-buyer expected anonymous
receipt `F(p) = ∫ v, anonymousReceipt p v ∂Measure.pi (chopLaws r a r₀ x)` satisfies `F(β) = 1`
and `F(p) < 1` for every `p > β`, `F` has right derivative `0` at `β` (`HasDerivWithinAt F 0
(Ici β) β`).

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Case I.2 and Definition
2 (`∂₊AP(β) = 0`). -/
theorem hasDerivWithinAt_zero_of_isLexMax
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i)) (hc : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ r i 0) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (hmono : ∀ i, MonotoneOn (r i) (Icc 0 (a i)))
    (hlin : ∀ i, ∀ q ∈ Icc (a i) 1, r i q = r i (a i) * (1 - q) / (1 - a i))
    (hr₀ : 0 ≤ r₀) {x : Fin n → ℝ × ℝ} (hmax : IsLexMax r a r₀ x)
    (htail : (r₀ + ∑ i, (x i).2) + ∑ i, hullChop (r i) (a i) (x i).1 (x i).2 0 < 1) {β : ℝ}
    (hβ : 1 < β)
    (hbind : ∫ v, anonymousReceipt β v
      ∂Measure.pi (fun j => (chopLaws r a r₀ x j : Measure ℝ)) = 1)
    (hstrict : ∀ p > β, ∫ v, anonymousReceipt p v
      ∂Measure.pi (fun j => (chopLaws r a r₀ x j : Measure ℝ)) < 1) :
    HasDerivWithinAt (fun p => ∫ v, anonymousReceipt p v
      ∂Measure.pi (fun j => (chopLaws r a r₀ x j : Measure ℝ))) 0 (Ici β) β := by
  have hbox : ∀ i, r i 0 ≤ (x i).1 ∧ 0 ≤ (x i).2 ∧ (x i).2 ≤ (x i).1 ∧ (x i).1 ≤ r i (a i) :=
    fun i => ⟨(hmax.1.1.1 i).1, (hmax.1.1.1 i).2.1, (hmax.1.1.1 i).2.2, hmax.1.2 i⟩
  have hsh := fun i => hullChop_shape (hr i) (hc i) (h0 i) (ha i).1 (ha i).2 (hmono i) (hlin i)
    (hbox i).1 (hbox i).2.2.2 (hbox i).2.2.1
  have hβ0 : 0 < β := by linarith
  set b := r₀ + ∑ i, (x i).2 with hbdef
  have hb : 0 ≤ b := add_nonneg hr₀ (Finset.sum_nonneg fun i _ => (hbox i).2.1)
  set gs : Fin n → ℝ → ℝ := fun i => hullChop (r i) (a i) (x i).1 (x i).2 with hgs
  set rr : Fin (n + 1) → ℝ → ℝ := Fin.cons (fun q => b * (1 - q)) gs with hrr
  have hrrp : ∀ j, ConcaveOn ℝ (Icc 0 1) (rr j) ∧ ContinuousOn (rr j) (Icc 0 1) ∧
      0 ≤ rr j 0 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [hrr, Fin.cons_zero]
      exact ⟨concaveOn_mul_one_sub b, by fun_prop, by simpa using hb⟩
    · simp only [hrr, Fin.cons_succ]; exact ⟨(hsh i).1, (hsh i).2.1, (hsh i).2.2.2.1⟩
  have hlaw : (fun j => (chopLaws r a r₀ x j : Measure ℝ)) = fun j => valueLaw (rr j) := by
    funext j
    refine Fin.cases rfl (fun i => rfl) j
  have hsum : ∑ j, rr j 0 < 1 := by
    rw [Fin.sum_univ_succ]
    simp only [hrr, Fin.cons_zero, Fin.cons_succ, sub_zero, mul_one]
    exact htail
  have hfeas : ∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi (fun j => valueLaw (rr j)) ≤ 1 :=
    fun p hp => by rw [← hlaw]; exact hmax.1.1.2 p hp
  have hlawsell : ∀ i, (0 < sellQuantile (gs i) β) ↔ (valueLaw (gs i)).real (Iio β) < 1 :=
    fun i => by
      rw [valueLaw_real_Iio (hsh i).1 (hsh i).2.1 (hsh i).2.2.2.1]; constructor <;> intro h <;>
        linarith
  have hpos : ∀ i, 0 < sellQuantile (gs i) β → 0 < gs i 0 := fun i hQ =>
    pos_intercept_of_seller_of_isLexMax hr hc h0 ha hmono hlin hr₀ hmax htail hβ hbind hstrict
      ((hlawsell i).1 hQ)
  rw [hlaw] at hbind hstrict
  rw [hlaw]
  -- per-buyer data for the original buyers
  have hdata : ∀ i : Fin n, ∃ ci mi Qi : ℝ, mi < β ∧ 0 ≤ Qi ∧ Qi < 1 ∧ ci = Qi * (β - mi) ∧
      sellQuantile (gs i) β = Qi ∧ (∀ p ≥ β, sellQuantile (gs i) p = ci / (p - mi)) ∧
      ((0 < Qi ∧ ci = gs i 0 ∧ (x i).1 < r i (a i) ∧
        (∀ q ∈ Icc 0 Qi, gs i q = gs i 0 + mi * q)) ∨ (Qi = 0 ∧ ci = 0)) := by
    intro i
    obtain ⟨hgc, hgcont, hg0, hg0nn, hgmono, hglin⟩ := hsh i
    have hg1 : gs i 1 = 0 := by
      simp only [hgs]; rw [hglin 1 ⟨(ha i).2.le, le_rfl⟩]; ring
    by_cases hQ : 0 < sellQuantile (gs i) β
    · obtain ⟨hcap, m, hm1, hm, htf⟩ := sellers_of_isLexMax hr hc h0 ha hmono hlin hr₀ hmax hβ
        (fun p hp => by rw [hlaw]; exact hstrict p hp) htail ((hlawsell i).1 hQ)
      have hg0' : 0 < gs i 0 := hpos i hQ
      obtain ⟨hmβ, hform⟩ := rational_form_of_seller hgc hgcont hg0nn hg1 hβ0 hQ hm htf hg0'
      have hβQ := mul_sellQuantile_eq_of_affine hgcont hg0nn hg1 hβ0 hQ hm
      have hQle := (sellQuantile_mem hgcont hg0nn β).1.2
      have hQ1 : sellQuantile (gs i) β < 1 := by
        refine lt_of_le_of_ne hQle fun h1 => ?_
        have htop : gs i 1 = gs i 0 + m * 1 := hm 1 ⟨zero_le_one, h1.ge⟩
        rw [hg1] at htop
        linarith only [htop, hg0', hm1]
      refine ⟨gs i 0, m, sellQuantile (gs i) β, hmβ, hQ.le, hQ1, ?_, rfl, hform,
        Or.inl ⟨hQ, rfl, hcap, hm⟩⟩
      linear_combination (-1 : ℝ) * hβQ
    · refine ⟨0, 0, 0, hβ0, le_rfl, one_pos, by ring, ?_, fun p hp => ?_, Or.inr ⟨rfl, rfl⟩⟩
      · have h1 := (sellQuantile_mem hgcont hg0nn β).1.1
        push Not at hQ
        exact le_antisymm hQ h1
      · have := rational_form_of_nonseller hgcont hg0nn hQ p hp
        simpa using this
  choose cs ms Qs hms hQs0 hQs1 hcQs hsell hforms hcase using hdata
  set Q₀ := b / (β + b) with hQ₀def
  have hβb : 0 < β + b := by linarith
  set c : Fin (n + 1) → ℝ := Fin.cons b cs with hcdef
  set m : Fin (n + 1) → ℝ := Fin.cons (-b) ms with hmdef
  set Q : Fin (n + 1) → ℝ := Fin.cons Q₀ Qs with hQdef
  have hm : ∀ j, m j < β := fun j => Fin.cases (by simp only [hmdef, Fin.cons_zero]; linarith)
    (fun i => by simp only [hmdef, Fin.cons_succ]; exact hms i) j
  have hQ0 : ∀ j, 0 ≤ Q j := fun j => Fin.cases (by
    simp only [hQdef, Fin.cons_zero]; exact div_nonneg hb hβb.le)
    (fun i => by simp only [hQdef, Fin.cons_succ]; exact hQs0 i) j
  have hQ1 : ∀ j, Q j < 1 := fun j => Fin.cases (by
    simp only [hQdef, Fin.cons_zero]; rw [div_lt_one hβb]; linarith)
    (fun i => by simp only [hQdef, Fin.cons_succ]; exact hQs1 i) j
  have hcQ : ∀ j, c j = Q j * (β - m j) := fun j => Fin.cases (by
    simp only [hcdef, hQdef, hmdef, Fin.cons_zero, sub_neg_eq_add]
    exact (div_mul_cancel₀ _ hβb.ne').symm)
    (fun i => by simp only [hcdef, hQdef, hmdef, Fin.cons_succ]; exact hcQs i) j
  have hform : ∀ j, ∀ p ≥ β, sellQuantile (rr j) p = c j / (p - m j) := fun j => Fin.cases
    (fun p hp => by
      simp only [hrr, hcdef, hmdef, Fin.cons_zero]
      rw [sellQuantile_equalRevenue hb (by linarith), sub_neg_eq_add])
    (fun i p hp => by
      simp only [hrr, hcdef, hmdef, Fin.cons_succ]
      exact hforms i p hp) j
  have hd := hasDerivWithinAt_receipt_of_rational (fun j => (hrrp j).1) (fun j => (hrrp j).2.1)
    (fun j => (hrrp j).2.2) hm hform
  have hdle : deriv (ratAP c m) β ≤ 0 :=
    deriv_nonpos_of_max hd fun p hp => (hstrict p hp).le.trans hbind.ge
  have hdge : ¬ deriv (ratAP c m) β < 0 := by
    intro hneg
    by_cases hkink : ∃ i : Fin n, 0 < Qs i ∧ rightSlope (gs i) (Qs i) < ms i
    · obtain ⟨i, hQi, hki⟩ := hkink
      rcases hcase i with ⟨-, hci, hcap, haff⟩ | ⟨hQz, -⟩
      · obtain ⟨hgc, hgcont, hg0, hg0nn, hgmono, hglin⟩ := hsh i
        have hg1 : gs i 1 = 0 := by
          simp only [hgs]; rw [hglin 1 ⟨(ha i).2.le, le_rfl⟩]; ring
        have hQi1 : Qs i ∈ Ioo (0 : ℝ) 1 := ⟨hQi, hQs1 i⟩
        have hβQ : β * Qs i = gs i 0 + ms i * Qs i := by
          rw [← hsell i]
          exact mul_sellQuantile_eq_of_affine hgcont hg0nn hg1 hβ0 (by rw [hsell i]; exact hQi)
            (by rw [hsell i]; exact haff)
        have hknot : interceptHull (r i) (x i).1 (a i) = r i (a i) :=
          interceptHull_apply_knot (hc i)
            (fun q hq => le_apply_knot (h0 i) (ha i).1 (ha i).2 (hmono i) (hlin i) hq)
            ⟨(ha i).1.le, (ha i).2.le⟩ (hbox i).2.2.2
        have hga : gs i (a i) = r i (a i) - (x i).2 := by
          simp only [hgs]; rw [hullChop_apply_knot _ (ha i).2, hknot]
        have hra : gs i 0 < gs i (a i) := by
          change hullChop (r i) (a i) (x i).1 (x i).2 0 < gs i (a i)
          rw [hg0, hga]; linarith
        obtain ⟨cc, hcc, hccfeas, -, hHcont, -⟩ := exists_interceptHull_feasible_of_kink
          (k := i.succ) (fun j => (hrrp j).1) (fun j => (hrrp j).2.1) (fun j => (hrrp j).2.2)
          (ha i).1 (ha i).2 hgmono hglin (b := gs i 0) (m := ms i) hQi1 haff
          (hpos i (by rw [hsell i]; exact hQi)) hβQ hki hra hβ hfeas hbind
          (hd.mono Ioi_subset_Ici_self) hneg hstrict hsum
        obtain ⟨p, hp, hlt⟩ := exists_one_lt_integral_anonymousReceipt_of_raise_of_continuousOn
          hr hc h0 ha hmono hlin hr₀ hmax hcap (c := cc) hcc hHcont
        have := hccfeas p hp
        rw [valueLaw_update_cons] at this
        exact absurd this (not_le.mpr hlt)
      · exact absurd hQz hQi.ne'
    · push Not at hkink
      have hlow : ∀ ε > 0, ∀ᶠ p in 𝓝[<] β, ∀ j,
          (c j + ε * Q j) / (p - m j + ε) ≤ sellQuantile (rr j) p := by
        intro ε hε
        refine eventually_all.mpr fun j => Fin.cases ?_ (fun i => ?_) j
        · simp only [hrr, hcdef, hmdef, hQdef, Fin.cons_zero]
          exact lower_equalRevenue hb hβ0 ε hε
        · simp only [hrr, hcdef, hmdef, hQdef, Fin.cons_succ]
          obtain ⟨hgc, hgcont, hg0, hg0nn, hgmono, hglin⟩ := hsh i
          have hg1 : gs i 1 = 0 := by
            simp only [hgs]; rw [hglin 1 ⟨(ha i).2.le, le_rfl⟩]; ring
          rcases hcase i with ⟨hQi, hci, -, haff⟩ | ⟨hQz, hcz⟩
          · rw [hci]
            have hβQ : β * Qs i = gs i 0 + ms i * Qs i := by
              rw [← hsell i]
              exact mul_sellQuantile_eq_of_affine hgcont hg0nn hg1 hβ0 (by rw [hsell i]; exact hQi)
                (by rw [hsell i]; exact haff)
            exact lower_of_noKink hgc hg0nn ⟨hQi, hQs1 i⟩ (hsell i) haff hβQ
              (hms i) (not_lt.mpr (hkink i hQi)) ε hε
          · rw [hQz, hcz]
            have h := lower_nonseller (f := gs i) hg0nn (β := β) ε hε
            filter_upwards [h] with p hp
            have e : (0 + ε * 0) / (p - ms i + ε) = (0 + ε * 0) / (p - 0 + ε) := by simp
            rw [e]; exact hp
      exact neg_deriv_infeasible (fun j => (hrrp j).1) (fun j => (hrrp j).2.1)
        (fun j => (hrrp j).2.2) hβ hm hQ0 hQ1 hcQ hform hlow hbind hfeas hneg
  have hzero : deriv (ratAP c m) β = 0 := le_antisymm hdle (not_lt.mp hdge)
  rwa [hzero] at hd

end MathlibExt.GameTheory.MechanismDesign.JQCompact
