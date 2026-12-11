/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.OrderClosed

/-!
# Borwein's eta–Lambert correspondence

Multiplying the L-series of a polynomially bounded sequence by the Dirichlet eta
function corresponds, coefficient by coefficient, to the Lambert-series transform
`a_n x^n / (1 + x^n)`: both sides are equivalent to the same Dirichlet convolution
identity, by uniqueness of Dirichlet series and of power series coefficients.

## Main results

* `MetaMathlibExt.eta_mul_LSeries_iff_lambert`: the correspondence above.

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5, Proposition 18
(`jis-2024-24.5.5-prop-18`).
-/

namespace MetaMathlibExt

/-- The constant in a polynomial growth bound is nonnegative (evaluate at `n = 1`). -/
private lemma growth_const_nonneg (f : ℕ → ℂ) (C K : ℝ)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ K) : 0 ≤ C := by
  have h1 := hf 1 le_rfl
  rw [Nat.cast_one, Real.one_rpow, mul_one] at h1
  exact (norm_nonneg _).trans h1

/-- The alternating-sign coefficients of the Dirichlet eta function are bounded by one. -/
private lemma norm_eta_coeff (n : ℕ) : ‖(-1 : ℂ) ^ (n + 1)‖ ≤ 1 := by
  simp

/-- Summability of an L-series from a polynomial growth bound. -/
private lemma lseriesSummable_of_growth (f : ℕ → ℂ) (C K : ℝ) {s : ℂ}
    (hs : K + 1 < s.re) (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ K) :
    LSeriesSummable f s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := K + 1) hs ⟨C, fun n hn => ?_⟩
  have h1n : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have h := hf n h1n
  rwa [show K + 1 - 1 = K by ring]

/-- Summability of the Dirichlet eta L-series for `1 < s.re`. -/
private lemma lseriesSummable_eta {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => norm_eta_coeff n) hs

/-- Abscissa bound from a polynomial growth bound. -/
private lemma abscissa_le_of_growth (f : ℕ → ℂ) (C K : ℝ)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ K) :
    LSeries.abscissaOfAbsConv f ≤ K + 1 := by
  apply LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (x := K)
  exact ⟨C, fun n hn => hf n (Nat.one_le_iff_ne_zero.mpr hn)⟩

/-- The abscissa of a polynomially bounded sequence is finite. -/
private lemma abscissa_lt_top_of_growth (f : ℕ → ℂ) (C K : ℝ)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ K) :
    LSeries.abscissaOfAbsConv f < ⊤ := by
  refine lt_of_le_of_lt (abscissa_le_of_growth f C K hf) ?_
  have h : ((K + 1 : ℝ) : EReal) < ⊤ := EReal.coe_lt_top _
  rwa [EReal.coe_add, EReal.coe_one] at h

/-- The abscissa of the Dirichlet eta L-series is finite. -/
private lemma abscissa_eta_lt_top :
    LSeries.abscissaOfAbsConv (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) < ⊤ := by
  refine lt_of_le_of_lt
    (LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => norm_eta_coeff n⟩) ?_
  have h : ((1 : ℝ) : EReal) < ⊤ := EReal.coe_lt_top _
  rwa [EReal.coe_one] at h

/-- The Dirichlet-eta side of the correspondence holds exactly when the Dirichlet
convolution coefficients match. -/
private theorem dirichlet_side_iff (a b : ℕ → ℂ) (C K : ℝ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ K)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ C * (n : ℝ) ^ K) :
    (∀ s : ℝ, max (K + 2) 1 < s →
      LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s * LSeries a s = LSeries b s) ↔
    ∀ n : ℕ, n ≠ 0 →
      LSeries.convolution (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) a n = b n := by
  have habs_a : LSeries.abscissaOfAbsConv a < ⊤ := abscissa_lt_top_of_growth a C K ha
  have habs_b : LSeries.abscissaOfAbsConv b < ⊤ := abscissa_lt_top_of_growth b C K hb
  have habs_c : LSeries.abscissaOfAbsConv (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) < ⊤ :=
    abscissa_eta_lt_top
  have habs_conv : LSeries.abscissaOfAbsConv
      (LSeries.convolution (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) a) < ⊤ :=
    lt_of_le_of_lt (LSeries.abscissaOfAbsConv_convolution_le _ _) (max_lt_iff.mpr ⟨habs_c, habs_a⟩)
  constructor
  · intro h n hn
    refine LSeries.eq_of_LSeries_eventually_eq habs_conv habs_b ?_ hn
    refine Filter.Eventually.mono (Filter.eventually_gt_atTop (max (K + 2) 1)) (fun s hs => ?_)
    have hs1 : (1 : ℝ) < s := lt_of_le_of_lt (le_max_right _ _) hs
    have hsK : K + 1 < s := by
      have hle : K + 2 ≤ max (K + 2) 1 := le_max_left _ _
      linarith
    have hsum_c : LSeriesSummable (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) (s : ℂ) :=
      lseriesSummable_eta (by rw [Complex.ofReal_re]; exact hs1)
    have hsum_a : LSeriesSummable a (s : ℂ) :=
      lseriesSummable_of_growth a C K (by rw [Complex.ofReal_re]; exact hsK) ha
    have hconv := LSeries_convolution' hsum_c hsum_a
    change LSeries (LSeries.convolution (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) a) (s : ℂ) =
      LSeries b (s : ℂ)
    rw [hconv]
    exact h s hs
  · intro hdiv s hs
    have hs1 : (1 : ℝ) < s := lt_of_le_of_lt (le_max_right _ _) hs
    have hsK : K + 1 < s := by
      have hle : K + 2 ≤ max (K + 2) 1 := le_max_left _ _
      linarith
    have hsum_c : LSeriesSummable (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) (s : ℂ) :=
      lseriesSummable_eta (by rw [Complex.ofReal_re]; exact hs1)
    have hsum_a : LSeriesSummable a (s : ℂ) :=
      lseriesSummable_of_growth a C K (by rw [Complex.ofReal_re]; exact hsK) ha
    have hconv := LSeries_convolution' hsum_c hsum_a
    rw [← hconv]
    exact LSeries_congr (fun {n} hn => hdiv n hn) _

open scoped Classical Topology in
/-- Uniqueness of power-series coefficients on `(0, 1)`: if the power series of `g`
is summable and vanishes at every `x ∈ (0, 1)`, and `‖g m‖ * (1/2)^m` is summable,
then `g` vanishes. The least index with `g m₀ ≠ 0` would satisfy
`‖g m₀‖ ≤ x * W` for all small `x`, forcing `g m₀ = 0`. -/
private theorem coeff_eq_zero_of_tsum_pow_eq_zero (g : ℕ → ℂ)
    (hsum : ∀ x : ℝ, 0 < x → x < 1 → Summable (fun m : ℕ => g m * (x : ℂ) ^ m))
    (hval : ∀ x : ℝ, 0 < x → x < 1 → ∑' m : ℕ, g m * (x : ℂ) ^ m = 0)
    (hT : Summable (fun m : ℕ => ‖g m‖ * ((1 / 2 : ℝ) ^ m))) :
    ∀ m : ℕ, g m = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨m, hmne⟩ := hcon
  have H : ∃ k, g k ≠ 0 := ⟨m, hmne⟩
  set m₀ := Nat.find H with hm₀def
  have hspec : g m₀ ≠ 0 := by
    rw [hm₀def]
    exact Nat.find_spec H
  have hmin : ∀ k, k < m₀ → g k = 0 := by
    intro k hk
    by_contra hkc
    rw [hm₀def] at hk
    exact absurd (Nat.find_min' H hkc) (not_le_of_gt hk)
  set W : ℝ := (2:ℝ) ^ (m₀ + 1)
    * (∑' n : ℕ, ‖g (n + (m₀ + 1))‖ * ((1/2:ℝ) ^ (n + (m₀ + 1)))) with hWdef
  have hbound : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → ‖g m₀‖ ≤ x * W := by
    intro x hx0 hx1
    have hx1' : x < 1 := lt_of_le_of_lt hx1 (by linarith)
    have hG : Summable (fun m : ℕ => g m * (x : ℂ) ^ m) := hsum x hx0 hx1'
    have hGshift : Summable
        (fun n : ℕ => g (n + (m₀ + 1)) * (x : ℂ) ^ (n + (m₀ + 1))) :=
      (summable_nat_add_iff (m₀ + 1)).mpr hG
    have hsplit : (∑' m : ℕ, g m * (x : ℂ) ^ m)
        = (∑ i ∈ Finset.range (m₀ + 1), g i * (x : ℂ) ^ i)
          + (∑' n : ℕ, g (n + (m₀ + 1)) * (x : ℂ) ^ (n + (m₀ + 1))) :=
      (HasSum.sum_range_add (f := fun m : ℕ => g m * (x : ℂ) ^ m) (k := m₀ + 1)
        hGshift.hasSum).tsum_eq
    have hvalx : (∑' m : ℕ, g m * (x : ℂ) ^ m) = 0 := hval x hx0 hx1'
    rw [hvalx] at hsplit
    have hrange : (∑ i ∈ Finset.range (m₀ + 1), g i * (x : ℂ) ^ i)
        = g m₀ * (x : ℂ) ^ m₀ := by
      apply Finset.sum_eq_single m₀
      · intro i hi hne
        have hi' := Finset.mem_range.mp hi
        have hlt : i < m₀ := by omega
        rw [hmin i hlt, zero_mul]
      · intro hcon'
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m₀)) hcon'
    rw [hrange] at hsplit
    have htail_eq : g m₀ * (x : ℂ) ^ m₀
        = -∑' n : ℕ, (g (n + (m₀ + 1)) * (x : ℂ) ^ (n + (m₀ + 1))) :=
      eq_neg_of_add_eq_zero_left hsplit.symm
    have hnormpow : ∀ k : ℕ, ‖(x : ℂ) ^ k‖ = x ^ k := fun k => by
      rw [norm_pow, Complex.norm_of_nonneg hx0.le]
    have hnorm : ‖g m₀‖ * x ^ m₀
        ≤ ‖∑' n : ℕ, (g (n + (m₀ + 1)) * (x : ℂ) ^ (n + (m₀ + 1)))‖ := by
      have e1 : ‖g m₀ * (x : ℂ) ^ m₀‖ = ‖g m₀‖ * x ^ m₀ := by
        rw [norm_mul, hnormpow]
      have e2 : ‖g m₀ * (x : ℂ) ^ m₀‖
          = ‖∑' n : ℕ, (g (n + (m₀ + 1)) * (x : ℂ) ^ (n + (m₀ + 1)))‖ := by
        rw [htail_eq, norm_neg]
      have e : ‖g m₀‖ * x ^ m₀
          = ‖∑' n : ℕ, (g (n + (m₀ + 1)) * (x : ℂ) ^ (n + (m₀ + 1)))‖ := by
        rw [← e1, e2]
      exact le_of_eq e
    have hH : Summable
        (fun n : ℕ => ‖g (n + (m₀ + 1))‖ * ((1/2:ℝ) ^ (n + (m₀ + 1)))) :=
      (summable_nat_add_iff (m₀ + 1)).mpr hT
    have hpoint : ∀ n : ℕ, ‖g (n + (m₀ + 1)) * (x : ℂ) ^ (n + (m₀ + 1))‖
        ≤ x ^ (m₀ + 1)
          * ((2:ℝ) ^ (m₀ + 1)
            * (‖g (n + (m₀ + 1))‖ * ((1/2:ℝ) ^ (n + (m₀ + 1))))) := by
      intro n
      have hxpow : x ^ (n + (m₀ + 1)) ≤ x ^ (m₀ + 1) * (1/2) ^ n := by
        rw [pow_add x n (m₀ + 1), mul_comm (x ^ n) _]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hx1 n)
          (pow_nonneg hx0.le _)
      have h2 : (2:ℝ) ^ (m₀ + 1) * (1/2) ^ (n + (m₀ + 1)) = (1/2) ^ n := by
        rw [pow_add (1/2 : ℝ) n (m₀ + 1), mul_comm ((1/2:ℝ) ^ n) _, ← mul_assoc,
          ← mul_pow]
        norm_num
      have hA : x ^ (n + (m₀ + 1))
          ≤ x ^ (m₀ + 1) * ((2:ℝ) ^ (m₀ + 1) * (1/2) ^ (n + (m₀ + 1))) := by
        have heq : x ^ (m₀ + 1) * ((2:ℝ) ^ (m₀ + 1) * (1/2) ^ (n + (m₀ + 1)))
            = x ^ (m₀ + 1) * (1/2) ^ n := by
          rw [h2]
        rw [heq]
        exact hxpow
      calc ‖g (n + (m₀ + 1)) * (x : ℂ) ^ (n + (m₀ + 1))‖
          = ‖g (n + (m₀ + 1))‖ * x ^ (n + (m₀ + 1)) := by rw [norm_mul, hnormpow]
        _ ≤ ‖g (n + (m₀ + 1))‖
            * (x ^ (m₀ + 1) * ((2:ℝ) ^ (m₀ + 1) * (1/2) ^ (n + (m₀ + 1)))) :=
            mul_le_mul_of_nonneg_left hA (norm_nonneg _)
        _ = x ^ (m₀ + 1)
            * ((2:ℝ) ^ (m₀ + 1)
              * (‖g (n + (m₀ + 1))‖ * (1/2) ^ (n + (m₀ + 1)))) := by ring
    have hB : Summable
        (fun n : ℕ => x ^ (m₀ + 1)
          * ((2:ℝ) ^ (m₀ + 1)
            * (‖g (n + (m₀ + 1))‖ * ((1/2:ℝ) ^ (n + (m₀ + 1)))))) :=
      (hH.mul_left ((2:ℝ) ^ (m₀ + 1))).mul_left (x ^ (m₀ + 1))
    have hnormB : Summable
        (fun n : ℕ => ‖g (n + (m₀ + 1)) * (x : ℂ) ^ (n + (m₀ + 1))‖) :=
      hGshift.norm
    have htail_norm : ‖∑' n : ℕ, (g (n + (m₀ + 1)) * (x : ℂ) ^ (n + (m₀ + 1)))‖
        ≤ ∑' n : ℕ, x ^ (m₀ + 1)
          * ((2:ℝ) ^ (m₀ + 1)
            * (‖g (n + (m₀ + 1))‖ * ((1/2:ℝ) ^ (n + (m₀ + 1))))) :=
      (norm_tsum_le_tsum_norm hnormB).trans
        (hnormB.tsum_le_tsum (fun n => hpoint n) hB)
    have hB2 : Summable
        (fun n : ℕ => (2:ℝ) ^ (m₀ + 1)
          * (‖g (n + (m₀ + 1))‖ * ((1/2:ℝ) ^ (n + (m₀ + 1))))) :=
      hH.mul_left _
    have hB_eq : (∑' n : ℕ, x ^ (m₀ + 1)
          * ((2:ℝ) ^ (m₀ + 1)
            * (‖g (n + (m₀ + 1))‖ * ((1/2:ℝ) ^ (n + (m₀ + 1))))))
        = x ^ (m₀ + 1) * W := by
      rw [hWdef]
      exact (hB2.tsum_mul_left (x ^ (m₀ + 1))).trans
        (congrArg (fun t => x ^ (m₀ + 1) * t) (hH.tsum_mul_left ((2:ℝ) ^ (m₀ + 1))))
    have hfin : ‖g m₀‖ * x ^ m₀ ≤ (x * W) * x ^ m₀ := by
      have h := hnorm.trans (htail_norm.trans (le_of_eq hB_eq))
      rw [pow_succ' x m₀] at h
      calc ‖g m₀‖ * x ^ m₀ ≤ (x * x ^ m₀) * W := h
        _ = (x * W) * x ^ m₀ := by ring
    have hxpos : (0:ℝ) < x ^ m₀ := pow_pos hx0 m₀
    exact le_of_mul_le_mul_right hfin hxpos
  have hW : Filter.Tendsto (fun x : ℝ => x * W) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Filter.Tendsto (fun x : ℝ => x * W) (𝓝 (0:ℝ)) (𝓝 ((0:ℝ) * W)) :=
      (continuous_id.mul_const _).tendsto 0
    rw [zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hIic : Set.Iic (1/2 : ℝ) ∈ 𝓝 (0:ℝ) := Iic_mem_nhds (by linarith)
  have hmem : Set.Ioi (0:ℝ) ∩ Set.Iic (1/2) ∈ 𝓝[>] (0:ℝ) :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hIic)
  have hev : ∀ᶠ x in 𝓝[>] (0:ℝ), ‖g m₀‖ ≤ x * W :=
    Filter.eventually_of_mem hmem (fun x hx => by
      have hx' := (Set.mem_inter_iff _ _ _).mp hx
      exact hbound x hx'.1 hx'.2)
  have hle : ‖g m₀‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hW hev
  exact hspec (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-- A polynomially bounded real sequence times a geometric one is summable. -/
private lemma summable_rpow_mul_geometric (C K : ℝ) (x : ℝ) (hC : 0 ≤ C)
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun e : ℕ => C * (((e + 1 : ℕ) : ℝ) ^ K) * x ^ (e + 1)) := by
  obtain ⟨p, hpK⟩ := exists_nat_ge K
  have hxnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    exact hx1
  have hgeom : Summable (fun m : ℕ => ((m : ℝ) ^ p) * x ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one p hxnorm
  have hbase : Summable (fun m : ℕ => C * (((m : ℝ) ^ p) * x ^ m)) :=
    hgeom.mul_left C
  have hshift : Summable
      (fun e : ℕ => C * ((((e + 1 : ℕ) : ℝ) ^ p) * x ^ (e + 1))) :=
    (summable_nat_add_iff 1).mpr hbase
  refine hshift.of_nonneg_of_le (fun e => ?_) (fun e => ?_)
  · exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (pow_nonneg hx0 _)
  · have h1 : (1:ℝ) ≤ ((e + 1 : ℕ):ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      have h := Nat.cast_nonneg (α := ℝ) e
      linarith
    have hKrpow : (((e + 1 : ℕ):ℝ) ^ K) ≤ (((e + 1 : ℕ):ℝ) ^ ((p : ℕ):ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h1 hpK
    have hKp : (((e + 1 : ℕ):ℝ) ^ ((p : ℕ):ℝ)) = (((e + 1 : ℕ):ℝ) ^ p) :=
      Real.rpow_natCast _ _
    have hle : (((e + 1 : ℕ):ℝ) ^ K) ≤ (((e + 1 : ℕ):ℝ) ^ p) := by
      rw [← hKp]
      exact hKrpow
    calc C * (((e + 1 : ℕ):ℝ) ^ K) * x ^ (e + 1)
        ≤ C * (((e + 1 : ℕ):ℝ) ^ p) * x ^ (e + 1) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx0 _)
          exact mul_le_mul_of_nonneg_left hle hC
      _ = C * ((((e + 1 : ℕ):ℝ) ^ p) * x ^ (e + 1)) := by ring

/-- The `(e, j)`-th term of the double sum expanding the Lambert side:
`a(e+1) * x^(e+1) * (-x^(e+1))^j`. Summing over `j` gives the `e`-th Lambert
summand; regrouping by `(e+1) * (j+1)` gives the Dirichlet convolution. -/
private noncomputable def lambertDouble (a : ℕ → ℂ) (x : ℝ) : ℕ × ℕ → ℂ :=
  fun p => a (p.1 + 1) * (x:ℂ)^(p.1+1) * (-((x:ℂ)^(p.1+1)))^(p.2)

/-- The index map `(e, j) ↦ (e+1) * (j+1)` for the Lambert regrouping. -/
private def lambertFiberMap : ℕ × ℕ → ℕ :=
  fun p => (p.1 + 1) * (p.2 + 1)

/-- The Lambert double sum is absolutely summable. -/
private lemma lambertDouble_summable (a : ℕ → ℂ) (C K : ℝ) (x : ℝ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ K)
    (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (lambertDouble a x) := by
  have hC : 0 ≤ C := growth_const_nonneg a C K ha
  have hB1 : Summable (fun e : ℕ => C * (((e + 1 : ℕ):ℝ) ^ K) * x ^ (e + 1)) :=
    summable_rpow_mul_geometric C K x hC hx0.le hx1
  have hB2 : Summable (fun j : ℕ => x ^ j) :=
    summable_geometric_of_lt_one hx0.le hx1
  have hB : Summable (fun p : ℕ × ℕ =>
      (C * (((p.1 + 1 : ℕ):ℝ) ^ K) * x ^ (p.1 + 1)) * x ^ (p.2)) :=
    summable_mul_of_summable_norm hB1.norm hB2.norm
  have hae : ∀ e : ℕ, ‖a (e + 1)‖ ≤ C * (((e + 1 : ℕ):ℝ) ^ K) :=
    fun e => ha _ (Nat.le_add_left 1 e)
  have hpow : ∀ e j : ℕ, (x ^ (e+1)) ^ j ≤ x ^ j := fun e j => by
    rw [← pow_mul]
    apply pow_le_pow_of_le_one hx0.le hx1.le
    calc j = 1 * j := (one_mul j).symm
      _ ≤ (e + 1) * j := mul_le_mul_of_nonneg_right (Nat.le_add_left 1 e)
        (Nat.zero_le j)
  have hpoint : ∀ e j : ℕ, ‖lambertDouble a x (e, j)‖
      ≤ (C * (((e + 1 : ℕ):ℝ) ^ K) * x ^ (e + 1)) * x ^ j := by
    intro e j
    have hnorm : ‖lambertDouble a x (e, j)‖
        = ‖a (e+1)‖ * x^(e+1) * (x^(e+1))^j := by
      simp only [lambertDouble, norm_mul, norm_pow, norm_neg,
        Complex.norm_of_nonneg hx0.le]
    rw [hnorm]
    have h1 : ‖a (e+1)‖ * x^(e+1) ≤ (C * (((e+1:ℕ):ℝ)^K)) * x^(e+1) :=
      mul_le_mul_of_nonneg_right (hae e) (pow_nonneg hx0.le _)
    have hnonnegBX : (0:ℝ) ≤ (C * (((e+1:ℕ):ℝ)^K)) * x^(e+1) :=
      mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (pow_nonneg hx0.le _)
    calc ‖a (e+1)‖ * x^(e+1) * (x^(e+1))^j
        ≤ ((C * (((e+1:ℕ):ℝ)^K)) * x^(e+1)) * (x^(e+1))^j :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (pow_nonneg hx0.le _) _)
      _ ≤ ((C * (((e+1:ℕ):ℝ)^K)) * x^(e+1)) * x^j :=
          mul_le_mul_of_nonneg_left (hpow e j) hnonnegBX
  refine Summable.of_norm_bounded hB (fun p => ?_)
  obtain ⟨e, j⟩ := p
  exact hpoint e j

/-- Each row of the double sum is a geometric series with the Lambert value. -/
private lemma lambertDouble_row (a : ℕ → ℂ) (x : ℝ) (e : ℕ)
    (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun j : ℕ => lambertDouble a x (e, j))
      (a (e+1) * (x:ℂ)^(e+1) / (1 + (x:ℂ)^(e+1))) := by
  have hr : ‖-((x:ℂ)^(e+1))‖ < 1 := by
    rw [norm_neg, norm_pow, Complex.norm_of_nonneg hx0.le]
    exact pow_lt_one₀ hx0.le hx1 (by omega)
  have hgeom : HasSum (fun j : ℕ => (-((x:ℂ)^(e+1)))^j)
      (1 - (-((x:ℂ)^(e+1))))⁻¹ :=
    hasSum_geometric_of_norm_lt_one hr
  have hmul := HasSum.mul_left (a (e+1) * (x:ℂ)^(e+1)) hgeom
  have halg : (a (e+1) * (x:ℂ)^(e+1)) * (1 - (-((x:ℂ)^(e+1))))⁻¹
      = a (e+1) * (x:ℂ)^(e+1) / (1 + (x:ℂ)^(e+1)) := by
    rw [sub_neg_eq_add, div_eq_mul_inv]
  rw [halg] at hmul
  exact hmul

/-- The double sum regroups by rows into the Lambert side. -/
private lemma lambertDouble_tsum_prod (a : ℕ → ℂ) (x : ℝ)
    (hx0 : 0 < x) (hx1 : x < 1)
    (hF : Summable (lambertDouble a x)) :
    (∑' p : ℕ × ℕ, lambertDouble a x p)
      = ∑' e : ℕ, a (e+1) * (x:ℂ)^(e+1) / (1 + (x:ℂ)^(e+1)) := by
  have hrows : ∀ e : ℕ, Summable (fun j : ℕ => lambertDouble a x (e, j)) :=
    fun e => (lambertDouble_row a x e hx0 hx1).summable
  have hprod := Summable.tsum_prod' hF hrows
  rw [hprod]
  refine tsum_congr (fun e => ?_)
  exact (lambertDouble_row a x e hx0 hx1).tsum_eq

/-- Fibers of the index map over positive `m` are finite. -/
private lemma lambertFiber_finite (m : ℕ) (hm : m ≠ 0) :
    (lambertFiberMap ⁻¹' {m}).Finite := by
  refine Set.Finite.subset
    (Finset.finite_toSet (Finset.range m ×ˢ Finset.range m)) (fun p hp => ?_)
  simp only [lambertFiberMap, Set.mem_preimage, Set.mem_singleton_iff,
    Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp ⊢
  have hd1 : p.1 + 1 ∣ m := ⟨p.2 + 1, hp.symm⟩
  have hd2 : p.2 + 1 ∣ m := ⟨p.1 + 1, by rw [mul_comm]; exact hp.symm⟩
  have hpos : 0 < m := Nat.pos_of_ne_zero hm
  have h1 : p.1 + 1 ≤ m := Nat.le_of_dvd hpos hd1
  have h2 : p.2 + 1 ≤ m := Nat.le_of_dvd hpos hd2
  omega

/-- The fiber over `0` is empty. -/
private lemma lambertFiber_empty : lambertFiberMap ⁻¹' {(0:ℕ)} = ∅ := by
  ext p
  constructor
  · intro hp
    simp only [lambertFiberMap, Set.mem_preimage, Set.mem_singleton_iff] at hp
    exfalso
    rcases mul_eq_zero.mp hp with h1 | h1 <;> omega
  · intro hp
    exact absurd hp (Set.notMem_empty p)

/-- Fibers over positive `m` correspond to divisor antidiagonals (swapped). -/
private def lambertFiberEquiv (m : ℕ) (hm : m ≠ 0) :
    ↥(lambertFiberMap ⁻¹' {m}) ≃ ↥(m.divisorsAntidiagonal) where
  toFun p := ⟨(p.val.2 + 1, p.val.1 + 1), by
    have hp := p.property
    simp only [lambertFiberMap, Set.mem_preimage, Set.mem_singleton_iff] at hp
    simp only [Nat.mem_divisorsAntidiagonal]
    refine ⟨?_, hm⟩
    rw [mul_comm]
    exact hp⟩
  invFun q := ⟨(q.val.2 - 1, q.val.1 - 1), by
    have hq := q.property
    simp only [Nat.mem_divisorsAntidiagonal] at hq
    obtain ⟨hqe, -⟩ := hq
    have h1 : q.val.1 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal q.property).1
    have h2 : q.val.2 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal q.property).2
    simp only [lambertFiberMap, Set.mem_preimage, Set.mem_singleton_iff]
    change (q.val.2 - 1 + 1) * (q.val.1 - 1 + 1) = m
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h2),
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h1), mul_comm]
    exact hqe⟩
  left_inv p := by
    apply Subtype.ext
    change (p.val.1 + 1 - 1, p.val.2 + 1 - 1) = p.val
    ext
    · change p.val.1 + 1 - 1 = p.val.1
      omega
    · change p.val.2 + 1 - 1 = p.val.2
      omega
  right_inv q := by
    have h1 : q.val.1 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal q.property).1
    have h2 : q.val.2 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal q.property).2
    apply Subtype.ext
    change (q.val.1 - 1 + 1, q.val.2 - 1 + 1) = q.val
    ext
    · have g1 : 1 ≤ q.val.1 := Nat.one_le_iff_ne_zero.mpr h1
      change q.val.1 - 1 + 1 = q.val.1
      omega
    · have g2 : 1 ≤ q.val.2 := Nat.one_le_iff_ne_zero.mpr h2
      change q.val.2 - 1 + 1 = q.val.2
      omega

/-- The fiber summand as a Dirichlet convolution term times `x^m`. -/
private noncomputable def lambertFiberTerm (a : ℕ → ℂ) (x : ℝ) (m : ℕ) :
    ℕ × ℕ → ℂ :=
  fun r => (((-1:ℂ)^(r.1+1)) * a (r.2)) * (x:ℂ)^m

/-- Each fiber sum is a Dirichlet convolution coefficient times `x^m`. -/
private lemma lambertFiber_tsum (a : ℕ → ℂ) (x : ℝ) (m : ℕ) :
    (∑' p : ↥(lambertFiberMap ⁻¹' {m}), lambertDouble a x ↑p)
      = (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a m) * (x:ℂ)^m := by
  by_cases hm : m = 0
  · subst hm
    have := Set.isEmpty_coe_sort.mpr lambertFiber_empty
    rw [tsum_empty, LSeries.convolution_map_zero, zero_mul]
  · have hm' : m ≠ 0 := hm
    have hfin := lambertFiber_finite m hm'
    have := hfin.fintype
    rw [tsum_fintype]
    have hterm : ∀ p : ↥(lambertFiberMap ⁻¹' {m}), lambertDouble a x ↑p
        = lambertFiberTerm a x m ↑(lambertFiberEquiv m hm' p) := by
      intro p
      have hp : (p.val.1 + 1) * (p.val.2 + 1) = m := by
        have h := p.property
        simp only [lambertFiberMap, Set.mem_preimage, Set.mem_singleton_iff] at h
        exact h
      have hneg : (-((x:ℂ)^(p.val.1+1)))^(p.val.2)
          = (-1)^(p.val.2) * ((x:ℂ)^(p.val.1+1))^(p.val.2) :=
        neg_pow _ _
      have hsign : (-1:ℂ)^(p.val.2+1+1) = (-1:ℂ)^(p.val.2) := by
        have h2 : (-1:ℂ)^(2:ℕ) = 1 := by norm_num
        have hexp : p.val.2+1+1 = p.val.2+2 := by omega
        rw [hexp, pow_add, h2, mul_one]
      have hq : (x:ℂ)^(p.val.1+1) * ((x:ℂ)^(p.val.1+1))^(p.val.2)
          = (x:ℂ)^m := by
        have hexp : (p.val.1+1) + (p.val.1+1) * p.val.2 = m := by
          linear_combination hp
        rw [← pow_mul, ← pow_add, hexp]
      have hcalc : lambertDouble a x ↑p
          = (((-1:ℂ)^(p.val.2+1+1) * a (p.val.1+1))) * (x:ℂ)^m := by
        simp only [lambertDouble]
        rw [hneg, ← hsign]
        calc a (p.val.1+1) * (x:ℂ)^(p.val.1+1)
              * ((-1:ℂ)^(p.val.2+1+1) * ((x:ℂ)^(p.val.1+1))^(p.val.2))
            = ((-1:ℂ)^(p.val.2+1+1) * a (p.val.1+1))
              * ((x:ℂ)^(p.val.1+1) * ((x:ℂ)^(p.val.1+1))^(p.val.2)) := by ring
          _ = ((-1:ℂ)^(p.val.2+1+1) * a (p.val.1+1)) * (x:ℂ)^m := by rw [hq]
      exact hcalc
    have hsum : (∑ p : ↥(lambertFiberMap ⁻¹' {m}), lambertDouble a x ↑p)
        = ∑ q ∈ m.divisorsAntidiagonal, lambertFiberTerm a x m q := by
      calc (∑ p : ↥(lambertFiberMap ⁻¹' {m}), lambertDouble a x ↑p)
          = ∑ p : ↥(lambertFiberMap ⁻¹' {m}),
              lambertFiberTerm a x m ↑(lambertFiberEquiv m hm' p) :=
            Finset.sum_congr rfl (fun p _ => hterm p)
        _ = ∑ q : ↥(m.divisorsAntidiagonal), lambertFiberTerm a x m ↑q :=
            Equiv.sum_comp (lambertFiberEquiv m hm')
              (fun q => lambertFiberTerm a x m ↑q)
        _ = ∑ q ∈ m.divisorsAntidiagonal, lambertFiberTerm a x m q :=
            Finset.sum_coe_sort m.divisorsAntidiagonal (lambertFiberTerm a x m)
    have hfactor : (∑ q ∈ m.divisorsAntidiagonal, lambertFiberTerm a x m q)
        = (∑ q ∈ m.divisorsAntidiagonal, (((-1:ℂ)^(q.1+1)) * a (q.2)))
          * (x:ℂ)^m := by
      simp only [lambertFiberTerm]
      rw [Finset.sum_mul]
    have hconv : (∑ q ∈ m.divisorsAntidiagonal, (((-1:ℂ)^(q.1+1)) * a (q.2)))
        = LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a m := by
      simp only [LSeries.convolution_def]
    rw [hsum, hfactor, hconv]

/-- The Lambert side regroups into Dirichlet convolution coefficients. -/
private lemma lambert_eq_conv_tsum (a : ℕ → ℂ) (C K : ℝ) (x : ℝ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ K)
    (hx0 : 0 < x) (hx1 : x < 1) :
    (∑' e : ℕ, a (e+1) * (x:ℂ)^(e+1) / (1 + (x:ℂ)^(e+1)))
      = ∑' n : ℕ,
        (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
          * (x:ℂ)^(n+1) := by
  have hF : Summable (lambertDouble a x) :=
    lambertDouble_summable a C K x ha hx0 hx1
  have hprod := lambertDouble_tsum_prod a x hx0 hx1 hF
  have hfib := hF.hasSum.tsum_fiberwise lambertFiberMap
  have hG : HasSum
      (fun m : ℕ => (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a m)
        * (x:ℂ)^m)
      (∑' p : ℕ × ℕ, lambertDouble a x p) :=
    hfib.congr_fun (fun m => (lambertFiber_tsum a x m).symm)
  have htsum : (∑' m : ℕ, (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a m)
      * (x:ℂ)^m)
      = (∑' p : ℕ × ℕ, lambertDouble a x p) :=
    hG.tsum_eq
  have hshift : (∑' m : ℕ, (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a m)
      * (x:ℂ)^m)
      = ∑' n : ℕ, (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
        * (x:ℂ)^(n+1) := by
    have h : (∑' m : ℕ, (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a m)
        * (x:ℂ)^m)
        = ((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a 0) * (x:ℂ)^(0:ℕ))
          + (∑' n : ℕ, (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
            * (x:ℂ)^(n+1)) :=
      hG.summable.tsum_eq_zero_add
    have h0 : (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a 0) * (x:ℂ)^(0:ℕ)
        = 0 := by
      rw [LSeries.convolution_map_zero, zero_mul]
    rw [h, h0, zero_add]
  rw [← hprod, ← htsum]
  exact hshift

/-- The convolution power series is summable on `(0, 1)`. -/
private lemma lambertConvShift_summable (a : ℕ → ℂ) (C K : ℝ) (x : ℝ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ K)
    (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (fun n : ℕ => (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1))
      a (n+1)) * (x:ℂ)^(n+1)) := by
  have hF : Summable (lambertDouble a x) :=
    lambertDouble_summable a C K x ha hx0 hx1
  have hfib := hF.hasSum.tsum_fiberwise lambertFiberMap
  have hG : Summable
      (fun m : ℕ => (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a m)
        * (x:ℂ)^m) :=
    (hfib.congr_fun (fun m => (lambertFiber_tsum a x m).symm)).summable
  exact (summable_nat_add_iff 1).mpr hG

/-- The `b` power series is summable on `(0, 1)`. -/
private lemma lambertBShift_summable (b : ℕ → ℂ) (C K : ℝ) (x : ℝ)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ C * (n : ℝ) ^ K)
    (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (fun n : ℕ => b (n+1) * (x:ℂ)^(n+1)) := by
  have hC : 0 ≤ C := growth_const_nonneg b C K hb
  have hbound := summable_rpow_mul_geometric C K x hC hx0.le hx1
  refine Summable.of_norm_bounded hbound (fun n => ?_)
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg hx0.le]
  exact mul_le_mul_of_nonneg_right (hb _ (Nat.le_add_left 1 n))
    (pow_nonneg hx0.le _)

/-- The difference coefficients are majorized at `1/2`: the convolution part is
bounded fiberwise by the absolutely summable Lambert double sum at `1/2`, which uses
the growth bound on `a`, and the `b` part is bounded by its growth bound directly. -/
private lemma lambertDiff_summable_half (a b : ℕ → ℂ) (C K : ℝ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ K)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ C * (n : ℝ) ^ K) :
    Summable (fun n : ℕ => ‖(LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1))
      a (n+1)) - b (n+1)‖ * ((1/2:ℝ)^n)) := by
  have hC : 0 ≤ C := growth_const_nonneg a C K ha
  have hF0 : Summable (lambertDouble a (1/2)) :=
    lambertDouble_summable a C K (1/2) ha (by norm_num) (by norm_num)
  have hfibN : HasSum
      (fun m : ℕ => ∑' (p : ↥(lambertFiberMap ⁻¹' {m})),
        ‖lambertDouble a (1/2) ↑p‖)
      (∑' p : ℕ × ℕ, ‖lambertDouble a (1/2) p‖) :=
    hF0.norm.hasSum.tsum_fiberwise lambertFiberMap
  have hle : ∀ m : ℕ, ‖LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a m‖
      * ((1/2:ℝ)^m)
      ≤ ∑' (p : ↥(lambertFiberMap ⁻¹' {m})),
        ‖lambertDouble a (1/2) ↑p‖ := by
    intro m
    have hsubm : Summable
        (fun p : ↥(lambertFiberMap ⁻¹' {m}) => ‖lambertDouble a (1/2) ↑p‖) :=
      (hF0.subtype _).norm
    calc ‖LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a m‖ * ((1/2:ℝ)^m)
        = ‖(LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a m)
          * (((1/2:ℝ):ℂ)^m)‖ := by
          rw [norm_mul, norm_pow, Complex.norm_of_nonneg (by norm_num)]
      _ = ‖∑' (p : ↥(lambertFiberMap ⁻¹' {m})), lambertDouble a (1/2) ↑p‖ := by
          rw [lambertFiber_tsum a (1/2) m]
      _ ≤ ∑' (p : ↥(lambertFiberMap ⁻¹' {m})),
          ‖lambertDouble a (1/2) ↑p‖ :=
          norm_tsum_le_tsum_norm hsubm
  have hEfull : Summable (fun m : ℕ => ‖LSeries.convolution
      (fun n : ℕ => (-1:ℂ)^(n+1)) a m‖ * ((1/2:ℝ)^m)) :=
    hfibN.summable.of_nonneg_of_le
      (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg (by norm_num) _))
      (fun m => hle m)
  have hEshift0 : Summable (fun n : ℕ => ‖LSeries.convolution
      (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1)‖ * ((1/2:ℝ)^(n+1))) :=
    (summable_nat_add_iff 1).mpr hEfull
  have hEshift : Summable (fun n : ℕ => ‖LSeries.convolution
      (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1)‖ * ((1/2:ℝ)^n)) := by
    have h2C := hEshift0.mul_left 2
    refine h2C.of_nonneg_of_le
      (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg (by norm_num) _))
      (fun n => ?_)
    have h2n : ((1/2:ℝ)^n) = 2 * ((1/2:ℝ)^(n+1)) := by rw [pow_succ]; ring
    have heq : ‖LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1)‖
        * ((1/2:ℝ)^n)
        = 2 * (‖LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1)‖
          * ((1/2:ℝ)^(n+1))) := by
      rw [h2n]; ring
    exact le_of_eq heq
  have hbT : Summable (fun n : ℕ => ‖b (n+1)‖ * ((1/2:ℝ)^n)) := by
    have hbound := summable_rpow_mul_geometric C K (1/2) hC (by norm_num)
      (by norm_num)
    have h2C : Summable
        (fun n : ℕ => 2 * (C * ((((n+1:ℕ):ℝ)^K)) * (1/2)^(n+1))) :=
      hbound.mul_left 2
    refine h2C.of_nonneg_of_le
      (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg (by norm_num) _))
      (fun n => ?_)
    have h2n : ((1/2:ℝ)^n) = 2 * ((1/2:ℝ)^(n+1)) := by rw [pow_succ]; ring
    have hble : ‖b (n+1)‖ * (1/2)^n ≤ (C * (((n+1:ℕ):ℝ)^K)) * (1/2)^n :=
      mul_le_mul_of_nonneg_right (hb _ (Nat.le_add_left 1 n))
        (pow_nonneg (by norm_num) _)
    calc ‖b (n+1)‖ * (1/2)^n ≤ (C * (((n+1:ℕ):ℝ)^K)) * (1/2)^n := hble
      _ = 2 * (C * (((n+1:ℕ):ℝ)^K) * (1/2)^(n+1)) := by rw [h2n]; ring
  have hadd := hEshift.add hbT
  refine hadd.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg (by norm_num) _))
    (fun n => ?_)
  calc ‖(LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1)) - b (n+1)‖
      * (1/2)^n
      ≤ (‖LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1)‖
        + ‖b (n+1)‖) * (1/2)^n :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _)
          (pow_nonneg (by norm_num) _)
    _ = ‖LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1)‖
        * (1/2)^n + ‖b (n+1)‖ * (1/2)^n := by ring

/-- The Lambert side holds exactly when the Dirichlet convolution coefficients match. -/
private theorem lambert_side_iff (a b : ℕ → ℂ) (C K : ℝ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ K)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ C * (n : ℝ) ^ K) :
    (∀ x : ℝ, 0 < x → x < 1 →
      (∑' n : ℕ, a (n+1) * (x:ℂ)^(n+1) / (1 + (x:ℂ)^(n+1)))
        = ∑' n : ℕ, b (n+1) * (x:ℂ)^(n+1)) ↔
    ∀ n : ℕ, n ≠ 0 →
      LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a n = b n := by
  constructor
  · intro h n hn
    have hE : ∀ x : ℝ, 0 < x → x < 1 → Summable (fun n : ℕ =>
        (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
          * (x:ℂ)^(n+1)) :=
      fun x hx0 hx1 => lambertConvShift_summable a C K x ha hx0 hx1
    have hB : ∀ x : ℝ, 0 < x → x < 1 → Summable
        (fun n : ℕ => b (n+1) * (x:ℂ)^(n+1)) :=
      fun x hx0 hx1 => lambertBShift_summable b C K x hb hx0 hx1
    have hsumG : ∀ x : ℝ, 0 < x → x < 1 → Summable (fun n : ℕ =>
        ((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
          - b (n+1)) * (x:ℂ)^n) := by
      intro x hx0 hx1
      have hxne : (x:ℂ) ≠ 0 := by
        intro hcon
        have hnx : ‖(x:ℂ)‖ = x := Complex.norm_of_nonneg hx0.le
        rw [hcon, norm_zero] at hnx
        linarith
      have hxpow' : ∀ n : ℕ, (x:ℂ)⁻¹ * (x:ℂ)^(n+1) = (x:ℂ)^n := fun n => by
        calc (x:ℂ)⁻¹ * (x:ℂ)^(n+1) = ((x:ℂ)⁻¹ * (x:ℂ)) * (x:ℂ)^n := by ring
          _ = (x:ℂ)^n := by rw [inv_mul_cancel₀ hxne, one_mul]
      have hEB : Summable (fun n : ℕ => (x:ℂ)⁻¹
          * (((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
            * (x:ℂ)^(n+1))
            - ((b (n+1)) * (x:ℂ)^(n+1)))) :=
        ((hE x hx0 hx1).sub (hB x hx0 hx1)).mul_left _
      have hcongr : ∀ n : ℕ, (x:ℂ)⁻¹
          * (((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
            * (x:ℂ)^(n+1))
            - ((b (n+1)) * (x:ℂ)^(n+1)))
          = (((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
            - b (n+1))) * (x:ℂ)^n := fun n => by
        calc (x:ℂ)⁻¹ * ((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1))
              a (n+1)) * (x:ℂ)^(n+1) - (b (n+1)) * (x:ℂ)^(n+1))
            = ((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
              - b (n+1)) * ((x:ℂ)⁻¹ * (x:ℂ)^(n+1)) := by ring
          _ = ((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
              - b (n+1)) * (x:ℂ)^n := by rw [hxpow' n]
      simpa only [hcongr] using hEB
    have hvalG : ∀ x : ℝ, 0 < x → x < 1 →
        (∑' n : ℕ, ((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
          - b (n+1)) * (x:ℂ)^n) = 0 := by
      intro x hx0 hx1
      have hxne : (x:ℂ) ≠ 0 := by
        intro hcon
        have hnx : ‖(x:ℂ)‖ = x := Complex.norm_of_nonneg hx0.le
        rw [hcon, norm_zero] at hnx
        linarith
      have hEq : (∑' n : ℕ, (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1))
          a (n+1)) * (x:ℂ)^(n+1))
          = ∑' n : ℕ, b (n+1) * (x:ℂ)^(n+1) := by
        rw [← lambert_eq_conv_tsum a C K x ha hx0 hx1]
        exact h x hx0 hx1
      have hsub : (∑' n : ℕ, (((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1))
          a (n+1)) * (x:ℂ)^(n+1)) - ((b (n+1)) * (x:ℂ)^(n+1)))) = 0 := by
        calc (∑' n : ℕ, (((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1))
              a (n+1)) * (x:ℂ)^(n+1)) - ((b (n+1)) * (x:ℂ)^(n+1))))
            = (∑' n : ℕ, (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1))
              a (n+1)) * (x:ℂ)^(n+1))
              - (∑' n : ℕ, b (n+1) * (x:ℂ)^(n+1)) :=
              Summable.tsum_sub (hE x hx0 hx1) (hB x hx0 hx1)
          _ = 0 := by rw [hEq, sub_self]
      have hfactor : (∑' n : ℕ, (((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1))
          a (n+1)) * (x:ℂ)^(n+1)) - ((b (n+1)) * (x:ℂ)^(n+1))))
          = (x:ℂ) * (∑' n : ℕ, (((LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1))
            a (n+1)) - b (n+1)) * (x:ℂ)^n)) := by
        rw [← Summable.tsum_mul_left (x:ℂ) (hsumG x hx0 hx1)]
        apply tsum_congr
        intro n
        ring
      rw [hfactor] at hsub
      exact (mul_eq_zero.mp hsub).resolve_left hxne
    have hTg' := lambertDiff_summable_half a b C K ha hb
    have huniq := coeff_eq_zero_of_tsum_pow_eq_zero
      (fun n : ℕ => (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (n+1))
        - b (n+1))
      hsumG hvalG hTg'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have h0 : (LSeries.convolution (fun n : ℕ => (-1:ℂ)^(n+1)) a (k+1))
        - b (k+1) = 0 :=
      huniq k
    exact sub_eq_zero.mp h0
  · intro hdiv x hx0 hx1
    have hLam := lambert_eq_conv_tsum a C K x ha hx0 hx1
    rw [hLam]
    apply tsum_congr
    intro n
    rw [hdiv (n+1) (by omega)]

/-- **Borwein's eta–Lambert correspondence.** Let $(a_n)$ and $(b_n)$ be sequences of complex
numbers and let $C$ and $K$ be real numbers with $|a_n| \le C n^K$ and $|b_n| \le C n^K$ for every
$n \ge 1$. Let $\eta(s) = \sum_{n \ge 1} (-1)^{n-1} n^{-s}$ be the Dirichlet eta function. Then
$\eta(s) \sum_{n \ge 1} a_n n^{-s} = \sum_{n \ge 1} b_n n^{-s}$ for every real number
$s > \max(K + 2, 1)$ if and only if $\sum_{n \ge 1} a_n x^n / (1 + x^n) = \sum_{n \ge 1} b_n x^n$
for every real number $x$ with $0 < x < 1$.

The source quotes the correspondence from Borwein and Borwein without growth hypotheses or
ranges for $s$ and $x$; the growth bound and the ranges above make all the series involved converge
absolutely.

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5, Proposition 18
(`jis-2024-24.5.5-prop-18`). -/
public theorem eta_mul_LSeries_iff_lambert (a b : ℕ → ℂ) (C K : ℝ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ K)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ C * (n : ℝ) ^ K) :
    (∀ s : ℝ, max (K + 2) 1 < s →
      LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s * LSeries a s = LSeries b s) ↔
    ∀ x : ℝ, 0 < x → x < 1 →
      ∑' n : ℕ, a (n + 1) * (x : ℂ) ^ (n + 1) / (1 + (x : ℂ) ^ (n + 1)) =
        ∑' n : ℕ, b (n + 1) * (x : ℂ) ^ (n + 1)
    := by
  exact (dirichlet_side_iff a b C K ha hb).trans
    (lambert_side_iff a b C K ha hb).symm

end MetaMathlibExt
