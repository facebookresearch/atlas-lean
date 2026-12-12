/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SelbergClassFunction
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.LSeries.Deriv
import MathlibExt.Topology.Algebra.InfiniteSum.ProdPi

/-!
# The logarithmic derivative of the k-th derivative of a Selberg class function

Let `F` be a function in the Selberg class, let `k ≥ 1`, and let `ℓ ≥ 2` be such that
`F.coeff ℓ ≠ 0` and `F.coeff n = 0` for `2 ≤ n < ℓ`. This module proves
`SelbergClassFunction.hasSum_logDeriv_zero`: for sufficiently large `Re s`, the quotient
`F^(k+1)(s) / F^(k)(s)` is the sum of an absolutely convergent series indexed by `l ≥ 0` and
tuples `(n_0, …, n_l)` with `n_0 ≥ ℓ` and `n_1, …, n_l ≥ ℓ + 1`.

## Proof outline

For `Re s > 1` write `L_r(s) = ∑ (log n)^r a(n) n^(-s)`, so that `F^(r)(s) = (-1)^r L_r(s)`.
Put `A = a(ℓ) (log ℓ)^k ℓ^(-s)` and `c = -1/A`. The terms of `L_k` and `L_{k+1}` with `n < ℓ`
vanish, so `y = c L_{k+1}(s)` is the sum of `y_n = c (log n)^(k+1) a(n) n^(-s)` over `n ≥ ℓ` and
`x = c L_k(s) + 1` is the sum of `x_n = c (log n)^k a(n) n^(-s)` over `n ≥ ℓ + 1`. Comparing with
`Re s = 2` and using `ℓ / n ≤ ℓ / (ℓ + 1) < 1` for `n ≥ ℓ + 1` gives `∑ ‖x_n‖ < 1` once `Re s` is
large. Then `F^(k+1)(s) / F^(k)(s) = -L_{k+1}(s) / L_k(s) = y / (1 - x) = ∑_l y x^l`. The term
indexed by `(n_0, …, n_l)` is `y_{n_0} x_{n_1} ⋯ x_{n_l}` (zero outside the range of summation),
and these products sum absolutely over each fibre (`hasSum_prod_pi_of_summable_norm`, with the
majorant from `hasSum_prod_pi`) and over all of them.

## References

* M. P. Chaudhary, Salem Guiben, Kamel Mazhouda and Mohammed Mekkaoui,
  *On the a-Points of the kth Derivative of an L-Function in the Selberg Class*,
  INTEGERS 24 (2024), Article A11, Lemma 6.
-/

namespace MetaMathlibExt.SelbergClassFunction

public section

/-- The `n`-th term of the L-series of `n ↦ (log n)^r a(n)`; `LSeries.logMul` is pointwise
multiplication by `n ↦ log n`, so its `r`-th iterate multiplies by `n ↦ (log n)^r`
(`mul_left_iterate`). -/
private lemma term_logMul_iterate (F : SelbergClassFunction) (r : ℕ) (s : ℂ) {n : ℕ}
    (hn : n ≠ 0) :
    LSeries.term (LSeries.logMul^[r] F.coeff) s n =
      (Real.log n : ℂ) ^ r * F.coeff n / (n : ℂ) ^ s := by
  have h : LSeries.logMul^[r] F.coeff = (fun m : ℕ ↦ Complex.log (m : ℂ)) ^ r * F.coeff := by
    change ((fun m : ℕ ↦ Complex.log (m : ℂ)) * ·)^[r] F.coeff = _
    rw [mul_left_iterate]
  rw [LSeries.term_of_ne_zero hn, h, Pi.mul_apply, Pi.pow_apply, Complex.ofReal_log n.cast_nonneg,
    Complex.ofReal_natCast]

private lemma term_logMul_iterate_eq_zero (F : SelbergClassFunction) {r : ℕ} (hr : r ≠ 0)
    (s : ℂ) {ℓ : ℕ} (hmin : ∀ n, 2 ≤ n → n < ℓ → F.coeff n = 0) {n : ℕ} (hn : n < ℓ) :
    LSeries.term (LSeries.logMul^[r] F.coeff) s n = 0 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · simp
    · rw [term_logMul_iterate F r s one_ne_zero]
      simp [hr]
  · rw [term_logMul_iterate F r s (by omega), hmin n h hn]
    simp

private lemma rpow_div_rpow_le {ℓ n σ : ℝ} (hℓ : 0 < ℓ) (hn : ℓ + 1 ≤ n) (hσ : 2 ≤ σ) :
    ℓ ^ σ / n ^ σ ≤ (ℓ / (ℓ + 1)) ^ (σ - 2) * (ℓ ^ (2 : ℝ) / n ^ (2 : ℝ)) := by
  have hn0 : 0 < n := by linarith
  have hq : 0 < ℓ / n := div_pos hℓ hn0
  rw [← Real.div_rpow hℓ.le hn0.le, ← Real.div_rpow hℓ.le hn0.le]
  have h1 : ℓ / n ≤ ℓ / (ℓ + 1) := div_le_div_of_nonneg_left hℓ.le (by linarith) hn
  have h2 : (ℓ / n) ^ σ = (ℓ / n) ^ (σ - 2) * (ℓ / n) ^ (2 : ℝ) := by
    rw [← Real.rpow_add hq]
    ring_nf
  rw [h2]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hq.le h1 (by linarith)) (by positivity)

/-- **Expansion of the logarithmic derivative of the k-th derivative (Lemma 6, zeros case).**
Let $F$ be a function in the Selberg class with Dirichlet coefficients $a(n)$, write $F^{(k)}$ for
the $k$-th derivative of $F$, let $k \ge 1$, and let $\ell \ge 2$ be such that $a(\ell) \ne 0$
and $a(n) = 0$ for $2 \le n < \ell$. Then there is a real number $E$ such that for every
$s \in \mathbb{C}$ with $\operatorname{Re} s \ge E$,

$$\frac{F^{(k+1)}(s)}{F^{(k)}(s)} = \sum_{l \ge 0} \sum_{n_0, \dots, n_l}
\left(\frac{-1}{a(\ell) (\log \ell)^k}\right)^{l+1} (\log n_0)^{k+1} (\log n_1 \cdots \log n_l)^k
\frac{\ell^{(l+1)s} a(n_0) \cdots a(n_l)}{(n_0 \cdots n_l)^s},$$

where the inner sum runs over the natural numbers $n_0 \ge \ell$ and $n_1, \dots, n_l \ge \ell + 1$,
and the sum over all pairs of $l$ and $(n_0, \dots, n_l)$ converges absolutely.

Source: M. P. Chaudhary, Salem Guiben, Kamel Mazhouda and Mohammed Mekkaoui, *On the a-Points
of the kth Derivative of an L-Function in the Selberg Class*, INTEGERS 24 (2024), Article A11,
Lemma 6 (`integers-2024-A11-lem-6`). -/
theorem hasSum_logDeriv_zero (F : SelbergClassFunction)
    (k : ℕ) (hk : 1 ≤ k) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hℓF : F.coeff ℓ ≠ 0)
    (hmin : ∀ n, 2 ≤ n → n < ℓ → F.coeff n = 0) :
    ∃ E : ℝ, ∀ s : ℂ, E ≤ s.re →
      HasSum (fun p : (Σ l : ℕ, Fin (l + 1) → ℕ) ↦
          if ℓ ≤ p.2 0 ∧ ∀ i : Fin p.1, ℓ + 1 ≤ p.2 i.succ then
            (-1 / (F.coeff ℓ * (Real.log ℓ : ℂ) ^ k)) ^ (p.1 + 1) *
              (Real.log (p.2 0 : ℝ) : ℂ) ^ (k + 1) *
              (∏ i : Fin p.1, (Real.log (p.2 i.succ : ℝ) : ℂ) ^ k) *
              (ℓ : ℂ) ^ (((p.1 + 1 : ℕ) : ℂ) * s) *
              (∏ i, F.coeff (p.2 i)) / ∏ i, ((p.2 i : ℕ) : ℂ) ^ s
          else 0)
        (iteratedDeriv (k + 1) F.toFun s / iteratedDeriv k F.toFun s) := by
  classical
  -- The Dirichlet series of `F` converges absolutely on `Re s > 1`; so do those of
  -- `(log n)^r a(n)`, whose sums give the derivatives of `F` there.
  have habs : LSeries.abscissaOfAbsConv F.coeff ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      (F.lseries y (by simpa using hy)).1
  have hsummable (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
      LSeriesSummable (LSeries.logMul^[r] F.coeff) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re <| by
      rw [LSeries.abscissaOfAbsConv_logPowMul]
      exact habs.trans_lt (by exact_mod_cast hs)
  have hderiv (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
      iteratedDeriv r F.toFun s = (-1) ^ r * LSeries (LSeries.logMul^[r] F.coeff) s := by
    have hEqOn : Set.EqOn F.toFun (LSeries F.coeff) {z : ℂ | 1 < z.re} :=
      fun z hz ↦ (F.lseries z hz).2.symm
    rw [hEqOn.iteratedDeriv_of_isOpen (isOpen_lt continuous_const Complex.continuous_re) r hs]
    exact LSeries_iteratedDeriv r (habs.trans_lt (by exact_mod_cast hs))
  have hk0 : k ≠ 0 := by omega
  have hℓ0 : ℓ ≠ 0 := by omega
  have hℓR : (0 : ℝ) < ℓ := by positivity
  have hlogpos : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast (by omega : 1 < ℓ))
  set D : ℂ := F.coeff ℓ * (Real.log ℓ : ℂ) ^ k with hD
  have hD0 : D ≠ 0 :=
    mul_ne_zero hℓF (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hlogpos.ne'))
  have hDn : 0 < ‖D‖ := norm_pos_iff.mpr hD0
  set ρ : ℝ := (ℓ : ℝ) / ((ℓ : ℝ) + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by
    rw [hρ, div_lt_one (by positivity)]
    linarith
  -- Comparison with the absolutely convergent series at `s = 2`.
  let t₂ := LSeries.term (LSeries.logMul^[k] F.coeff) 2
  have ht₂ : Summable (fun n ↦ ‖t₂ n‖) :=
    (hsummable k (s := 2) (by norm_num)).norm
  let K₁ : ℝ := (ℓ : ℝ) ^ (2 : ℝ) / ‖D‖
  have hK₁ : 0 ≤ K₁ := by positivity
  let K : ℝ := K₁ * ∑' n, ‖t₂ n‖
  have hK : 0 ≤ K := mul_nonneg hK₁ (tsum_nonneg fun _ ↦ norm_nonneg _)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (K + 1) by positivity) hρ1
  refine ⟨2 + N, fun s hs ↦ ?_⟩
  have hs2 : 2 ≤ s.re := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hs1 : 1 < s.re := by linarith
  let t (r : ℕ) := LSeries.term (LSeries.logMul^[r] F.coeff) s
  let c : ℂ := -1 / D * (ℓ : ℂ) ^ s
  have hℓs : (ℓ : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h ↦ hℓ0 (by exact_mod_cast h.1)
  have hlogC : (Real.log ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogpos.ne'
  have hcA : c * t k ℓ = -1 := by
    simp only [c, t, term_logMul_iterate F k s hℓ0, hD]
    field_simp
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_mul] at hcA
    norm_num at hcA
  have hL (r : ℕ) : HasSum (t r) (LSeries (LSeries.logMul^[r] F.coeff) s) :=
    (hsummable r hs1).hasSum
  let f₀ : ℕ → ℂ := fun n ↦ if ℓ ≤ n then c * t (k + 1) n else 0
  let f₁ : ℕ → ℂ := fun n ↦ if ℓ + 1 ≤ n then c * t k n else 0
  let y : ℂ := c * LSeries (LSeries.logMul^[k + 1] F.coeff) s
  let x : ℂ := c * LSeries (LSeries.logMul^[k] F.coeff) s + 1
  have hy : HasSum f₀ y := by
    convert (hL (k + 1)).mul_left c using 1
    funext n
    by_cases h : ℓ ≤ n
    · simp only [f₀, h, ↓reduceIte]
    · simp only [f₀, h, ↓reduceIte, t,
        term_logMul_iterate_eq_zero F (by omega : k + 1 ≠ 0) s hmin (not_le.mp h), mul_zero]
  have hx : HasSum f₁ x := by
    have h := ((hL k).mul_left c).sub (hasSum_ite_eq ℓ (c * t k ℓ))
    rw [hcA, sub_neg_eq_add] at h
    convert h using 1
    funext n
    rcases lt_trichotomy n ℓ with h | rfl | h
    · simp only [f₁, h.ne, ↓reduceIte, t, term_logMul_iterate_eq_zero F hk0 s hmin h, mul_zero,
        sub_zero, ite_self]
    · simp only [f₁, Nat.not_succ_le_self, ↓reduceIte, hcA, sub_self]
    · simp only [f₁, (by omega : ℓ + 1 ≤ n), h.ne', ↓reduceIte, sub_zero]
  have hnorm₀ : Summable (fun n ↦ ‖f₀ n‖) := hy.summable.norm
  have hnorm₁ : Summable (fun n ↦ ‖f₁ n‖) := hx.summable.norm
  let q : ℝ := ∑' n, ‖f₁ n‖
  let B : ℝ := ∑' n, ‖f₀ n‖
  have hq₀ : 0 ≤ q := tsum_nonneg fun _ ↦ norm_nonneg _
  -- The tail beyond `ℓ` is small compared with the leading term.
  have hq₁ : q < 1 := by
    have hcn : ‖c‖ = (ℓ : ℝ) ^ s.re / ‖D‖ := by
      simp only [c, norm_mul, norm_div, norm_neg, norm_one,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hℓ0)]
      ring
    have hbound (n : ℕ) : ‖f₁ n‖ ≤ (ρ ^ (s.re - 2) * K₁) * ‖t₂ n‖ := by
      by_cases h : ℓ + 1 ≤ n
      · have hn0 : n ≠ 0 := by omega
        have hnR : (ℓ : ℝ) + 1 ≤ n := by exact_mod_cast h
        simp only [f₁, h, hn0, ↓reduceIte, norm_mul, hcn, t, t₂, LSeries.norm_term_eq, K₁]
        have hkey := rpow_div_rpow_le hℓR hnR hs2
        set M := ‖(LSeries.logMul^[k] F.coeff) n‖
        have hM : 0 ≤ M / ‖D‖ := by positivity
        calc (ℓ : ℝ) ^ s.re / ‖D‖ * (M / (n : ℝ) ^ s.re)
            = M / ‖D‖ * ((ℓ : ℝ) ^ s.re / (n : ℝ) ^ s.re) := by ring
          _ ≤ M / ‖D‖ * (ρ ^ (s.re - 2) * ((ℓ : ℝ) ^ (2 : ℝ) / (n : ℝ) ^ (2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hkey hM
          _ = ρ ^ (s.re - 2) * ((ℓ : ℝ) ^ (2 : ℝ) / ‖D‖) * (M / (n : ℝ) ^ (2 : ℂ).re) := by
            norm_num
            ring
      · simp only [f₁, h, ↓reduceIte, norm_zero]
        positivity
    have hle := hnorm₁.tsum_le_tsum hbound (ht₂.mul_left _)
    rw [tsum_mul_left] at hle
    have hρN : ρ ^ (s.re - 2) ≤ ρ ^ N := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le (by linarith)
    calc q ≤ ρ ^ (s.re - 2) * K₁ * ∑' n, ‖t₂ n‖ := hle
      _ = ρ ^ (s.re - 2) * K := by ring
      _ ≤ ρ ^ N * (K + 1) :=
        mul_le_mul hρN (by linarith) hK (pow_nonneg hρ0.le N)
      _ < 1 / (K + 1) * (K + 1) := mul_lt_mul_of_pos_right hN (by positivity)
      _ = 1 := by field_simp
  have hx₁ : ‖x‖ < 1 := by
    rw [← hx.tsum_eq]
    exact (norm_tsum_le_tsum_norm hnorm₁).trans_lt hq₁
  let f (l : ℕ) : Fin (l + 1) → ℕ → ℂ := Fin.cases f₀ (fun _ ↦ f₁)
  let T (p : Σ l : ℕ, Fin (l + 1) → ℕ) : ℂ := ∏ i, f p.1 i (p.2 i)
  have hfibre (l : ℕ) : HasSum (fun n ↦ T ⟨l, n⟩) (y * x ^ l) := by
    have h (i : Fin (l + 1)) : HasSum (f l i) (Fin.cases y (fun _ ↦ x) i) :=
      Fin.cases hy (fun _ ↦ hx) i
    have h' (i : Fin (l + 1)) : Summable (fun n ↦ ‖f l i n‖) :=
      Fin.cases hnorm₀ (fun _ ↦ hnorm₁) i
    simpa [T, Fin.prod_univ_succ] using hasSum_prod_pi_of_summable_norm h' h
  have hmajorant (l : ℕ) : HasSum (fun n ↦ ‖T ⟨l, n⟩‖) (B * q ^ l) := by
    have h (i : Fin (l + 1)) : HasSum (fun n ↦ ‖f l i n‖) (Fin.cases B (fun _ ↦ q) i) :=
      Fin.cases hnorm₀.hasSum (fun _ ↦ hnorm₁.hasSum) i
    simpa [T, norm_prod, Fin.prod_univ_succ] using
      hasSum_prod_pi (fun i n ↦ norm_nonneg (f l i n)) h
  have habsT : Summable (fun p ↦ ‖T p‖) := by
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun l ↦ (hmajorant l).summable, ?_⟩
    simp_rw [(hmajorant _).tsum_eq]
    exact ((hasSum_geometric_of_lt_one hq₀ hq₁).mul_left B).summable
  have hT := ((hasSum_geometric_of_norm_lt_one hx₁).mul_left y).sigma_of_hasSum hfibre
    habsT.of_norm
  have hlimit : y * (1 - x)⁻¹ = iteratedDeriv (k + 1) F.toFun s / iteratedDeriv k F.toFun s := by
    rw [hderiv (k + 1) hs1, hderiv k hs1]
    simp only [x, y]
    by_cases hL0 : LSeries (LSeries.logMul^[k] F.coeff) s = 0
    · simp [hL0]
    · field_simp
      ring
  rw [hlimit] at hT
  refine hT.congr_fun ?_
  rintro ⟨l, n⟩
  change (if ℓ ≤ n 0 ∧ ∀ i : Fin l, ℓ + 1 ≤ n i.succ then _ else 0) = ∏ i, f l i (n i)
  rw [show (∏ i, f l i (n i)) = f₀ (n 0) * ∏ i : Fin l, f₁ (n i.succ) from
    Fin.prod_univ_succ _]
  split_ifs with h
  · obtain ⟨h0, hi⟩ := h
    have e0 : f₀ (n 0) =
        c * ((Real.log (n 0 : ℝ) : ℂ) ^ (k + 1) * F.coeff (n 0) / (n 0 : ℂ) ^ s) := by
      simp only [f₀, h0, ↓reduceIte, t, term_logMul_iterate F (k + 1) s
        (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by omega) h0))]
    have e1 (i : Fin l) : f₁ (n i.succ) =
        c * ((Real.log (n i.succ : ℝ) : ℂ) ^ k * F.coeff (n i.succ) / (n i.succ : ℂ) ^ s) := by
      simp only [f₁, hi i, ↓reduceIte, t, term_logMul_iterate F k s
        (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (Nat.succ_pos ℓ) (hi i)))]
    rw [e0, Finset.prod_congr rfl (fun i _ ↦ e1 i), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Fin.prod_univ_succ (fun i ↦ F.coeff (n i)), Fin.prod_univ_succ (fun i ↦ (n i : ℂ) ^ s),
      Complex.cpow_nat_mul]
    simp only [c]
    ring
  · rw [not_and_or, not_le, not_forall] at h
    rcases h with h | ⟨i, hi⟩
    · simp [f₀, not_le.mpr h]
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [f₁, hi, ↓reduceIte]), mul_zero]

end

end MetaMathlibExt.SelbergClassFunction
