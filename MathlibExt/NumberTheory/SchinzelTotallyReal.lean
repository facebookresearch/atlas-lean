/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Multiset.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Schinzel's lower bound for totally real Mahler measure -/

public noncomputable section
namespace Polynomial
open scoped goldenRatio
open Finset
namespace Schinzel

private lemma mean_gt {ι : Type*} [Fintype ι] {d : ℕ} (cd : Fintype.card ι = d) (hd : 0 < d)
    (f : ι → ℝ) (nn : ∀ i, 0 ≤ f i) {c : ℝ} (hc : 0 ≤ c) (h : c ^ d < ∏ i, f i) :
    c < (∑ i, f i) / d := by
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  have am := Real.geom_mean_le_arith_mean (univ : Finset ι) (fun _ ↦ 1) f
    (fun _ _ ↦ zero_le_one) (by simpa [cd] using dp) (fun i _ ↦ nn i)
  simp only [Real.rpow_one, sum_const, card_univ, cd, nsmul_eq_mul, mul_one, one_mul] at am
  have lt := Real.rpow_lt_rpow (pow_nonneg hc d) h (inv_pos.mpr dp)
  exact (Real.pow_rpow_inv_natCast hc hd.ne' ▸ lt).trans_le am

-- For m=max(1,|r|), r²/m⁴ and |1-r²|/m² are complementary nonnegative numbers.
private lemma complement (r : ℝ) : let m := max 1 |r|
    1 - |r| ^ 2 / m ^ 4 = |1 - r| * |-1 - r| / m ^ 2 := by
  dsimp only
  rw [← abs_mul, show (1 - r) * (-1 - r) = |r| ^ 2 - 1 by rw [sq_abs]; ring]
  have xn := abs_nonneg r
  generalize |r| = x at *
  rcases le_total x 1 with h | h
  · have sign : x ^ 2 - 1 ≤ 0 := by nlinarith [(sq_le_sq₀ xn zero_le_one).mpr h]
    rw [max_eq_left h, abs_of_nonpos sign]; ring
  · have sign : 0 ≤ x ^ 2 - 1 := by nlinarith [(sq_le_sq₀ zero_le_one xn).mpr h]
    rw [max_eq_right h, abs_of_nonneg sign]; field_simp [(zero_lt_one.trans_le h).ne']

private lemma numerical {ι : Type*} [Fintype ι] {d : ℕ} (cd : Fintype.card ι = d) (hd : 0 < d)
    (r : ι → ℝ) (h0 : 1 ≤ ∏ i, |r i|) (h1 : 1 ≤ ∏ i, |1 - r i|)
    (hn : 1 ≤ ∏ i, |-1 - r i|) : φ ^ d ≤ (∏ i, max 1 |r i|) ^ 2 := by
  let m (i : ι) := max 1 |r i|
  let M := ∏ i, m i
  let t (i : ι) := |r i| ^ 2 / m i ^ 4
  have mp (i : ι) : 0 < m i := zero_lt_one.trans_le (le_max_left ..)
  have mpos : 0 < M := prod_pos fun i _ ↦ mp i
  have tn (i) : 0 ≤ t i := div_nonneg (sq_nonneg _) (pow_nonneg (mp i).le _)
  have comp (i) : 1 - t i = |1 - r i| * |-1 - r i| / m i ^ 2 := complement _
  have cn (i) : 0 ≤ 1 - t i := by rw [comp]; positivity
  have e : (∏ i, t i) = (∏ i, |r i|) ^ 2 / M ^ 4 := by simp only [t, prod_div_distrib, prod_pow, M]
  have ec : (∏ i, (1 - t i)) = (∏ i, |1 - r i|) * (∏ i, |-1 - r i|) / M ^ 2 := by
    simp only [comp, prod_div_distrib, prod_mul_distrib, prod_pow, M]
  by_contra! small
  change M ^ 2 < φ ^ d at small
  have pos := Real.goldenRatio_pos
  have invlt : (φ⁻¹) ^ d < 1 / M ^ 2 := by
    rw [inv_pow, one_div]; exact (inv_lt_inv₀ (pow_pos pos _) (sq_pos_of_pos mpos)).mpr small
  have v : (φ⁻¹) ^ d < ∏ i, (1 - t i) := invlt.trans_le (by
    rw [ec]; gcongr; exact one_le_mul_of_one_le_of_one_le h1 hn)
  have u : (φ⁻¹ ^ 2) ^ d < ∏ i, t i := by
    rw [e, ← pow_mul, Nat.mul_comm, pow_mul]
    calc
      _ < (1 / M ^ 2) ^ 2 := (sq_lt_sq₀ (by positivity) (by positivity)).mpr invlt
      _ = 1 / M ^ 4 := by ring
      _ ≤ _ := by gcongr; exact one_le_pow₀ h0
  have a := mean_gt cd hd t tn (sq_nonneg _) u
  have b := mean_gt cd hd _ cn (inv_nonneg.mpr pos.le) v
  have id : φ⁻¹ ^ 2 + φ⁻¹ = 1 := by rw [Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq]; ring
  have den : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have total : (∑ i, t i) / d + (∑ i, (1 - t i)) / d = 1 := by
    rw [← add_div, sum_sub_distrib, sum_const, card_univ, cd]; simp [nsmul_eq_mul, den]
  linarith

end Schinzel

open Schinzel in
/-- **Schinzel's totally real Mahler-measure bound.** Let $p$ be a monic integer polynomial of
positive degree $d$. Suppose all its roots are real and none equals $0$, $1$ or $-1$. Its
multiplicative Mahler measure satisfies $M(p)^2\ge\varphi^d$, where $\varphi=(1+\sqrt5)/2$.

Source: C. Smyth, *The Mahler measure of algebraic numbers: a survey*, in *Number Theory and
Polynomials*, London Mathematical Society Lecture Note Series 352 (2008), 322–349,
[DOI](https://doi.org/10.1017/CBO9780511721274.021), read in
[arXiv:math/0701397v2](https://arxiv.org/pdf/math/0701397v2), §6.1, (22), p. 330 (PDF p. 9).
Smyth credits Schinzel [137] for $M(\alpha)\ge\varphi^{d/2}$ for a totally real algebraic
integer $\alpha\notin\{0,\pm1\}$ of degree $d$. The monic polynomial version, including
reducible polynomials and repeated roots, is proved here. -/
theorem schinzel_totally_real_mahlerMeasure (p : ℤ[X]) (mon : p.Monic) (hd : 0 < p.natDegree)
    (real : ∀ z ∈ p.aroots ℂ, z.im = 0) (h0 : p.eval 0 ≠ 0) (h1 : p.eval 1 ≠ 0)
    (hn : p.eval (-1) ≠ 0) : φ ^ p.natDegree ≤ (p.map (Int.castRingHom ℂ)).mahlerMeasure ^ 2 := by
  classical
  let P := p.map (Int.castRingHom ℂ)
  let s := P.roots
  let r (i : s) := (i : ℂ).re
  have pm : P.Monic := mon.map _
  have cd : Fintype.card s = p.natDegree := by
    rw [Multiset.card_coe, ← (IsAlgClosed.splits P).natDegree_eq_card_roots, mon.natDegree_map]
  have ri (i : s) : (i : ℂ) = (r i : ℂ) := by
    apply Complex.ext; · rfl
    rw [Complex.ofReal_im]; exact real _ (Multiset.count_pos.mp (Nat.zero_lt_of_lt i.2.isLt))
  have prodR {α : Type} [CommMonoid α] (f : ℂ → α) : (s.map f).prod = ∏ i : s, f i := by
    change _ = (univ.val.map (fun i : s ↦ f (i : ℂ))).prod; rw [Multiset.map_univ]
  have mm : P.mahlerMeasure = ∏ i, max 1 |r i| := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, pm.leadingCoeff, norm_one, one_mul]
    change (s.map _).prod = _; rw [prodR]
    exact prod_congr rfl fun i _ ↦ by rw [ri i, Complex.norm_real, Real.norm_eq_abs]
  have vals (k : ℤ) (hk : p.eval k ≠ 0) : 1 ≤ ∏ i, |(k : ℝ) - r i| := by
    have intle : (1 : ℤ) ≤ |p.eval k| := by
      rcases lt_or_gt_of_ne hk with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    have lb : (1 : ℝ) ≤ |((p.eval k : ℤ) : ℝ)| := by exact_mod_cast intle
    have value : P.eval (k : ℂ) = ((p.eval k : ℤ) : ℂ) := eval_map_apply (f := Int.castRingHom ℂ) _
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots_of_monic pm] at value
    change (s.map _).prod = _ at value; rw [prodR] at value
    have eq := congrArg norm value
    rw [norm_prod] at eq
    have conv (i : s) : ‖(k : ℂ) - (i : ℂ)‖ = |(k : ℝ) - r i| := by
      rw [ri i]; exact_mod_cast Complex.norm_real ((k : ℝ) - r i)
    simp_rw [conv] at eq
    have cast := Complex.norm_intCast (p.eval k)
    rwa [← cast, ← eq] at lb
  rw [show (p.map (Int.castRingHom ℂ)).mahlerMeasure = _ from mm]
  exact numerical cd hd r (by simpa using vals 0 h0) (by simpa using vals 1 h1)
    (by simpa using vals (-1) hn)

/-- **The golden-ratio quadratic attains Schinzel's bound.** The roots of $X^2-X-1$ are the
real numbers $\varphi$ and $(1-\sqrt5)/2=-1/\varphi$, and its Mahler measure is $\varphi$.

Source: C. Smyth, *The Mahler measure of algebraic numbers: a survey*, in *Number Theory and
Polynomials*, LMS Lecture Note Series 352 (2008), 322–349,
[DOI](https://doi.org/10.1017/CBO9780511721274.021), read in
[arXiv:math/0701397v2](https://arxiv.org/pdf/math/0701397v2), §6.1, (22), p. 330 (PDF p. 9)
for the bound attributed there to Schinzel [137] (not read). Attainment by this polynomial is
verified here. -/
theorem schinzel_totally_real_mahlerMeasure_sharp : let p := (X ^ 2 - X - 1 : ℤ[X])
    p.aroots ℂ = {(φ : ℂ), (ψ : ℂ)} ∧ (p.map (Int.castRingHom ℂ)).mahlerMeasure = φ := by
  let P := (X ^ 2 - X - 1 : ℤ[X]).map (Int.castRingHom ℂ)
  have fac : P = (X - C (φ : ℂ)) * (X - C (ψ : ℂ)) := by
    apply Polynomial.funext; intro z
    simp only [P, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one, eval_sub,
      eval_pow, eval_X, eval_one, eval_mul, eval_C]
    have add : (φ : ℂ) + (ψ : ℂ)=1 := by exact_mod_cast Real.goldenRatio_add_goldenConj
    have mul : (φ : ℂ) * (ψ : ℂ) = -1 := by exact_mod_cast Real.goldenRatio_mul_goldenConj
    linear_combination z * add - mul
  change P.roots = _ ∧ P.mahlerMeasure = _
  rw [fac, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,
    roots_X_sub_C, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C]
  refine ⟨rfl, ?_⟩
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos,
    abs_of_neg Real.goldenConj_neg, max_eq_left (by linarith [Real.neg_one_lt_goldenConj] : -ψ ≤ 1),
    max_eq_right Real.one_lt_goldenRatio.le, mul_one]

end Polynomial
