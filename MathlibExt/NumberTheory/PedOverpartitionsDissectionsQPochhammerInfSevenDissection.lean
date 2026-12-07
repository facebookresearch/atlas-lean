/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Ramanujan's 7-dissection of Euler's product

For a complex number `q` with `‖q‖ < 1`, write `f_k = (q^k; q^k)_∞` and `f(a, b)` for Ramanujan's
general theta function. This file proves Ramanujan's 7-dissection

  `f_1 = f_49 (B(q^7)/C(q^7) - q A(q^7)/B(q^7) - q^2 + q^5 C(q^7)/A(q^7))`,

where `A(x) = f(-x^3, -x^4)`, `B(x) = f(-x^2, -x^5)` and `C(x) = f(-x, -x^6)`
(`MetaMathlibExt.qPochhammerInf_seven_dissection`).

The proof writes `q = s^2` and expands every series as a sum of signed powers of `s`. By the
Jacobi triple product, `f_1 = f(-q, -q^2)` is the pentagonal series, which is split into its
residue classes modulo `7`. The class of index `-1` gives `-q^2 f_49`, and the other six classes
pair up into three sums. For `x = q^{7k}` (`k = 1, 2, 3`) and `Q = q^49`, each such pair is the
corresponding quotient of theta functions times `f_49`: expanding the product
`f(x, Q/x) f(-Q x^2, -Q/x^2)` as a double series over `ℤ × ℤ` and regrouping it along the
residues modulo `3` gives that pair of sums times `(Q^2; Q^2)_∞`, while the triple product turns
the same product into `(Q^2; Q^2)_∞ (Q; Q)_∞ f(-x^2, -Q/x^2) / f(-x, -Q/x)`.

## Main statements

* `MetaMathlibExt.qPochhammerInf_seven_dissection`

## References

* Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with Even
  Parts Distinct*, INTEGERS 25 (2025), Article A69, Lemma 6.
-/

namespace MetaMathlibExt

open QPochhammer

local notation "P" => qPochhammerInfRaw

section Monomials

variable {s : ℂ}

/-- The signed monomial `(-1)^σ s^e`. -/
private noncomputable def mono (s : ℂ) (σ e : ℤ) : ℂ := (-1) ^ σ * s ^ e

private lemma mono_mul (hs : s ≠ 0) (a b c d : ℤ) :
    mono s a b * mono s c d = mono s (a + c) (b + d) := by
  unfold mono
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_add₀ hs]
  ring

private lemma mono_congr {a b c d : ℤ} (h1 : Even (a - c)) (h2 : b = d) :
    mono s a b = mono s c d := by
  unfold mono
  have h : (-1 : ℂ) ^ a = (-1) ^ c := by
    rw [show a = (a - c) + c by ring, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      h1.neg_one_zpow, one_mul]
  rw [h, h2]

private lemma neg_mono (a b : ℤ) : -mono s a b = mono s (a + 1) b := by
  unfold mono
  rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  ring

private lemma norm_mono (a b : ℤ) : ‖mono s a b‖ = ‖s‖ ^ b := by
  simp [mono, norm_zpow]

private lemma summable_zpow_quad {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (α β γ : ℤ) (hα : 1 ≤ α) :
    Summable (fun n : ℤ => r ^ (α * n ^ 2 + β * n + γ)) := by
  have hb : ∀ n : ℤ, |n| + (γ - (|β| + 1) ^ 2) ≤ α * n ^ 2 + β * n + γ := by
    intro n
    have h1 : |n| ^ 2 ≤ α * n ^ 2 := by
      rw [sq_abs]
      nlinarith [sq_nonneg n]
    have h2 : -(|β| * |n|) ≤ β * n := by
      have h := neg_abs_le (β * n)
      rwa [abs_mul] at h
    nlinarith [sq_nonneg (|n| - (|β| + 1)), mul_nonneg (abs_nonneg n) (abs_nonneg β),
      abs_nonneg n]
  have hle : ∀ n : ℤ, r ^ (α * n ^ 2 + β * n + γ) ≤ r ^ (γ - (|β| + 1) ^ 2) * r ^ |n| := by
    intro n
    rw [← zpow_add₀ hr0.ne']
    exact zpow_le_zpow_right_of_le_one₀ hr0 hr1.le (by linarith [hb n])
  refine Summable.of_nonneg_of_le (fun n => (zpow_pos hr0 _).le) hle (Summable.mul_left _ ?_)
  apply Summable.of_nat_of_neg
  · simpa using summable_geometric_of_lt_one hr0.le hr1
  · simpa using summable_geometric_of_lt_one hr0.le hr1

private lemma summable_mono (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (σ e : ℤ → ℤ) (α β γ : ℤ) (hα : 1 ≤ α)
    (he : ∀ n, e n = α * n ^ 2 + β * n + γ) :
    Summable (fun n : ℤ => ‖mono s (σ n) (e n)‖) := by
  simp_rw [norm_mono, he]
  exact summable_zpow_quad (norm_pos_iff.mpr hs0) hs α β γ hα

end Monomials

section ThetaTerms

private lemma two_mul_tri (n : ℤ) : 2 * ((n * (n + 1) / 2).toNat : ℤ) = n * (n + 1) := by
  have hn : 0 ≤ n * (n + 1) := by
    rcases le_or_gt 0 n with h | h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg hn (by decide))]
  exact Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self n)

private lemma two_mul_tri' (n : ℤ) : 2 * ((n * (n - 1) / 2).toNat : ℤ) = n * (n - 1) := by
  have h := two_mul_tri (-n)
  rwa [show -n * (-n + 1) = n * (n - 1) by ring] at h

variable {s : ℂ}

private lemma term_neg (hs : s ≠ 0) {a b : ℂ} (c d : ℕ) (ha : a = s ^ (2 * c))
    (hb : b = s ^ (2 * d)) (n : ℤ) :
    ramanujanThetaTerm (-a) (-b) n = mono s n (c * n * (n + 1) + d * n * (n - 1)) := by
  have hU := two_mul_tri n
  have hV := two_mul_tri' n
  unfold ramanujanThetaTerm
  rw [ha, hb, neg_pow, neg_pow (s ^ (2 * d)), ← pow_mul, ← pow_mul]
  have e1 : ∀ m N : ℕ, (-1 : ℂ) ^ m * s ^ N = mono s m N := by
    intro m N
    simp [mono, zpow_natCast]
  rw [e1, e1, mono_mul hs]
  refine mono_congr ?_ (by push_cast; linear_combination (c : ℤ) * hU + (d : ℤ) * hV)
  rw [show ((n * (n + 1) / 2).toNat : ℤ) + ((n * (n - 1) / 2).toNat : ℤ) - n = n * (n - 1) by
    linarith]
  exact Int.even_mul_pred_self n

private lemma term_pos (hs : s ≠ 0) {a b : ℂ} (c d : ℕ) (ha : a = s ^ (2 * c))
    (hb : b = s ^ (2 * d)) (n : ℤ) :
    ramanujanThetaTerm a b n = mono s 0 (c * n * (n + 1) + d * n * (n - 1)) := by
  have hU := two_mul_tri n
  have hV := two_mul_tri' n
  unfold ramanujanThetaTerm
  rw [ha, hb, ← pow_mul, ← pow_mul]
  have e1 : ∀ N : ℕ, s ^ N = mono s 0 N := by
    intro N
    simp [mono, zpow_natCast]
  rw [e1, e1, mono_mul hs]
  exact mono_congr (by simp) (by push_cast; linear_combination (c : ℤ) * hU + (d : ℤ) * hV)

private lemma theta_neg (hs : s ≠ 0) {a b : ℂ} (c d : ℕ) (ha : a = s ^ (2 * c))
    (hb : b = s ^ (2 * d)) :
    ramanujanThetaRaw (-a) (-b) = ∑' n : ℤ, mono s n (c * n * (n + 1) + d * n * (n - 1)) :=
  tsum_congr (term_neg hs c d ha hb)

private lemma theta_pos (hs : s ≠ 0) {a b : ℂ} (c d : ℕ) (ha : a = s ^ (2 * c))
    (hb : b = s ^ (2 * d)) :
    ramanujanThetaRaw a b = ∑' n : ℤ, mono s 0 (c * n * (n + 1) + d * n * (n - 1)) :=
  tsum_congr (term_pos hs c d ha hb)

end ThetaTerms

section Products

private lemma norm_pow_lt_one {x : ℂ} (hx : ‖x‖ < 1) {n : ℕ} (hn : n ≠ 0) : ‖x ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hx hn

private lemma norm_mul_lt_one {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ 1 * ‖y‖ := by gcongr
    _ < 1 := by simpa using hy

private lemma P_mul_neg (a Q : ℂ) (hQ : ‖Q‖ < 1) : P a Q * P (-a) Q = P (a ^ 2) (Q ^ 2) := by
  refine ((hasProd_qPochhammerInf a Q hQ).mul (hasProd_qPochhammerInf (-a) Q hQ)).unique ?_
  refine (hasProd_qPochhammerInf (a ^ 2) (Q ^ 2) (norm_pow_lt_one hQ two_ne_zero)).congr_fun ?_
  intro n
  ring

private lemma P_split_two (a Q : ℂ) (hQ : ‖Q‖ < 1) : P a Q = P a (Q ^ 2) * P (a * Q) (Q ^ 2) := by
  rw [qPochhammerInfRaw_split a Q hQ 2, Fin.prod_univ_two]
  simp

private lemma P_ne_zero (a Q : ℂ) (ha : ‖a‖ < 1) (hQ : ‖Q‖ < 1) : P a Q ≠ 0 := by
  rw [qPochhammerInfRaw_eq_tprod]
  have hfac : ∀ n : ℕ, (1 : ℂ) + -(a * Q ^ n) ≠ 0 := by
    intro n h
    have h1 : a * Q ^ n = 1 := by linear_combination -h
    have h2 : ‖a * Q ^ n‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖a‖ * ‖Q‖ ^ n ≤ ‖a‖ * 1 := by
            gcongr
            exact pow_le_one₀ (norm_nonneg _) hQ.le
        _ < 1 := by simpa using ha
    rw [h1, norm_one] at h2
    exact lt_irrefl _ h2
  have hsum : Summable (fun n : ℕ => ‖-(a * Q ^ n)‖) := by
    simp only [norm_neg, norm_mul, norm_pow]
    exact (summable_geometric_of_lt_one (norm_nonneg _) hQ).mul_left _
  simpa [sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable hfac hsum

/-- Euler's product as the theta function `f(-x, -x^2)`. -/
private lemma P_eq_theta (x : ℂ) (hx : ‖x‖ < 1) : P x x = ramanujanThetaRaw (-x) (-(x ^ 2)) := by
  have e : (-x) * -(x ^ 2) = x ^ 3 := by ring
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (by rw [e]; exact norm_pow_lt_one hx (by norm_num)),
    e, neg_neg, neg_neg, qPochhammerInfRaw_split x x hx 3, Fin.prod_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, mul_one, pow_one]
  rw [show x * x = x ^ 2 by ring, show x * x ^ 2 = x ^ 3 by ring]
  ring

/-- The product side of the quintuple product identity. -/
private lemma theta_prod (u w : ℂ) (hu : ‖u‖ < 1) (hw : ‖w‖ < 1) :
    ramanujanThetaRaw (-u) (-(u * w)) *
        (ramanujanThetaRaw u (u * w) * ramanujanThetaRaw (-(u ^ 4 * w)) (-w)) =
      P ((u ^ 2 * w) ^ 2) ((u ^ 2 * w) ^ 2) * P (u ^ 2 * w) (u ^ 2 * w) *
        ramanujanThetaRaw (-u ^ 2) (-w) := by
  have hQ : ‖u ^ 2 * w‖ < 1 := norm_mul_lt_one (norm_pow_lt_one hu two_ne_zero) hw
  have hQ2 : ‖(u ^ 2 * w) ^ 2‖ < 1 := norm_pow_lt_one hQ two_ne_zero
  have e1 : (-u) * -(u * w) = u ^ 2 * w := by ring
  have e2 : u * (u * w) = u ^ 2 * w := by ring
  have e3 : -(u ^ 4 * w) * -w = (u ^ 2 * w) ^ 2 := by ring
  have e4 : (-u ^ 2) * -w = u ^ 2 * w := by ring
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (by rw [e1]; exact hQ), e1,
    ramanujanThetaRaw_eq_qPochhammerInfRaw (by rw [e2]; exact hQ), e2,
    ramanujanThetaRaw_eq_qPochhammerInfRaw (by rw [e3]; exact hQ2), e3,
    ramanujanThetaRaw_eq_qPochhammerInfRaw (by rw [e4]; exact hQ), e4]
  simp only [neg_neg]
  have h3 : P (u ^ 2) (u ^ 2 * w) =
      P (u ^ 2) ((u ^ 2 * w) ^ 2) * P (u ^ 4 * w) ((u ^ 2 * w) ^ 2) := by
    rw [P_split_two _ _ hQ, show u ^ 2 * (u ^ 2 * w) = u ^ 4 * w by ring]
  have h4 : P w (u ^ 2 * w) = P w ((u ^ 2 * w) ^ 2) * P ((u * w) ^ 2) ((u ^ 2 * w) ^ 2) := by
    rw [P_split_two _ _ hQ, show w * (u ^ 2 * w) = (u * w) ^ 2 by ring]
  rw [h3, h4, ← P_mul_neg u _ hQ, ← P_mul_neg (u * w) _ hQ]
  ring

end Products

section Series

variable {s : ℂ}

/-- The double-series side of the quintuple product identity. -/
private lemma theta_series (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k : ℤ) :
    (∑' m : ℤ, mono s 0 (49 * m ^ 2 + (14 * k - 49) * m)) *
        (∑' n : ℤ, mono s n (98 * n ^ 2 + 28 * k * n)) =
      (∑' i : ℤ, mono s i (294 * i ^ 2 - 98 * i)) *
        ((∑' j : ℤ, mono s j (147 * j ^ 2 + (42 * k - 49) * j)) +
          ∑' j : ℤ, mono s j (147 * j ^ 2 + (42 * k + 49) * j + 14 * k)) := by
  set G : ℤ → ℤ → ℂ := fun r j =>
    mono s j (147 * j ^ 2 + (98 * r - 49 + 42 * k) * j + (49 * r ^ 2 - 49 * r + 14 * k * r))
  set H : ℤ → ℤ → ℂ := fun r c => mono s c (294 * c ^ 2 + (98 - 196 * r) * c)
  have h1 : Summable (fun m : ℤ => ‖mono s 0 (49 * m ^ 2 + (14 * k - 49) * m)‖) :=
    summable_mono hs0 hs (fun _ => 0) _ 49 (14 * k - 49) 0 (by norm_num) (fun m => by ring)
  have h2 : Summable (fun n : ℤ => ‖mono s n (98 * n ^ 2 + 28 * k * n)‖) :=
    summable_mono hs0 hs (fun n => n) _ 98 (28 * k) 0 (by norm_num) (fun n => by ring)
  have hG' : ∀ r, Summable (fun j => ‖G r j‖) := fun r =>
    summable_mono hs0 hs (fun j => j) _ 147 _ _ (by norm_num) (fun j => rfl)
  have hH' : ∀ r, Summable (fun c => ‖H r c‖) := fun r =>
    summable_mono hs0 hs (fun c => c) _ 294 (98 - 196 * r) 0 (by norm_num) (fun c => by ring)
  let e : Fin 3 × (ℤ × ℤ) ≃ ℤ × ℤ :=
    { toFun := fun x => (x.2.1 + (x.1 : ℕ) - 2 * x.2.2, x.2.1 + x.2.2)
      invFun := fun y => (⟨((y.1 + 2 * y.2) % 3).toNat, by omega⟩,
        ((y.1 + 2 * y.2) / 3, y.2 - (y.1 + 2 * y.2) / 3))
      left_inv := by
        rintro ⟨r, j, c⟩
        have hr := r.isLt
        ext <;> simp <;> omega
      right_inv := by
        rintro ⟨m, n⟩
        ext
        · simp
          omega
        · simp }
  have hsum := e.hasSum_iff.mpr (summable_mul_of_summable_norm h1 h2).hasSum
  have hfib : ∀ r : Fin 3, HasSum (fun x : ℤ × ℤ =>
      mono s 0 (49 * (e (r, x)).1 ^ 2 + (14 * k - 49) * (e (r, x)).1) *
        mono s (e (r, x)).2 (98 * (e (r, x)).2 ^ 2 + 28 * k * (e (r, x)).2))
      ((∑' j, G (r : ℕ) j) * ∑' c, H (r : ℕ) c) := by
    intro r
    rw [tsum_mul_tsum_of_summable_norm (hG' _) (hH' _)]
    convert (summable_mul_of_summable_norm (hG' (r : ℕ)) (hH' (r : ℕ))).hasSum using 1
    funext x
    simp only [e, Equiv.coe_fn_mk, G, H]
    rw [mono_mul hs0, mono_mul hs0]
    exact mono_congr (by simp) (by ring)
  have hall := (hsum.prod_fiberwise hfib).unique (hasSum_fintype _)
  rw [tsum_mul_tsum_of_summable_norm h1 h2, hall, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  have hH0 : ∑' c, H 0 c = ∑' i : ℤ, mono s i (294 * i ^ 2 - 98 * i) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr (fun c => ?_)
    simp only [Equiv.neg_apply, H]
    exact mono_congr (Int.even_iff.mpr (by omega)) (by ring)
  have hH1 : ∑' c, H 1 c = ∑' i : ℤ, mono s i (294 * i ^ 2 - 98 * i) :=
    tsum_congr (fun c => mono_congr (by simp) (by ring))
  have hH2 : ∑' c, H 2 c = 0 := by
    have h : ∑' c, H 2 c = -∑' c, H 2 c := by
      conv_lhs => rw [← (Equiv.subLeft (1 : ℤ)).tsum_eq]
      rw [← tsum_neg]
      refine tsum_congr (fun c => ?_)
      simp only [Equiv.subLeft_apply, H, neg_mono]
      exact mono_congr (Int.even_iff.mpr (by omega)) (by ring)
    linear_combination h / 2
  have hG0 : ∑' j, G 0 j = ∑' j : ℤ, mono s j (147 * j ^ 2 + (42 * k - 49) * j) :=
    tsum_congr (fun j => mono_congr (by simp) (by ring))
  have hG1 : ∑' j, G 1 j = ∑' j : ℤ, mono s j (147 * j ^ 2 + (42 * k + 49) * j + 14 * k) :=
    tsum_congr (fun j => mono_congr (by simp) (by ring))
  rw [hH0, hH1, hH2, hG0, hG1]
  ring

end Series

section Pentagonal

variable {s : ℂ}

/-- The pentagonal series term `(-1)^n s^{n(3n-1)}`. -/
private noncomputable def pent (s : ℂ) (n : ℤ) : ℂ := mono s n (3 * n ^ 2 - n)

private noncomputable def gA (s : ℂ) (k j : ℤ) : ℂ := mono s j (147 * j ^ 2 + (42 * k - 49) * j)

private noncomputable def gB (s : ℂ) (k j : ℤ) : ℂ :=
  mono s j (147 * j ^ 2 + (42 * k + 49) * j + 14 * k)

private noncomputable def eul (s : ℂ) (j : ℤ) : ℂ := mono s j (147 * j ^ 2 - 49 * j)

private lemma tsum_split_seven (f : ℤ → ℂ) (hf : Summable f) :
    ∑' n, f n = ∑ r : Fin 7, ∑' m : ℤ, f (m * 7 + (r : ℕ)) := by
  let e : Fin 7 × ℤ ≃ ℤ := (Equiv.prodComm (Fin 7) ℤ).trans (Int.divModEquiv 7).symm
  have h1 := e.hasSum_iff.mpr hf.hasSum
  have h2 : ∀ r : Fin 7, HasSum (fun m : ℤ => f (e (r, m))) (∑' m : ℤ, f (m * 7 + (r : ℕ))) := by
    intro r
    refine (hf.comp_injective (i := fun m : ℤ => m * 7 + (r : ℕ)) ?_).hasSum
    intro a b h
    simp only at h
    omega
  exact (h1.prod_fiberwise h2).unique (hasSum_fintype _)

private lemma classA (hs0 : s ≠ 0) (k r : ℤ) (hr : r = k - 1) :
    ∑' m : ℤ, pent s (m * 7 + r) = mono s (k - 1) ((k - 1) * (3 * k - 4)) * ∑' j, gA s k j := by
  subst hr
  rw [← tsum_mul_left]
  refine tsum_congr (fun m => ?_)
  rw [pent, gA, mono_mul hs0]
  exact mono_congr (Int.even_iff.mpr (by omega)) (by ring)

private lemma classB (hs0 : s ≠ 0) (k r : ℤ) (hr : r = 6 - k) :
    ∑' m : ℤ, pent s (m * 7 + r) = mono s (k - 1) ((k - 1) * (3 * k - 4)) * ∑' j, gB s k j := by
  subst hr
  rw [← (Equiv.subLeft (-1 : ℤ)).tsum_eq (gB s k), ← tsum_mul_left]
  refine tsum_congr (fun m => ?_)
  rw [Equiv.subLeft_apply, pent, gB, mono_mul hs0]
  exact mono_congr (Int.even_iff.mpr (by omega)) (by ring)

private lemma classC (hs0 : s ≠ 0) (r : ℤ) (hr : r = 6) :
    ∑' m : ℤ, pent s (m * 7 + r) = mono s 1 4 * ∑' j, eul s j := by
  subst hr
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (eul s), ← tsum_mul_left]
  refine tsum_congr (fun m => ?_)
  simp only [Equiv.coe_addRight, pent, eul]
  rw [mono_mul hs0]
  exact mono_congr (Int.even_iff.mpr (by omega)) (by ring)

/-- One residue-class pair of the pentagonal series as a quotient of theta functions. -/
private lemma pair_eq (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k l : ℕ) (hk : 1 ≤ k)
    (hkl : 2 * k + l = 7) :
    (∑' j, gA s k j) + ∑' j, gB s k j =
      P (s ^ 98) (s ^ 98) * ramanujanThetaRaw (-(s ^ (14 * k)) ^ 2) (-(s ^ (14 * l))) /
        ramanujanThetaRaw (-(s ^ (14 * k))) (-(s ^ (14 * k) * s ^ (14 * l))) := by
  have hu : ‖s ^ (14 * k)‖ < 1 := norm_pow_lt_one hs (by omega)
  have hw : ‖s ^ (14 * l)‖ < 1 := norm_pow_lt_one hs (by omega)
  have h98 : ‖s ^ 98‖ < 1 := norm_pow_lt_one hs (by norm_num)
  have hQ : (s ^ (14 * k)) ^ 2 * s ^ (14 * l) = s ^ 98 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hl' : (l : ℤ) = 7 - 2 * k := by omega
  have hprod := theta_prod _ _ hu hw
  rw [hQ] at hprod
  have hR1 : ramanujanThetaRaw (s ^ (14 * k)) (s ^ (14 * k) * s ^ (14 * l)) =
      ∑' m : ℤ, mono s 0 (49 * m ^ 2 + (14 * (k : ℤ) - 49) * m) := by
    rw [theta_pos hs0 (7 * k) (7 * k + 7 * l) (by ring) (by ring)]
    refine tsum_congr (fun m => mono_congr (by simp) ?_)
    push_cast
    rw [hl']
    ring
  have hR2 : ramanujanThetaRaw (-((s ^ (14 * k)) ^ 4 * s ^ (14 * l))) (-(s ^ (14 * l))) =
      ∑' n : ℤ, mono s n (98 * n ^ 2 + 28 * (k : ℤ) * n) := by
    rw [theta_neg hs0 (28 * k + 7 * l) (7 * l) (by ring) (by ring)]
    refine tsum_congr (fun n => mono_congr (by simp) ?_)
    push_cast
    rw [hl']
    ring
  have hR3 : P ((s ^ 98) ^ 2) ((s ^ 98) ^ 2) = ∑' i : ℤ, mono s i (294 * i ^ 2 - 98 * i) := by
    rw [P_eq_theta _ (norm_pow_lt_one h98 two_ne_zero), theta_neg hs0 98 196 (by ring) (by ring)]
    exact tsum_congr (fun i => mono_congr (by simp) (by push_cast; ring))
  have hY : ramanujanThetaRaw (-(s ^ (14 * k))) (-(s ^ (14 * k) * s ^ (14 * l))) ≠ 0 := by
    have e : -(s ^ (14 * k)) * -(s ^ (14 * k) * s ^ (14 * l)) = s ^ 98 := by
      rw [← hQ]
      ring
    rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (by rw [e]; exact h98), e, neg_neg, neg_neg]
    exact mul_ne_zero (mul_ne_zero (P_ne_zero _ _ h98 h98) (P_ne_zero _ _ hu h98))
      (P_ne_zero _ _ (norm_mul_lt_one hu hw) h98)
  have hP2 : P ((s ^ 98) ^ 2) ((s ^ 98) ^ 2) ≠ 0 :=
    P_ne_zero _ _ (norm_pow_lt_one h98 two_ne_zero) (norm_pow_lt_one h98 two_ne_zero)
  rw [hR1, hR2, theta_series hs0 hs k, ← hR3] at hprod
  rw [eq_div_iff hY]
  apply mul_left_cancel₀ hP2
  simp only [gA, gB]
  linear_combination hprod

end Pentagonal

/-- **Ramanujan's 7-dissection of Euler's product.** Let $q$ be a complex number with
$|q| < 1$. For $k \ge 1$ let $f_k = (q^k; q^k)_\infty = \prod_{n \ge 0} (1 - q^k q^{kn})$, and
for complex $a$, $b$ with $|a|, |b| < 1$ let $f(a, b) = \sum_{n \in \mathbb{Z}} a^{n(n+1)/2}
b^{n(n-1)/2}$ be Ramanujan's general theta function; all these products and series converge,
so the raw infinite product and the raw theta sum take these values. For $|x| < 1$ put
$A(x) = f(-x^3, -x^4)$, $B(x) = f(-x^2, -x^5)$ and $C(x) = f(-x, -x^6)$. Then
$f_1 = f_{49} \left( B(q^7)/C(q^7) - q A(q^7)/B(q^7) - q^2 + q^5 C(q^7)/A(q^7) \right)$.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, Lemma 6 (`integers-2025-A69-lem-6`). -/
public theorem qPochhammerInf_seven_dissection (q : ℂ) (hq : ‖q‖ < 1) :
    let A : ℂ → ℂ := fun x => ramanujanThetaRaw (-x ^ 3) (-x ^ 4)
    let B : ℂ → ℂ := fun x => ramanujanThetaRaw (-x ^ 2) (-x ^ 5)
    let C : ℂ → ℂ := fun x => ramanujanThetaRaw (-x) (-x ^ 6)
    qPochhammerInfRaw q q =
      qPochhammerInfRaw (q ^ 49) (q ^ 49) *
        (B (q ^ 7) / C (q ^ 7) - q * A (q ^ 7) / B (q ^ 7) - q ^ 2 + q ^ 5 * C (q ^ 7) / A (q ^ 7))
    := by
  intro A B C
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [A, B, C, ramanujanThetaRaw_zero_left, qPochhammerInfRaw]
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq q (n := 2) (by norm_num)
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hq0
  have hs : ‖s‖ < 1 := (sq_lt_one_iff₀ (norm_nonneg _)).mp (by rw [← norm_pow]; exact hq)
  have h98 : ‖s ^ 98‖ < 1 := norm_pow_lt_one hs (by norm_num)
  have hpent : P (s ^ 2) (s ^ 2) = ∑' n : ℤ, pent s n := by
    rw [P_eq_theta _ hq, theta_neg hs0 1 2 (by ring) (by ring)]
    exact tsum_congr (fun n => mono_congr (by simp) (by push_cast; ring))
  have heul : P (s ^ 98) (s ^ 98) = ∑' j : ℤ, eul s j := by
    rw [P_eq_theta _ h98, theta_neg hs0 49 98 (by ring) (by ring)]
    exact tsum_congr (fun n => mono_congr (by simp) (by push_cast; ring))
  have hsum : Summable (pent s) := Summable.of_norm
    (summable_mono hs0 hs (fun n => n) _ 3 (-1) 0 (by norm_num) (fun n => by ring))
  have hsplit := tsum_split_seven (pent s) hsum
  simp only [Fin.sum_univ_seven] at hsplit
  have r0 : (((0 : Fin 7) : ℕ) : ℤ) = 1 - 1 := by simp
  have r1 : (((1 : Fin 7) : ℕ) : ℤ) = 2 - 1 := by simp
  have r2 : (((2 : Fin 7) : ℕ) : ℤ) = 3 - 1 := by simp
  have r3 : (((3 : Fin 7) : ℕ) : ℤ) = 6 - 3 := by simp
  have r4 : (((4 : Fin 7) : ℕ) : ℤ) = 6 - 2 := by simp
  have r5 : (((5 : Fin 7) : ℕ) : ℤ) = 6 - 1 := by simp
  have r6 : (((6 : Fin 7) : ℕ) : ℤ) = 6 := by simp
  rw [classA hs0 1 _ r0, classA hs0 2 _ r1, classA hs0 3 _ r2, classB hs0 3 _ r3,
    classB hs0 2 _ r4, classB hs0 1 _ r5, classC hs0 _ r6, ← heul] at hsplit
  have p1 := pair_eq hs0 hs 1 5 le_rfl (by norm_num)
  have p2 := pair_eq hs0 hs 2 3 (by norm_num) (by norm_num)
  have p3 := pair_eq hs0 hs 3 1 (by norm_num) (by norm_num)
  have hA : A ((s ^ 2) ^ 7) = ramanujanThetaRaw (-(s ^ (14 * 2)) ^ 2) (-(s ^ (14 * 3))) := by
    simp only [A]
    rw [ramanujanThetaRaw_symm]
    congr 1 <;> ring
  have hA' : A ((s ^ 2) ^ 7) =
      ramanujanThetaRaw (-(s ^ (14 * 3))) (-(s ^ (14 * 3) * s ^ (14 * 1))) := by
    simp only [A]
    congr 1 <;> ring
  have hB : B ((s ^ 2) ^ 7) = ramanujanThetaRaw (-(s ^ (14 * 1)) ^ 2) (-(s ^ (14 * 5))) := by
    simp only [B]
    congr 1 <;> ring
  have hB' : B ((s ^ 2) ^ 7) =
      ramanujanThetaRaw (-(s ^ (14 * 2))) (-(s ^ (14 * 2) * s ^ (14 * 3))) := by
    simp only [B]
    congr 1 <;> ring
  have hC : C ((s ^ 2) ^ 7) = ramanujanThetaRaw (-(s ^ (14 * 3)) ^ 2) (-(s ^ (14 * 1))) := by
    simp only [C]
    rw [ramanujanThetaRaw_symm]
    congr 1 <;> ring
  have hC' : C ((s ^ 2) ^ 7) =
      ramanujanThetaRaw (-(s ^ (14 * 1))) (-(s ^ (14 * 1) * s ^ (14 * 5))) := by
    simp only [C]
    congr 1 <;> ring
  rw [← hB, ← hC'] at p1
  rw [← hA, ← hB'] at p2
  rw [← hC, ← hA'] at p3
  rw [show (s ^ 2) ^ 49 = s ^ 98 by ring, hpent, hsplit]
  norm_num [mono] at p1 p2 p3 ⊢
  linear_combination p1 - s ^ 2 * p2 + s ^ 10 * p3

end MetaMathlibExt
