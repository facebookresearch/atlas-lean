/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.ExpansionsEisenstein
public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.Psi

/-!
# `q^{1/2}`-expansions with remainder of the theta constants and of the numerators of `ψ`

On the region `Im z > 1/2`, with `r = q^{1/2} = e^{πiz}` (so `‖r‖ < e^{-π/2}`), we compute

* `Θ₀₀ = 1 + 2 r + 2 r⁴ + O(r⁵)`, `Θ₀₁ = 1 - 2 r + 2 r⁴ + O(r⁵)`,
* `H₄ = Θ₀₁⁴ = 1 - 8 r + 24 r² - 32 r³ + 24 r⁴ + O(r⁵)`,
* `H₂ = H₃ - H₄ = 16 r + 64 r³ + O(r⁵)`,

uniformly, and deduce the expansions of the numerators of `ψ_I` and `ψ_S` of [CKMRV, (3.1),
(3.2)] needed for (3.3), (3.4) and the main terms of `ψ_I(it)`:

* `7 H₄⁵ H₂² + 7 H₄⁶ H₂ + 2 H₄⁷ = (Δ/q)² (2 - 464 q + 172128 q²) + O(r⁵)`;
* `7 H₂⁵ H₄² + 7 H₂⁶ H₄ + 2 H₂⁷ = O(r⁵)`.

## Main definitions

* `nomeR`: the nome `r = q^{1/2} = e^{πiz}`.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 3.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24

open MathlibExt.Discriminant MathlibExt.ThetaConstants
open MathlibExt.QSeries
open UpperHalfPlane hiding I
open Complex Polynomial

open scoped Real

noncomputable section

/-- The nome $r = q^{1/2} = e^{\pi i z}$, as a function of $z \in \mathbb{H}$. -/
@[expose] public def nomeR (z : ℍ) : ℂ := cexp (π * I * z)

/-- For $z \in \mathbb{H}$, the nomes $q = e^{2\pi i z}$ and $r = e^{\pi i z}$ satisfy $q = r^2$. -/
public lemma nomeQ_eq_nomeR_sq (z : ℍ) : nomeQ z = nomeR z ^ 2 := by
  rw [nomeQ, nomeR, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- For $z \in \mathbb{H}$, the nome $r = e^{\pi i z}$ has norm
$\lvert r\rvert = e^{-\pi \operatorname{Im} z}$. -/
public lemma norm_nomeR (z : ℍ) : ‖nomeR z‖ = Real.exp (-π * z.im) := by
  rw [nomeR, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- For $z \in \mathbb{H}$, the nome $r = e^{\pi i z}$ is nonzero. -/
public lemma nomeR_ne_zero (z : ℍ) : nomeR z ≠ 0 := Complex.exp_ne_zero _

/-- `‖r‖ ≤ e^{-π/2}` on `Im z > 1/2`. -/
private lemma norm_nomeR_le (z : ℍ) (hz : z ∈ cuspRegion) : ‖nomeR z‖ ≤ Real.exp (-π / 2) := by
  rw [norm_nomeR, Real.exp_le_exp]
  have : (1 : ℝ) / 2 < z.im := hz
  nlinarith [Real.pi_pos]

/-- `‖r‖ ≤ 1` on `Im z > 1/2`. -/
private lemma norm_nomeR_le_one (z : ℍ) (hz : z ∈ cuspRegion) : ‖nomeR z‖ ≤ 1 :=
  (norm_nomeR_le z hz).trans (Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos]))

private lemma hw : ∀ z ∈ cuspRegion, ‖nomeR z‖ ≤ 1 := norm_nomeR_le_one

private lemma cexp_pi_I_sq_mul (n : ℕ) (z : ℍ) :
    cexp (π * I * (n : ℂ) ^ 2 * z) = nomeR z ^ (n ^ 2) := by
  rw [nomeR, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma neg_one_zpow_neg_natCast (n : ℕ) : (-1 : ℂ) ^ (-(n : ℤ)) = (-1) ^ n := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]

private lemma hasSum_Θ₃ (z : ℍ) :
    HasSum (fun n : ℕ => 2 * ((1 : ℂ) ^ n * nomeR z ^ (n ^ 2))) (Θ₃ z + 1) := by
  have h : HasSum (fun n : ℤ => Θ₃_term n z) (Θ₃ z) := by
    rw [Θ₃_as_jacobiTheta₂]
    exact (hasSum_jacobiTheta₂_term 0 z.im_pos).congr_fun fun n =>
      Θ₃_term_as_jacobiTheta₂_term z n
  convert h.nat_add_neg using 1
  · funext n
    simp only [Θ₃_term]
    push_cast
    rw [neg_sq, cexp_pi_I_sq_mul]
    ring
  · simp [Θ₃_term]

private lemma hasSum_Θ₄ (z : ℍ) :
    HasSum (fun n : ℕ => 2 * ((-1 : ℂ) ^ n * nomeR z ^ (n ^ 2))) (Θ₄ z + 1) := by
  have h : HasSum (fun n : ℤ => Θ₄_term n z) (Θ₄ z) := by
    rw [Θ₄_as_jacobiTheta₂]
    exact (hasSum_jacobiTheta₂_term _ z.im_pos).congr_fun fun n =>
      Θ₄_term_as_jacobiTheta₂_term z n
  convert h.nat_add_neg using 1
  · funext n
    simp only [Θ₄_term]
    push_cast
    rw [neg_sq, cexp_pi_I_sq_mul, neg_one_zpow_neg_natCast, zpow_natCast]
    ring
  · simp [Θ₄_term]

/-- A theta series `Θ = 1 + 2 ∑_{n ≥ 1} εⁿ r^{n²}` with `‖ε‖ = 1` is
`1 + 2 ε r + 2 ε² r⁴ + O(r⁵)` uniformly on `Im z > 1/2`. -/
private lemma approxOn_theta {Θ : ℍ → ℂ} (ε : ℂ) (hε : ‖ε‖ = 1)
    (h : ∀ z : ℍ, HasSum (fun n : ℕ => 2 * (ε ^ n * nomeR z ^ (n ^ 2))) (Θ z + 1)) :
    ApproxOn cuspRegion nomeR Θ (1 + C (2 * ε) * X + C (2 * ε ^ 2) * X ^ 4) 5 := by
  set ρ := Real.exp (-π / 2) with hρ
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  refine ⟨2 / (1 - ρ), fun z hz => ?_⟩
  have hr : ‖nomeR z‖ ≤ ρ := norm_nomeR_le z hz
  have htail := (hasSum_nat_add_iff' 3).mpr (h z)
  have heq : Θ z - (1 + C (2 * ε) * X + C (2 * ε ^ 2) * X ^ 4).eval (nomeR z) =
      Θ z + 1 - ∑ i ∈ Finset.range 3, 2 * (ε ^ i * nomeR z ^ (i ^ 2)) := by
    simp [Finset.sum_range_succ]
    ring
  rw [heq]
  have hg : HasSum (fun n : ℕ => ‖nomeR z‖ ^ 5 * (2 * ρ ^ n))
      (‖nomeR z‖ ^ 5 * (2 * (1 - ρ)⁻¹)) :=
    ((hasSum_geometric_of_lt_one hρ0 hρ1).mul_left 2).mul_left _
  refine (htail.norm_le_of_bounded hg fun n => ?_).trans_eq (by ring)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, hε, one_pow, one_mul, Complex.norm_two]
  have hk : n + 5 ≤ (n + 3) ^ 2 := by nlinarith
  have hr1 : ‖nomeR z‖ ≤ 1 := hr.trans hρ1.le
  calc 2 * ‖nomeR z‖ ^ ((n + 3) ^ 2) ≤ 2 * ‖nomeR z‖ ^ (n + 5) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hr1 hk) (by norm_num)
    _ = ‖nomeR z‖ ^ 5 * (2 * ‖nomeR z‖ ^ n) := by ring
    _ ≤ ‖nomeR z‖ ^ 5 * (2 * ρ ^ n) := by
        gcongr

/-- `Θ₀₀ = 1 + 2 r + 2 r⁴ + O(r⁵)` uniformly on `Im z > 1/2`. -/
private theorem approxOn_Θ₃ : ApproxOn cuspRegion nomeR Θ₃ (1 + 2 * X + 2 * X ^ 4) 5 :=
  (approxOn_theta 1 (by simp) hasSum_Θ₃).congr_poly fun x => by simp

/-- `Θ₀₁ = 1 - 2 r + 2 r⁴ + O(r⁵)` uniformly on `Im z > 1/2`. -/
private theorem approxOn_Θ₄ : ApproxOn cuspRegion nomeR Θ₄ (1 - 2 * X + 2 * X ^ 4) 5 :=
  (approxOn_theta (-1) (by simp) hasSum_Θ₄).congr_poly fun x => by simp; ring

/-- `H₃ = 1 + 8 r + 24 r² + 32 r³ + 24 r⁴ + O(r⁵)` uniformly on `Im z > 1/2`. -/
private theorem approxOn_H₃ :
    ApproxOn cuspRegion nomeR H₃ (1 + 8 * X + 24 * X ^ 2 + 32 * X ^ 3 + 24 * X ^ 4) 5 :=
  ((approxOn_Θ₃.pow hw 4).congr fun z _ => rfl).trunc hw
    (48 + 96 * X + 64 * X ^ 2 + 24 * X ^ 3 + 96 * X ^ 4 + 96 * X ^ 5 + 32 * X ^ 7 +
      64 * X ^ 8 + 16 * X ^ 11) fun x => by simp; ring

/-- `H₄ = 1 - 8 r + 24 r² - 32 r³ + 24 r⁴ + O(r⁵)` uniformly on `Im z > 1/2`. -/
private theorem approxOn_H₄ :
    ApproxOn cuspRegion nomeR H₄ (1 - 8 * X + 24 * X ^ 2 - 32 * X ^ 3 + 24 * X ^ 4) 5 :=
  ((approxOn_Θ₄.pow hw 4).congr fun z _ => rfl).trunc hw
    (-48 + 96 * X - 64 * X ^ 2 + 24 * X ^ 3 - 96 * X ^ 4 + 96 * X ^ 5 + 32 * X ^ 7 -
      64 * X ^ 8 + 16 * X ^ 11) fun x => by simp; ring

/-- `H₂ = 16 r + 64 r³ + O(r⁵)` uniformly on `Im z > 1/2`. -/
private theorem approxOn_H₂ : ApproxOn cuspRegion nomeR H₂ (16 * X + 64 * X ^ 3) 5 := by
  refine ((approxOn_H₃.sub approxOn_H₄).congr fun z _ => ?_).congr_poly fun x => by simp; ring
  have h := congrFun jacobi_identity z
  simp only [Pi.add_apply] at h
  rw [← h]
  ring

/-- `Δ/q = 1 - 24 r² + 252 r⁴ + O(r⁵)` uniformly on `Im z > 1/2`. -/
private theorem approxOn_Δ_div_nomeQ_r :
    ApproxOn cuspRegion nomeR (fun z => Δ z / nomeQ z) (1 - 24 * X ^ 2 + 252 * X ^ 4) 5 :=
  ((approxOn_Δ_div_nomeQ.comp_sq fun z _ => nomeQ_eq_nomeR_sq z).mono hw
    (by norm_num)).congr_poly fun x => by simp; ring

/-- The numerator of $\psi_I$ [CKMRV, (3.1)]: with $q = e^{2\pi i z}$, $r = e^{\pi i z}$ and
$\Delta_1 = \Delta / q$, there is a real $C$ with
$\big\lvert 7 H_4^5 H_2^2 + 7 H_4^6 H_2 + 2 H_4^7 - \Delta_1^2 (2 - 464 q + 172128 q^2)\big\rvert
\le C \lvert r\rvert^5$, all functions evaluated at $z$, for every $z \in \mathbb{H}$ with
$\operatorname{Im} z > 1/2$. -/
public theorem approxOn_num_ψI₂₄ :
    ApproxOn cuspRegion nomeR
      (fun z => (7 * H₄ z ^ 5 * H₂ z ^ 2 + 7 * H₄ z ^ 6 * H₂ z + 2 * H₄ z ^ 7) -
        (Δ z / nomeQ z) ^ 2 * (2 - 464 * nomeQ z + 172128 * nomeQ z ^ 2)) 0 5 := by
  have h2 := approxOn_H₂
  have h4 := approxOn_H₄
  have ha : ApproxOn cuspRegion nomeR (fun z => H₄ z ^ 2)
      (1 - 16 * X + 112 * X ^ 2 - 448 * X ^ 3 + 1136 * X ^ 4) 5 :=
    (h4.pow hw 2).trunc hw (-1920 + 2176 * X - 1536 * X ^ 2 + 576 * X ^ 3) fun x => by
      simp; ring
  have hb : ApproxOn cuspRegion nomeR (fun z => (H₄ z ^ 2) ^ 2)
      (1 - 32 * X + 480 * X ^ 2 - 4480 * X ^ 3 + 29152 * X ^ 4) 5 :=
    (ha.pow hw 2).trunc hw (-136704 + 455168 * X - 1017856 * X ^ 2 + 1290496 * X ^ 3)
      fun x => by simp; ring
  have hc : ApproxOn cuspRegion nomeR (fun z => (H₄ z ^ 2) ^ 2 * H₄ z)
      (1 - 40 * X + 760 * X ^ 2 - 9120 * X ^ 3 + 77560 * X ^ 4) 5 :=
    (hb.mul h4 hw).trunc hw (-356864 + 854528 * X - 1040384 * X ^ 2 + 699648 * X ^ 3)
      fun x => by simp; ring
  have hi : ApproxOn cuspRegion nomeR
      (fun z => 7 * H₂ z ^ 2 + 7 * (H₄ z * H₂ z) + 2 * H₄ z ^ 2)
      (2 + 80 * X + 1120 * X ^ 2 + 2240 * X ^ 3 + 9440 * X ^ 4) 5 :=
    ((((h2.pow hw 2).const_mul 7).add ((h4.mul h2 hw).const_mul 7)).add
      ((h4.pow hw 2).const_mul 2)).trunc hw
      (9600 + 18688 * X + 7680 * X ^ 2 + 1152 * X ^ 3) fun x => by simp; ring
  have hd := (hc.mul hi hw).trunc hw
    (-2684800 + 73612800 * X + 87641600 * X ^ 2 + 732166400 * X ^ 3)
    (Q := 2 - 560 * X ^ 2 + 196560 * X ^ 4) fun x => by simp; ring
  have hdd := ((approxOn_Δ_div_nomeQ_r.pow hw 2).trunc hw (-12096 * X + 63504 * X ^ 3)
    (Q := 1 - 48 * X ^ 2 + 1080 * X ^ 4) fun x => by simp; ring)
  have hM : ApproxOn cuspRegion nomeR (fun z => 2 - 464 * nomeQ z + 172128 * nomeQ z ^ 2)
      (2 - 464 * X ^ 2 + 172128 * X ^ 4) 5 :=
    ApproxOn.of_eq fun z _ => by simp [nomeQ_eq_nomeR_sq]; ring
  refine ((hd.sub (hdd.mul hM hw)).congr fun z _ => ?_).trunc hw
    (8763264 * X - 185898240 * X ^ 3) fun x => ?_
  · ring
  · simp
    ring

/-- `H₂ = O(r)` uniformly on `Im z > 1/2`. -/
private lemma approxOn_H₂_zero : ApproxOn cuspRegion nomeR H₂ 0 1 :=
  (approxOn_H₂.mono hw (by norm_num)).trunc hw (16 + 64 * X ^ 2) fun x => by simp; ring

/-- The numerator of $\psi_S$ [CKMRV, (3.2)]: with $r = e^{\pi i z}$, there is a real $C$ with
$\lvert 7 H_2(z)^5 H_4(z)^2 + 7 H_2(z)^6 H_4(z) + 2 H_2(z)^7\rvert \le C \lvert r\rvert^5$ for every
$z \in \mathbb{H}$ with $\operatorname{Im} z > 1/2$. -/
public theorem approxOn_num_ψS₂₄ :
    ApproxOn cuspRegion nomeR
      (fun z => 7 * H₂ z ^ 5 * H₄ z ^ 2 + 7 * H₂ z ^ 6 * H₄ z + 2 * H₂ z ^ 7) 0 5 := by
  obtain ⟨M, hM⟩ := (((approxOn_H₄.pow hw 2).const_mul 7).add
    ((approxOn_H₂.mul approxOn_H₄ hw).const_mul 7) |>.add
    ((approxOn_H₂.pow hw 2).const_mul 2)).bounded hw
  exact ((approxOn_H₂_zero.zero_pow 5).zero_mul_bounded hM).congr fun z _ => by ring

end

end MathlibExt.Geometry.SpherePacking.Dim24
