/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.ExpansionsApprox
public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.Phi
public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.DivDiscSq
import MathlibExt.NumberTheory.ModularForms.Discriminant.QExpansionCoeffTwo
import MathlibExt.NumberTheory.ModularForms.Quasimodular.Eisenstein

/-!
# `q`-expansions with remainder of the Eisenstein series and of the numerators of `φ`

On the region `Im z > 1/2`, with the nome `q = e^{2πiz}` (so `‖q‖ < e^{-π}`), we compute

* `E₂ = 1 - 24 q - 72 q² - 96 q³ + O(q⁴)`,
* `E₄ = 1 + 240 q + 2160 q² + 6720 q³ + O(q⁴)`,
* `E₆ = 1 - 504 q - 16632 q² - 122976 q³ + O(q⁴)`,
* `Δ = q - 24 q² + 252 q³ + O(q⁴)` (from `1728 Δ = E₄³ - E₆²`),

uniformly, and deduce the expansions of the numerators of `φ`, `φ₁` and `φ₂` of
[CKMRV, (2.1), (2.2)] needed for the asymptotics (2.3), (2.4) and (2.9):

* `F₂₄ = O(q³)`;
* `49 E₄³ - 25 E₆² = (Δ/q)² (24 + 61632 q + 6198336 q²) + O(q³)`;
* `-288 E₆ E₄² + 12 E₂ (49 E₄³ - 25 E₆²) = (Δ/q)² (725760 q + 113218560 q²) + O(q³)`.

The coefficients come from `σ₁`, `σ₃`, `σ₅` at `n ≤ 3`; the remainders from the polynomial
growth of the coefficients.

## Main definitions

* `cuspRegion`: the region `Im z > 1/2`.
* `nomeQ`: the nome `q = e^{2πiz}`.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 2.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24
open ModularForm (E₄ E₆)
open EisensteinSeries

open MathlibExt.Discriminant MathlibExt.Quasimodular
open MathlibExt.QSeries
open UpperHalfPlane hiding I
open Complex Polynomial

open scoped Real ArithmeticFunction.sigma MatrixGroups

noncomputable section

/-- The region $\{z \in \mathbb{H} : \operatorname{Im} z > 1/2\}$ of the upper half-plane. -/
@[expose] public def cuspRegion : Set ℍ := {z | 1 / 2 < z.im}

/-- The nome $q = e^{2\pi i z}$, as a function of $z \in \mathbb{H}$. -/
@[expose] public def nomeQ (z : ℍ) : ℂ := cexp (2 * π * I * z)

/-- For $z \in \mathbb{H}$, the nome $q = e^{2\pi i z}$ has norm
$\lvert q\rvert = e^{-2\pi \operatorname{Im} z}$. -/
public lemma norm_nomeQ (z : ℍ) : ‖nomeQ z‖ = Real.exp (-2 * π * z.im) :=
  norm_cexp_two_pi_I_mul z

/-- For $z \in \mathbb{H}$, the nome $q = e^{2\pi i z}$ is nonzero. -/
public lemma nomeQ_ne_zero (z : ℍ) : nomeQ z ≠ 0 := Complex.exp_ne_zero _

/-- `‖q‖ ≤ e^{-π}` on `Im z > 1/2`. -/
private lemma norm_nomeQ_le (z : ℍ) (hz : z ∈ cuspRegion) : ‖nomeQ z‖ ≤ Real.exp (-π) := by
  rw [norm_nomeQ, Real.exp_le_exp]
  have : (1 : ℝ) / 2 < z.im := hz
  nlinarith [Real.pi_pos]

/-- For $z \in \mathbb{H}$ with $\operatorname{Im} z > 1/2$, the nome $q = e^{2\pi i z}$ satisfies
$\lvert q\rvert \le 1$. -/
public lemma norm_nomeQ_le_one (z : ℍ) (hz : z ∈ cuspRegion) : ‖nomeQ z‖ ≤ 1 :=
  (norm_nomeQ_le z hz).trans (Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos]))

private lemma hw : ∀ z ∈ cuspRegion, ‖nomeQ z‖ ≤ 1 := norm_nomeQ_le_one

private lemma exp_neg_pi_pos : 0 < Real.exp (-π) := Real.exp_pos _

private lemma exp_neg_pi_lt_one : Real.exp (-π) < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])

private lemma sigma_le_succ_pow (k n : ℕ) : (σ k n : ℝ) ≤ ((n : ℝ) + 1) ^ (k + 1) := by
  have h : σ k n ≤ n ^ (k + 1) := ArithmeticFunction.sigma_le_pow_succ k n
  calc (σ k n : ℝ) ≤ (n : ℝ) ^ (k + 1) := by exact_mod_cast h
    _ ≤ ((n : ℝ) + 1) ^ (k + 1) := by gcongr; linarith

/-- A coefficient bound `‖if n = 0 then 1 else c σₖ(n)‖ ≤ max 1 ‖c‖ (n + 1) ^ (k + 1)`. -/
private lemma norm_coeff_le (c : ℂ) (k n : ℕ) :
    ‖(if n = 0 then 1 else c * (σ k n : ℂ))‖ ≤ (1 + ‖c‖) * ((n : ℝ) + 1) ^ (k + 1) := by
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (k + 1) := one_le_pow₀ (by linarith [n.cast_nonneg (α := ℝ)])
  split_ifs
  · simp only [norm_one]; nlinarith [norm_nonneg c]
  · rw [norm_mul, Complex.norm_natCast]
    nlinarith [sigma_le_succ_pow k n, norm_nonneg c, (σ k n).cast_nonneg (α := ℝ)]

private lemma σ_1_2 : σ 1 2 = 3 := by decide
private lemma σ_1_3 : σ 1 3 = 4 := by decide
private lemma σ_3_2 : σ 3 2 = 9 := by decide
private lemma σ_3_3 : σ 3 3 = 28 := by decide
private lemma σ_5_2 : σ 5 2 = 33 := by decide
private lemma σ_5_3 : σ 5 3 = 244 := by decide

private lemma qParam_one_eq (z : ℍ) : Function.Periodic.qParam 1 z = nomeQ z := by
  simp [Function.Periodic.qParam, nomeQ]

private lemma one_mem_strictPeriods_Γ1 :
    (1 : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp

private lemma hasSum_E₄ (z : ℍ) :
    HasSum (fun n : ℕ => (if n = 0 then 1 else (240 : ℂ) * (σ 3 n : ℂ)) * nomeQ z ^ n)
      (E₄ z) := by
  have hper : Function.Periodic ((E₄ : ℍ → ℂ) ∘ ofComplex) (1 : ℝ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex (f := E₄) one_mem_strictPeriods_Γ1
  have hsum := UpperHalfPlane.hasSum_qExpansion (f := (E₄ : ℍ → ℂ)) (h := (1 : ℝ)) one_pos hper
    (ModularFormClass.holo E₄) (ModularFormClass.bdd_at_infty (f := E₄)) z
  refine hsum.congr_fun fun n => ?_
  rw [show (qExpansion (1 : ℝ) E₄).coeff n = _ from congr_fun E4_q_exp n, qParam_one_eq,
    smul_eq_mul]

private lemma hasSum_E₆ (z : ℍ) :
    HasSum (fun n : ℕ => (if n = 0 then 1 else -(504 : ℂ) * (σ 5 n : ℂ)) * nomeQ z ^ n)
      (E₆ z) := by
  have hper : Function.Periodic ((E₆ : ℍ → ℂ) ∘ ofComplex) (1 : ℝ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex (f := E₆) one_mem_strictPeriods_Γ1
  have hsum := UpperHalfPlane.hasSum_qExpansion (f := (E₆ : ℍ → ℂ)) (h := (1 : ℝ)) one_pos hper
    (ModularFormClass.holo E₆) (ModularFormClass.bdd_at_infty (f := E₆)) z
  refine hsum.congr_fun fun n => ?_
  rw [show (qExpansion (1 : ℝ) E₆).coeff n = _ from congr_fun E6_q_exp n, qParam_one_eq,
    smul_eq_mul]

private lemma hasSum_E₂ (z : ℍ) :
    HasSum (fun n : ℕ => (if n = 0 then 1 else -(24 : ℂ) * (σ 1 n : ℂ)) * nomeQ z ^ n)
      (E2 z) := by
  have h := EisensteinSeries.hasSum_qExpansion_E2 z
  refine h.congr_fun fun n => ?_
  simp [smul_eq_mul, nomeQ]

/-- `E₂ = 1 - 24 q - 72 q² - 96 q³ + O(q⁴)` uniformly on `Im z > 1/2`. -/
private theorem approxOn_E₂ :
    ApproxOn cuspRegion nomeQ E2 (1 - 24 * X - 72 * X ^ 2 - 96 * X ^ 3) 4 := by
  refine (ApproxOn.of_hasSum exp_neg_pi_pos exp_neg_pi_lt_one norm_nomeQ_le
    (fun n => norm_coeff_le _ 1 n) (fun z _ => hasSum_E₂ z) 4).congr_poly fun x => ?_
  simp [Finset.sum_range_succ, σ_1_2, σ_1_3]
  ring

/-- `E₄ = 1 + 240 q + 2160 q² + 6720 q³ + O(q⁴)` uniformly on `Im z > 1/2`. -/
private theorem approxOn_E₄ :
    ApproxOn cuspRegion nomeQ (fun z => E₄ z) (1 + 240 * X + 2160 * X ^ 2 + 6720 * X ^ 3) 4 := by
  refine (ApproxOn.of_hasSum exp_neg_pi_pos exp_neg_pi_lt_one norm_nomeQ_le
    (fun n => norm_coeff_le _ 3 n) (fun z _ => hasSum_E₄ z) 4).congr_poly fun x => ?_
  simp [Finset.sum_range_succ, σ_3_2, σ_3_3]
  ring

/-- `E₆ = 1 - 504 q - 16632 q² - 122976 q³ + O(q⁴)` uniformly on `Im z > 1/2`. -/
private theorem approxOn_E₆ :
    ApproxOn cuspRegion nomeQ (fun z => E₆ z) (1 - 504 * X - 16632 * X ^ 2 - 122976 * X ^ 3)
      4 := by
  refine (ApproxOn.of_hasSum exp_neg_pi_pos exp_neg_pi_lt_one norm_nomeQ_le
    (fun n => norm_coeff_le _ 5 n) (fun z _ => hasSum_E₆ z) 4).congr_poly fun x => ?_
  simp [Finset.sum_range_succ, σ_5_2, σ_5_3]
  ring

/-- `Δ = q - 24 q² + 252 q³ + O(q⁴)` uniformly on `Im z > 1/2`. -/
private theorem approxOn_Δ :
    ApproxOn cuspRegion nomeQ (fun z => Δ z) (X - 24 * X ^ 2 + 252 * X ^ 3) 4 := by
  have h := (((approxOn_E₄.pow hw 3).sub (approxOn_E₆.pow hw 2)).const_mul (1 / 1728 : ℂ))
  refine (h.congr fun z _ => ?_).trunc hw
    (-2119 + 299112 * X + 9254608 * X ^ 2 + 73248000 * X ^ 3 + 169344000 * X ^ 4 +
      175616000 * X ^ 5) fun x => ?_
  · rw [show Δ z = _ from ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z]
    ring
  · simp
    ring

/-- With $q = e^{2\pi i z}$ and $\Delta$ the modular discriminant,
$\Delta / q = 1 - 24 q + 252 q^2 + O(\lvert q\rvert^3)$ uniformly on
$\operatorname{Im} z > 1/2$: there is a real $C$ with
$\lvert \Delta(z)/q - (1 - 24 q + 252 q^2)\rvert \le C \lvert q\rvert^3$ for every
$z \in \mathbb{H}$ with $\operatorname{Im} z > 1/2$. -/
public theorem approxOn_Δ_div_nomeQ :
    ApproxOn cuspRegion nomeQ (fun z => Δ z / nomeQ z) (1 - 24 * X + 252 * X ^ 2) 3 := by
  refine ApproxOn.div_self ?_ fun z _ => nomeQ_ne_zero z
  exact approxOn_Δ.congr_poly fun x => by simp; ring

private lemma approxOn_E₂' : ApproxOn cuspRegion nomeQ E2 (1 - 24 * X - 72 * X ^ 2) 3 :=
  (approxOn_E₂.mono hw (by norm_num)).trunc hw (-96) fun x => by simp; ring

private lemma approxOn_E₄' :
    ApproxOn cuspRegion nomeQ (fun z => E₄ z) (1 + 240 * X + 2160 * X ^ 2) 3 :=
  (approxOn_E₄.mono hw (by norm_num)).trunc hw 6720 fun x => by simp; ring

private lemma approxOn_E₆' :
    ApproxOn cuspRegion nomeQ (fun z => E₆ z) (1 - 504 * X - 16632 * X ^ 2) 3 :=
  (approxOn_E₆.mono hw (by norm_num)).trunc hw (-122976) fun x => by simp; ring

/-- The $q$-expansion of $F_{24} = -\Delta^2 \varphi$ starts at $q^3$ [CKMRV, (2.1)]: with
$q = e^{2\pi i z}$ and
$F_{24} = 49 E_2^2 E_4^3 - 25 E_2^2 E_6^2 - 48 E_2 E_4^2 E_6 - 25 E_4^4 + 49 E_4 E_6^2$ (`F₂₄`),
there is a real $C$ with $\lvert F_{24}(z)\rvert \le C \lvert q\rvert^3$ for every
$z \in \mathbb{H}$ with $\operatorname{Im} z > 1/2$. -/
public theorem approxOn_F₂₄ : ApproxOn cuspRegion nomeQ F₂₄ 0 3 := by
  have h2 := approxOn_E₂'
  have h4 := approxOn_E₄'
  have h6 := approxOn_E₆'
  have h := (((((((h2.pow hw 2).mul (h4.pow hw 3) hw).const_mul 49).sub
    (((h2.pow hw 2).mul (h6.pow hw 2) hw).const_mul 25)).sub
    ((((h2.mul (h4.pow hw 2) hw).mul h6 hw)).const_mul 48)).sub
    ((h4.pow hw 4).const_mul 25)).add ((h4.mul (h6.pow hw 2) hw).const_mul 49))
  refine (h.congr fun z _ => ?_).trunc hw
    (3657830400 + 136733184000 * X + 506086963200 * X ^ 2 - 37000298188800 * X ^ 3 -
      307768356864000 * X ^ 4 + 32331264307200 * X ^ 5 + 2559896027136000 * X ^ 6 +
      2559896027136000 * X ^ 7) fun x => ?_
  · simp only [F₂₄]
    ring
  · simp
    ring

/-- The numerator of $\varphi_2$ [CKMRV, (2.2)]: with $q = e^{2\pi i z}$ and
$\Delta_1 = \Delta / q$, there is a real $C$ with
$\big\lvert 49 E_4(z)^3 - 25 E_6(z)^2 - \Delta_1(z)^2 (24 + 61632 q + 6198336 q^2)\big\rvert
\le C \lvert q\rvert^3$ for every $z \in \mathbb{H}$ with $\operatorname{Im} z > 1/2$. -/
public theorem approxOn_num_φ₂₄₂ :
    ApproxOn cuspRegion nomeQ
      (fun z => (49 * E₄ z ^ 3 - 25 * E₆ z ^ 2) -
        (Δ z / nomeQ z) ^ 2 * (24 + 61632 * nomeQ z + 6198336 * nomeQ z ^ 2)) 0 3 := by
  have hM : ApproxOn cuspRegion nomeQ (fun z => 24 + 61632 * nomeQ z + 6198336 * nomeQ z ^ 2)
      (24 + 61632 * X + 6198336 * X ^ 2) 3 :=
    ApproxOn.of_eq fun z _ => by simp
  have h := (((approxOn_E₄'.pow hw 3).const_mul 49).sub
    ((approxOn_E₆'.pow hw 2).const_mul 25)).sub ((approxOn_Δ_div_nomeQ.pow hw 2).mul hM hw)
  refine (h.congr fun z _ => ?_).trunc hw
    (641907072 + 6109183296 * X + 235663561728 * X ^ 2 + 100187974656 * X ^ 3) fun x => ?_
  · ring
  · simp
    ring

/-- The numerator of $\varphi_1$ [CKMRV, (2.2)]: with $q = e^{2\pi i z}$ and
$\Delta_1 = \Delta / q$, there is a real $C$ with
$\big\lvert -288 E_6 E_4^2 + 12 E_2 (49 E_4^3 - 25 E_6^2) - \Delta_1^2 (725760 q + 113218560 q^2)
\big\rvert \le C \lvert q\rvert^3$, all functions evaluated at $z$, for every $z \in \mathbb{H}$
with $\operatorname{Im} z > 1/2$. -/
public theorem approxOn_num_φ₂₄₁ :
    ApproxOn cuspRegion nomeQ
      (fun z => (-288 * E₆ z * E₄ z ^ 2 + 12 * E2 z * (49 * E₄ z ^ 3 - 25 * E₆ z ^ 2)) -
        (Δ z / nomeQ z) ^ 2 * (725760 * nomeQ z + 113218560 * nomeQ z ^ 2)) 0 3 := by
  have hM : ApproxOn cuspRegion nomeQ (fun z => 725760 * nomeQ z + 113218560 * nomeQ z ^ 2)
      (725760 * X + 113218560 * X ^ 2) 3 :=
    ApproxOn.of_eq fun z _ => by simp
  have hN2 := ((approxOn_E₄'.pow hw 3).const_mul 49).sub ((approxOn_E₆'.pow hw 2).const_mul 25)
  have h := (((approxOn_E₆'.mul (approxOn_E₄'.pow hw 2) hw).const_mul (-288)).add
    ((approxOn_E₂'.mul hN2 hw).const_mul 12)).sub ((approxOn_Δ_div_nomeQ.pow hw 2).mul hM hw)
  refine (h.congr fun z _ => ?_).trunc hw
    (19574161920 + 355871750400 * X + 5114221701120 * X ^ 2 - 36740659415040 * X ^ 3 -
      284432891904000 * X ^ 4 - 426649337856000 * X ^ 5) fun x => ?_
  · ring
  · simp
    ring

end

end MathlibExt.Geometry.SpherePacking.Dim24
