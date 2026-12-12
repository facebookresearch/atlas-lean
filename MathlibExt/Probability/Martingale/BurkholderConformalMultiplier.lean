/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.BurkholderConformalBeurling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

namespace MathlibExt.Probability.Martingale.BurkholderConformal

/-!
# The Fourier multiplier of the Beurling scheme

With the convention `φ ↦ e^{2πi⟨z, ξ⟩}`, `θ₁ = 2πhξ₁`, `θ₂ = 2πhξ₂`, `sₖ = sin θₖ`,
`cₖ = cos θₖ`, the four-point average and the modes of `BurkholderConformalBeurling` act on a
character by

* `latAvg` ↦ `symA h ξ = (c₁ + c₂)/2`;
* `modeA` ↦ `i (s₁ - i s₂)/(2h) = i symD/(2h)`;  `modeC` ↦ `i (s₁ + i s₂)/(2h)`.

So `modeA(Aʲ f) · conj modeC(Aʲ g)` has symbol `symD²/(4h²) · symA^{2j}`, and the `h²` of the
telescoped pairing `pathAvg_pair_beurScheme_final` cancels the `1/h²`: after integrating the
start over `ℂ`, the pairing is `Re ∫ κ · bjMult h N ξ · f̂ · conj ĝ` with

`bjMult h N ξ = Σ_{j<N} (symD²/4) · (symA²)ʲ`.

This module computes that multiplier.

* `norm_bjMult_le`: `‖bjMult h N ξ‖ ≤ 1/2` for all `h, N, ξ` (domination); the key inequality is
  `‖symD‖²/2 ≤ 1 - symA²` (`norm_symD_sq_div_two_le`), i.e. `(c₁ + c₂)² ≤ 2(c₁² + c₂²)`.
* `bjMult_eq`: `bjMult = bjRatio · (1 - (symA²)^N)` (geometric sum), `bjRatio = symD²/(4(1-symA²))`.
* `symA_sq_pow_le_exp`: `(symA²)^N ≤ exp(-8 N h² |ξ|²)` once `|hξₖ| ≤ 1/4` (Jordan's inequality).
* `tendsto_bjRatio`: `bjRatio h ξ → conj ξ / (2ξ)` as `h → 0`, `ξ ≠ 0` (half-angle form).
* `integral_pathAvg_walkPt`: integrating the start `z` over `ℂ`,
  `∫ E_z F(W_n) dz = ∫ F` (translation invariance; the walk average is a finite sum).
* **`bjMult_close`**: for `ξ ≠ 0` and `ε > 0` there is `δ > 0` with, for `0 < |h| ≤ δ` and
  every `N`, `‖bjMult h N ξ - conj ξ/(2ξ)‖ ≤ ε + exp(-8 N h² |ξ|²)/2`.

So at `N h² = T`, `h → 0` then `T → ∞`, the multiplier tends to `(1/2) · conj ξ/ξ`: **one half
of the Beurling multiplier** (`beurlingMult ξ = conj ξ / ξ` in
`MathlibExt.Analysis.BeurlingAhlforsMartingaleBound`). The limit pairing is therefore
`Re (κ/2) ⟨Bf, g⟩`, and the R5 bound `(p-1)‖f‖_p‖g‖_q` with `|κ|² = 2(p-1)/p` gives
`‖B‖_p ≤ 2(p-1)/|κ| = √(2p(p-1))` for `p ≥ 2`, the Bañuelos–Janakiraman constant.
-/

open Complex ComplexConjugate Filter Topology MeasureTheory

/-! ### Integrating the start over `ℂ` -/

/-- The real four-point average `(1/4) Σ_ε F(w + h ε)`. -/
noncomputable def rAvg (h : ℝ) (F : ℂ → ℝ) (w : ℂ) : ℝ :=
  (∑ j, F (w + h * stepDir j)) / 4

lemma integrable_rAvg (h : ℝ) {F : ℂ → ℝ} (hF : Integrable F) : Integrable (rAvg h F) :=
  (integrable_finsetSum _ fun _ _ => hF.comp_add_right _).div_const 4

/-- Path averages of an integrable function along the walk are integrable in the start. -/
lemma integrable_pathAvg_walkPt (h : ℝ) :
    ∀ (n : ℕ) {F : ℂ → ℝ}, Integrable F →
      Integrable (fun z => pathAvg n (fun σ => F (walkPt h z σ)))
  | 0, F, hF => by simpa [pathAvg, walkPt] using hF
  | n + 1, F, hF => by
    change Integrable (fun z => pathAvg n (fun σ => rAvg h F (walkPt h z σ)))
    exact integrable_pathAvg_walkPt h n (integrable_rAvg h hF)

lemma integral_rAvg (h : ℝ) {F : ℂ → ℝ} (hF : Integrable F) : ∫ w, rAvg h F w = ∫ w, F w := by
  simp only [rAvg]
  rw [integral_div, integral_finsetSum _ fun j _ => hF.comp_add_right _]
  simp only [integral_add_right_eq_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- **Integrating the start over `ℂ`**: `∫ E_z F(W_n) dz = ∫ F` for integrable `F`. -/
theorem integral_pathAvg_walkPt (h : ℝ) :
    ∀ (n : ℕ) {F : ℂ → ℝ}, Integrable F →
      ∫ z, pathAvg n (fun σ => F (walkPt h z σ)) = ∫ z, F z
  | 0, F, _ => by simp [pathAvg, walkPt]
  | n + 1, F, hF => by
    change ∫ z, pathAvg n (fun σ => rAvg h F (walkPt h z σ)) = _
    rw [integral_pathAvg_walkPt h n (integrable_rAvg h hF), integral_rAvg h hF]

/-- The symbol `(c₁ + c₂)/2` of the four-point average `latAvg`. -/
noncomputable def symA (h : ℝ) (ξ : ℂ) : ℝ :=
  (Real.cos (2 * Real.pi * h * ξ.re) + Real.cos (2 * Real.pi * h * ξ.im)) / 2

/-- `s₁ - i s₂`: the symbol of `modeA` is `i · symD / (2h)`. -/
noncomputable def symD (h : ℝ) (ξ : ℂ) : ℂ :=
  Real.sin (2 * Real.pi * h * ξ.re) - Real.sin (2 * Real.pi * h * ξ.im) * I

/-- The multiplier of the integrated Beurling-scheme pairing over `N` steps. -/
noncomputable def bjMult (h : ℝ) (N : ℕ) (ξ : ℂ) : ℂ :=
  ∑ j ∈ Finset.range N, symD h ξ ^ 2 / 4 * (((symA h ξ ^ 2) ^ j : ℝ) : ℂ)

/-- The geometric-sum ratio: `bjMult = bjRatio · (1 - (symA²)^N)`. -/
noncomputable def bjRatio (h : ℝ) (ξ : ℂ) : ℂ :=
  symD h ξ ^ 2 / (4 * ((1 - symA h ξ ^ 2 : ℝ) : ℂ))

lemma norm_ofReal_sub_mul_I_sq (s t : ℝ) : ‖(s : ℂ) - t * I‖ ^ 2 = s ^ 2 + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

lemma norm_symD_sq (h : ℝ) (ξ : ℂ) :
    ‖symD h ξ‖ ^ 2 =
      Real.sin (2 * Real.pi * h * ξ.re) ^ 2 + Real.sin (2 * Real.pi * h * ξ.im) ^ 2 :=
  norm_ofReal_sub_mul_I_sq _ _

/-- **Key inequality**: `‖symD‖²/2 ≤ 1 - symA²`, equivalently `(c₁ + c₂)² ≤ 2(c₁² + c₂²)`. -/
lemma norm_symD_sq_div_two_le (h : ℝ) (ξ : ℂ) : ‖symD h ξ‖ ^ 2 / 2 ≤ 1 - symA h ξ ^ 2 := by
  rw [norm_symD_sq]
  unfold symA
  set a := 2 * Real.pi * h * ξ.re
  set b := 2 * Real.pi * h * ξ.im
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b,
    sq_nonneg (Real.cos a - Real.cos b)]

lemma symA_sq_le_one (h : ℝ) (ξ : ℂ) : symA h ξ ^ 2 ≤ 1 := by
  have := norm_symD_sq_div_two_le h ξ
  nlinarith [sq_nonneg ‖symD h ξ‖]

/-- **Domination**: `‖bjMult h N ξ‖ ≤ 1/2`. -/
theorem norm_bjMult_le (h : ℝ) (N : ℕ) (ξ : ℂ) : ‖bjMult h N ξ‖ ≤ 1 / 2 := by
  set x := symA h ξ ^ 2
  have hx0 : 0 ≤ x := sq_nonneg _
  have hx1 : x ≤ 1 := symA_sq_le_one h ξ
  have hD := norm_symD_sq_div_two_le h ξ
  have hgeom : (∑ j ∈ Finset.range N, x ^ j) * (1 - x) = 1 - x ^ N := by
    have := geom_sum_mul x N
    linarith
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range N, x ^ j :=
    Finset.sum_nonneg fun j _ => pow_nonneg hx0 j
  unfold bjMult
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range N, ‖symD h ξ ^ 2 / 4 * ((x ^ j : ℝ) : ℂ)‖ ≤
      (1 - x) / 2 * x ^ j := fun j _ => by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hx0 j)]
    simp only [RCLike.norm_ofNat]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hx0 j)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  nlinarith [pow_nonneg hx0 N]

/-- `bjMult · (1 - symA²) = (symD²/4) · (1 - (symA²)^N)`. -/
lemma bjMult_mul (h : ℝ) (N : ℕ) (ξ : ℂ) :
    bjMult h N ξ * ((1 - symA h ξ ^ 2 : ℝ) : ℂ) =
      symD h ξ ^ 2 / 4 * ((1 - (symA h ξ ^ 2) ^ N : ℝ) : ℂ) := by
  unfold bjMult
  have hg := geom_sum_mul ((symA h ξ ^ 2 : ℝ) : ℂ) N
  simp only [Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one] at hg ⊢
  rw [← Finset.mul_sum, mul_assoc]
  congr 1
  linear_combination -hg

/-- `bjMult = bjRatio · (1 - (symA²)^N)` when `symA² ≠ 1`. -/
lemma bjMult_eq {h : ℝ} {ξ : ℂ} (hA : 1 - symA h ξ ^ 2 ≠ 0) (N : ℕ) :
    bjMult h N ξ = bjRatio h ξ * ((1 - (symA h ξ ^ 2) ^ N : ℝ) : ℂ) := by
  have hA' : ((1 - symA h ξ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hA
  have e := bjMult_mul h N ξ
  rw [bjRatio, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (by norm_num) hA')]
  linear_combination 4 * e

lemma norm_bjRatio_le {h : ℝ} {ξ : ℂ} (hA : 0 < 1 - symA h ξ ^ 2) : ‖bjRatio h ξ‖ ≤ 1 / 2 := by
  have hD := norm_symD_sq_div_two_le h ξ
  unfold bjRatio
  rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
  simp only [RCLike.norm_ofNat]
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Jordan's inequality, two-sided: `(2/π)|θ| ≤ |sin θ|` for `|θ| ≤ π/2`. -/
lemma mul_abs_le_abs_sin {θ : ℝ} (hθ : |θ| ≤ Real.pi / 2) : 2 / Real.pi * |θ| ≤ |Real.sin θ| := by
  rcases le_total 0 θ with h0 | h0
  · rw [abs_of_nonneg h0] at hθ ⊢
    exact (Real.mul_le_sin h0 hθ).trans (le_abs_self _)
  · rw [abs_of_nonpos h0] at hθ ⊢
    have := Real.mul_le_sin (by linarith : 0 ≤ -θ) hθ
    rw [Real.sin_neg] at this
    exact this.trans (neg_le_abs _)

/-- At small frequency the average is strictly contracting: `8 h² |ξ|² ≤ 1 - symA²`. -/
lemma one_sub_symA_sq_ge {h : ℝ} {ξ : ℂ} (h1 : |h * ξ.re| ≤ 1 / 4) (h2 : |h * ξ.im| ≤ 1 / 4) :
    8 * (h ^ 2 * ‖ξ‖ ^ 2) ≤ 1 - symA h ξ ^ 2 := by
  have hpi := Real.pi_pos
  have hs : ∀ c : ℝ, |h * c| ≤ 1 / 4 → 16 * (h * c) ^ 2 ≤ Real.sin (2 * Real.pi * h * c) ^ 2 := by
    intro c hc
    have hθ : |2 * Real.pi * h * c| = 2 * Real.pi * |h * c| := by
      rw [show 2 * Real.pi * h * c = (2 * Real.pi) * (h * c) by ring, abs_mul,
        abs_of_pos (by positivity)]
    have hJ := mul_abs_le_abs_sin (θ := 2 * Real.pi * h * c) (by rw [hθ]; nlinarith)
    rw [hθ, show 2 / Real.pi * (2 * Real.pi * |h * c|) = 4 * |h * c| by field_simp; ring] at hJ
    have := mul_self_le_mul_self (by positivity) hJ
    have e1 : |h * c| * |h * c| = (h * c) ^ 2 := by rw [abs_mul_abs_self]; ring
    have e2 : |Real.sin (2 * Real.pi * h * c)| * |Real.sin (2 * Real.pi * h * c)| =
        Real.sin (2 * Real.pi * h * c) ^ 2 := by rw [abs_mul_abs_self]; ring
    nlinarith
  have hD := norm_symD_sq_div_two_le h ξ
  rw [norm_symD_sq] at hD
  have hn : ‖ξ‖ ^ 2 = ξ.re ^ 2 + ξ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hn]
  nlinarith [hs _ h1, hs _ h2]

/-- **Exponential decay of the transient**: `(symA²)^N ≤ exp(-8 N h² |ξ|²)` for `|hξₖ| ≤ 1/4`. -/
lemma symA_sq_pow_le_exp {h : ℝ} {ξ : ℂ} (h1 : |h * ξ.re| ≤ 1 / 4) (h2 : |h * ξ.im| ≤ 1 / 4)
    (N : ℕ) : (symA h ξ ^ 2) ^ N ≤ Real.exp (-8 * (N * h ^ 2 * ‖ξ‖ ^ 2)) := by
  have hge := one_sub_symA_sq_ge h1 h2
  set u := 8 * (h ^ 2 * ‖ξ‖ ^ 2)
  have hx0 : 0 ≤ symA h ξ ^ 2 := sq_nonneg _
  calc (symA h ξ ^ 2) ^ N ≤ (1 - u) ^ N := pow_le_pow_left₀ hx0 (by linarith) N
    _ ≤ Real.exp (-u) ^ N :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-u)]) N
    _ = Real.exp (-8 * (N * h ^ 2 * ‖ξ‖ ^ 2)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- `sin(π h c)/h → π c` as `h → 0`. -/
lemma tendsto_sin_mul_div (c : ℝ) :
    Tendsto (fun h : ℝ => Real.sin (Real.pi * h * c) / h) (𝓝[≠] 0) (𝓝 (Real.pi * c)) := by
  have hd : HasDerivAt (fun h : ℝ => Real.sin (Real.pi * h * c)) (Real.pi * c) 0 := by
    have h1 : HasDerivAt (fun h : ℝ => Real.pi * h * c) (Real.pi * c) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul Real.pi).mul_const c
    simpa using h1.sin
  refine hd.tendsto_slope_zero.congr fun t => ?_
  simp [div_eq_inv_mul]

lemma tendsto_trig_zero (F : ℝ → ℝ) (hF : Continuous F) (c : ℝ) :
    Tendsto (fun h : ℝ => F (Real.pi * h * c)) (𝓝[≠] 0) (𝓝 (F 0)) := by
  have : Continuous fun h : ℝ => F (Real.pi * h * c) := hF.comp (by fun_prop)
  simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **The multiplier ratio tends to half the Beurling multiplier**: `bjRatio h ξ → conj ξ/(2ξ)`. -/
theorem tendsto_bjRatio {ξ : ℂ} (hξ : ξ ≠ 0) :
    Tendsto (fun h => bjRatio h ξ) (𝓝[≠] 0) (𝓝 (conj ξ / (2 * ξ))) := by
  set a := ξ.re
  set b := ξ.im
  -- half-angle variables
  let v₁ : ℝ → ℝ := fun h => Real.sin (Real.pi * h * a) / h
  let v₂ : ℝ → ℝ := fun h => Real.sin (Real.pi * h * b) / h
  let c₁ : ℝ → ℝ := fun h => Real.cos (Real.pi * h * a)
  let c₂ : ℝ → ℝ := fun h => Real.cos (Real.pi * h * b)
  let S : ℝ → ℝ := fun h => Real.sin (Real.pi * h * a) ^ 2 + Real.sin (Real.pi * h * b) ^ 2
  let G : ℝ → ℂ := fun h => ((v₁ h : ℂ) * c₁ h - I * v₂ h * c₂ h) ^ 2 /
    (((v₁ h ^ 2 + v₂ h ^ 2 : ℝ) : ℂ) * (2 - S h))
  have hab : 0 < a ^ 2 + b ^ 2 := by
    rcases ne_or_eq a 0 with ha | ha
    · positivity
    · have hb : b ≠ 0 := fun hb => hξ (Complex.ext ha hb)
      positivity
  -- `bjRatio = G` off zero
  have heq : ∀ᶠ h in 𝓝[≠] (0 : ℝ), bjRatio h ξ = G h := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
    have hs1 : Real.sin (Real.pi * h * a) = h * v₁ h := by simp only [v₁]; field_simp
    have hs2 : Real.sin (Real.pi * h * b) = h * v₂ h := by simp only [v₂]; field_simp
    have hD : symD h ξ ^ 2 = (4 * (h : ℂ) ^ 2) * ((v₁ h : ℂ) * c₁ h - I * v₂ h * c₂ h) ^ 2 := by
      simp only [symD, c₁, c₂, show 2 * Real.pi * h * ξ.re = 2 * (Real.pi * h * a) by ring,
        show 2 * Real.pi * h * ξ.im = 2 * (Real.pi * h * b) by ring, Real.sin_two_mul, hs1, hs2]
      push_cast
      ring
    have hA : ((1 - symA h ξ ^ 2 : ℝ) : ℂ) =
        (h : ℂ) ^ 2 * (((v₁ h ^ 2 + v₂ h ^ 2 : ℝ) : ℂ) * (2 - S h)) := by
      have e1 := Real.cos_sq_add_sin_sq (Real.pi * h * a)
      have e2 := Real.cos_sq_add_sin_sq (Real.pi * h * b)
      have hA0 : symA h ξ = 1 - S h := by
        simp only [symA, S, show 2 * Real.pi * h * ξ.re = 2 * (Real.pi * h * a) by ring,
          show 2 * Real.pi * h * ξ.im = 2 * (Real.pi * h * b) by ring, Real.cos_two_mul]
        linarith
      have hS : S h = h ^ 2 * (v₁ h ^ 2 + v₂ h ^ 2) := by simp only [S, hs1, hs2]; ring
      rw [hA0]
      push_cast
      rw [hS]
      push_cast
      ring
    simp only [bjRatio, G]
    rw [hD, hA, ← mul_assoc, mul_div_mul_left _ _ (by simpa using hh')]
  -- the limit of `G`
  have hv₁ := tendsto_sin_mul_div a
  have hv₂ := tendsto_sin_mul_div b
  have hc₁ := tendsto_trig_zero Real.cos Real.continuous_cos a
  have hc₂ := tendsto_trig_zero Real.cos Real.continuous_cos b
  have hS₁ := tendsto_trig_zero (fun t => Real.sin t ^ 2) (by fun_prop) a
  have hS₂ := tendsto_trig_zero (fun t => Real.sin t ^ 2) (by fun_prop) b
  simp only [Real.cos_zero, Real.sin_zero] at hc₁ hc₂ hS₁ hS₂
  have cR : ∀ {f : ℝ → ℝ} {x : ℝ}, Tendsto f (𝓝[≠] 0) (𝓝 x) →
      Tendsto (fun h => (f h : ℂ)) (𝓝[≠] 0) (𝓝 (x : ℂ)) := fun hf =>
    (Complex.continuous_ofReal.tendsto _).comp hf
  have hnum := (((cR hv₁).mul (cR hc₁)).sub
    ((tendsto_const_nhds (x := I)).mul (cR hv₂) |>.mul (cR hc₂))).pow 2
  have hden := (cR ((hv₁.pow 2).add (hv₂.pow 2))).mul
    ((tendsto_const_nhds (x := (2 : ℂ))).sub (cR (hS₁.add hS₂)))
  have hden0 : ((((Real.pi * a) ^ 2 + (Real.pi * b) ^ 2 : ℝ) : ℂ) * (2 - ((0 ^ 2 + 0 ^ 2 : ℝ) : ℂ)))
      ≠ 0 := by
    have : 0 < (Real.pi * a) ^ 2 + (Real.pi * b) ^ 2 := by
      rw [show (Real.pi * a) ^ 2 + (Real.pi * b) ^ 2 = Real.pi ^ 2 * (a ^ 2 + b ^ 2) by ring]
      have := Real.pi_pos; positivity
    simp only [ne_eq, mul_eq_zero, not_or]
    refine ⟨by exact_mod_cast this.ne', by norm_num⟩
  have hG := hnum.div hden hden0
  refine Tendsto.congr' (heq.mono fun h e => e.symm) ?_
  convert hG using 2
  have hξ' : ξ = (a : ℂ) + b * I := (Complex.re_add_im ξ).symm
  have hc : conj ξ = (a : ℂ) - b * I := by rw [hξ']; simp [map_add, map_mul, sub_eq_add_neg]
  rw [hc, div_eq_div_iff (mul_ne_zero two_ne_zero hξ) hden0]
  conv_rhs => rw [hξ']
  push_cast
  linear_combination (2 * (Real.pi : ℂ) ^ 2 * (b : ℂ) ^ 2 * ((a : ℂ) - b * I)) * I_sq

/-- **The multiplier converges to half the Beurling multiplier, with an explicit transient.**
For `ξ ≠ 0` and `ε > 0` there is `δ > 0` such that for `0 < |h| ≤ δ` and every `N`,
`‖bjMult h N ξ - conj ξ/(2ξ)‖ ≤ ε + exp(-8 N h² |ξ|²)/2`. At `N h² = T` the transient is
`exp(-8T|ξ|²)/2`, which vanishes as `T → ∞`. -/
theorem bjMult_close {ξ : ℂ} (hξ : ξ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| ≤ δ → ∀ N : ℕ,
      ‖bjMult h N ξ - conj ξ / (2 * ξ)‖ ≤ ε + Real.exp (-8 * (N * h ^ 2 * ‖ξ‖ ^ 2)) / 2 := by
  obtain ⟨δ₁, hδ₁, H⟩ := Metric.tendsto_nhdsWithin_nhds.1 (tendsto_bjRatio hξ) ε hε
  set m := |ξ.re| + |ξ.im| + 1
  have hm : 0 < m := by positivity
  refine ⟨min (δ₁ / 2) (1 / (4 * m)), by positivity, fun h hh hhδ N => ?_⟩
  have hδa : |h| ≤ δ₁ / 2 := hhδ.trans (min_le_left _ _)
  have hδb : |h| ≤ 1 / (4 * m) := hhδ.trans (min_le_right _ _)
  have hk : ∀ c : ℝ, |c| ≤ m → |h * c| ≤ 1 / 4 := fun c hc => by
    rw [abs_mul]
    calc |h| * |c| ≤ 1 / (4 * m) * m := mul_le_mul hδb hc (abs_nonneg _) (by positivity)
      _ = 1 / 4 := by field_simp
  have h1 := hk ξ.re (by simp only [m]; linarith [abs_nonneg ξ.im])
  have h2 := hk ξ.im (by simp only [m]; linarith [abs_nonneg ξ.re])
  have hpos : 0 < 1 - symA h ξ ^ 2 := by
    have := one_sub_symA_sq_ge h1 h2
    have : 0 < h ^ 2 * ‖ξ‖ ^ 2 := by
      have := norm_pos_iff.2 hξ; positivity
    linarith
  have hr : ‖bjRatio h ξ - conj ξ / (2 * ξ)‖ < ε := by
    have := H (x := h) hh (by rw [Real.dist_eq, sub_zero]; linarith)
    rwa [dist_eq_norm] at this
  have hx := symA_sq_pow_le_exp h1 h2 N
  have hx0 : 0 ≤ (symA h ξ ^ 2) ^ N := pow_nonneg (sq_nonneg _) N
  rw [bjMult_eq hpos.ne' N]
  have e : bjRatio h ξ * ((1 - (symA h ξ ^ 2) ^ N : ℝ) : ℂ) - conj ξ / (2 * ξ) =
      (bjRatio h ξ - conj ξ / (2 * ξ)) - bjRatio h ξ * (((symA h ξ ^ 2) ^ N : ℝ) : ℂ) := by
    push_cast; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
  have := norm_bjRatio_le hpos
  nlinarith [norm_nonneg (bjRatio h ξ)]

end MathlibExt.Probability.Martingale.BurkholderConformal
