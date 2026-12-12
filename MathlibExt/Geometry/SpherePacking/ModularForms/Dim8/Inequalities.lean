/-
Copyright (c) the Sphere-Packing-Lean contributors. The source file carries no
copyright line of its own; the project is licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/ModularForms/FG/Inequalities.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved into the namespace
`MathlibExt.Geometry.SpherePacking.Dim8`; adapted the proofs to the current Mathlib API and
replaced helpers by Mathlib or ATLAS declarations;
then renamed, privatized and deduplicated declarations and cited the published sources by
statement number.
-/

module
public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim8.Basic
import MathlibExt.Geometry.SpherePacking.ModularForms.Dim8.Positivity
import MathlibExt.Geometry.SpherePacking.ModularForms.Dim8.L10OverAsymptotics
import MathlibExt.NumberTheory.ModularForms.ImaginaryAxis.AsymptoticsTools

/-!
# The inequalities between `F` and `G` on the imaginary axis

For `F = (E₂ E₄ - E₆)²` and `G = H₂³ (2 H₂² + 5 H₂ H₄ + 5 H₄²)` [Lee, (50), (51)], this file
proves that `t ↦ F(it) / G(it)` is strictly decreasing on `(0, ∞)` [Lee, Proposition 5.2] and tends
to `18 / π²` as `t → 0⁺` [Lee, Proposition 5.1], and deduces the two inequalities
`F(it) + (18 / π²) G(it) > 0` and `F(it) - (18 / π²) G(it) < 0` [Lee, (52), (53)]. These are the
modular-form inequalities of [Via, Theorem 4] behind the Cohn-Elkies sign conditions.

## Main statements

* `FmodG_strictAntiOn`: [Lee, Proposition 5.2].
* `tendsto_FmodGReal_nhdsGT_zero`: [Lee, Proposition 5.1].
* `FReal_add_mul_GReal_pos`, `FReal_sub_mul_GReal_neg`: [Lee, (52), (53)].

## References

* [Lee] S. Lee, *Algebraic proof of modular form inequalities for optimal sphere packings*,
  arXiv:2406.14659v3, Section 5; equations are numbered as in v3.
* [Via] M. S. Viazovska, *The sphere packing problem in dimension 8*, Ann. of Math. (2) 185 (2017),
  no. 3, 991–1015, arXiv:1603.04246; equations and propositions are numbered as in the
  Annals version.
-/

open scoped Real Manifold Topology ArithmeticFunction.sigma ModularForm MatrixGroups Derivative
open Filter Complex UpperHalfPlane
open ModularForm
open MathlibExt.ThetaConstants MathlibExt.Discriminant MathlibExt.Quasimodular
  MathlibExt.SerreDerivative MathlibExt.ImaginaryAxis MathlibExt.QSeries
  MathlibExt.SlashGenerators

namespace MathlibExt.Geometry.SpherePacking.Dim8
open EisensteinSeries

private lemma L₁₀_pos : ResToImagAxis.Pos L₁₀ :=
  antiSerreDerPos (F := L₁₀) (k := 22) L₁₀_holo serreDerivative_L₁₀_pos L₁₀_eventuallyPos

private lemma L₁₀_resToImagAxis_re_eq (t : ℝ) (ht : 0 < t) :
    (L₁₀.resToImagAxis t).re =
      ((D F).resToImagAxis t).re * GReal t - FReal t * ((D G).resToImagAxis t).re := by
  have hF_real : ResToImagAxis.Real F := F_pos.1
  have hG_real : ResToImagAxis.Real G := G_pos.1
  have hDF_real : ResToImagAxis.Real (D F) := hF_real.normalizedDerivOfComplex F_holo
  have hDG_real : ResToImagAxis.Real (D G) := hG_real.normalizedDerivOfComplex G_holo
  have hFim : (F ⟨Complex.I * t, by simp [ht]⟩).im = 0 := by
    simpa [Function.resToImagAxis, ht] using (hF_real t ht)
  have hGim : (G ⟨Complex.I * t, by simp [ht]⟩).im = 0 := by
    simpa [Function.resToImagAxis, ht] using (hG_real t ht)
  have hDFim : (D F ⟨Complex.I * t, by simp [ht]⟩).im = 0 := by
    simpa [Function.resToImagAxis, ht] using (hDF_real t ht)
  have hDGim : (D G ⟨Complex.I * t, by simp [ht]⟩).im = 0 := by
    simpa [Function.resToImagAxis, ht] using (hDG_real t ht)
  simp [L₁₀, FReal, GReal, Function.resToImagAxis, ht, Complex.mul_re, hFim, hGim,
    hDFim, hDGim]

private lemma deriv_FmodGReal_neg {t : ℝ} (ht : 0 < t) : deriv FmodGReal t < 0 := by
  have hGne : GReal t ≠ 0 := ne_of_gt (by simpa [GReal] using (G_pos.2 t ht))
  have hLpos : 0 < (L₁₀.resToImagAxis t).re := by simpa using (L₁₀_pos.2 t ht)
  have hderiv :
      deriv FmodGReal t =
        ((-2 * π * (D F).resToImagAxis t).re * GReal t -
            FReal t * (-2 * π * (D G).resToImagAxis t).re) / (GReal t) ^ 2 := by
    simpa [FmodGReal.eq_unfold, Pi.div_def] using
      (((by simpa [FReal.eq_unfold] using hasDerivAt_re_resToImagAxis F F_holo t ht :
            HasDerivAt FReal (-2 * π * (D F).resToImagAxis t).re t)).div
        ((by simpa [GReal.eq_unfold] using hasDerivAt_re_resToImagAxis G G_holo t ht :
            HasDerivAt GReal (-2 * π * (D G).resToImagAxis t).re t)) hGne).deriv
  have hscale (z : ℂ) : (-2 * π * z).re = (-2 * Real.pi) * z.re := by simp [Complex.mul_re]
  have hnum :
      (-2 * Real.pi) * ((D F).resToImagAxis t).re * GReal t -
          FReal t * ((-2 * Real.pi) * ((D G).resToImagAxis t).re)
        = (-2 * Real.pi) * (L₁₀.resToImagAxis t).re := by
    nlinarith [congrArg (fun x : ℝ => (-2 * Real.pi) * x) (L₁₀_resToImagAxis_re_eq t ht)]
  rw [hderiv, hscale, hscale, hnum]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hLpos)
    (by simpa [pow_two] using sq_pos_of_ne_zero hGne)

/-- The function `FmodGReal`, which is $t \mapsto \operatorname{Re} F(it)/\operatorname{Re} G(it)$
for $t > 0$, is strictly decreasing on $(0, \infty)$ [Lee, Proposition 5.2]. -/
public lemma FmodG_strictAntiOn : StrictAntiOn FmodGReal (Set.Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn FmodGReal (Set.Ioi (0 : ℝ)) := fun x hx => by
    have hGne : GReal x ≠ 0 := ne_of_gt (by simpa [GReal] using (G_pos.2 x hx))
    exact ((differentiableAt_FReal hx).div (differentiableAt_GReal hx) hGne)
      |>.continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) hcont (fun t ht => ?_)
  have ht' : 0 < t :=
    by simpa [Set.mem_Ioi] using (by simpa [interior_Ioi] using ht : t ∈ Set.Ioi 0)
  simpa using deriv_FmodGReal_neg (t := t) ht'

private lemma tendsto_mul_t_resToImagAxis_A_E :
    Tendsto (fun t : ℝ => (t : ℂ) * (A_E.resToImagAxis t)) atTop (nhds (0 : ℂ)) := by
  let a : ℕ → ℂ := A_E_coeff
  have hA_series : ∀ z : ℍ, A_E z =
      ∑' n : ℕ, a n * Complex.exp (2 * π * Complex.I * ((n + 1 : ℕ) : ℂ) * (z : ℂ)) := by
    intro z
    -- Reuse the shifted `ℕ`-Fourier expansion from `ModularForms.Eisenstein`.
    simpa [a, A_E_term, A_E_coeff, mul_assoc, mul_left_comm, mul_comm] using (A_E_eq_tsum z)
  have ha :
      Summable (fun n : ℕ => ‖a n‖ * Real.exp (-(2 * π * (1 : ℝ)) * (n : ℝ))) := by
    -- Compare with a polynomially-weighted geometric series.
    let r : ℝ := Real.exp (-2 * Real.pi)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr : ‖r‖ < 1 := by
      have hr' : r < 1 := by
        simpa [r] using Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos] : (-2 * Real.pi : ℝ) < 0)
      simpa [Real.norm_of_nonneg hr0] using hr'
    have hs : Summable (fun n : ℕ => ((n : ℝ) ^ 5 : ℝ) * r ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 5 hr
    have hr_ne : r ≠ 0 := ne_of_gt (Real.exp_pos (-2 * Real.pi))
    have hs_succ : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 5 * r ^ (n + 1)) := by
      -- Shift the summable series by one.
      simpa [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 5 : ℝ) * r ^ n) 1).2 hs
    have hs_shift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 5 * r ^ n) := by
      -- Multiply by `r⁻¹` to remove the extra `r`.
      have hs_mul : Summable fun n : ℕ => (r⁻¹ : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 5 * r ^ (n + 1)) :=
        hs_succ.mul_left (r⁻¹)
      refine hs_mul.congr ?_
      intro n
      -- `r⁻¹ * (A * r^(n+1)) = A * r^n` by `pow_succ` and cancellation.
      have hcancel : (r⁻¹ : ℝ) * (r ^ n * r) = r ^ n := by
        calc
          (r⁻¹ : ℝ) * (r ^ n * r) = r ^ n * (r⁻¹ * r) := by ac_rfl
          _ = r ^ n := by simp [hr_ne]
      calc
        (r⁻¹ : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 5 * r ^ (n + 1))
            = (r⁻¹ : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 5 * (r ^ n * r)) := by
                simp [pow_succ, mul_assoc]
        _ = ((n + 1 : ℕ) : ℝ) ^ 5 * (r⁻¹ : ℝ) * (r ^ n * r) := by ac_rfl
        _ = ((n + 1 : ℕ) : ℝ) ^ 5 * r ^ n := by simp [mul_assoc, hcancel]
    have hbound : ∀ n : ℕ,
        ‖a n‖ * Real.exp (-(2 * π * (1 : ℝ)) * (n : ℝ)) ≤
          (720 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 5 * r ^ n) := by
      intro n
      have hσ : (σ 3 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 4 := by
        exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ 3 (n + 1))
      have hcoeff :
          ((n + 1 : ℕ) : ℝ) * (σ 3 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 5 := by
        nlinarith
      have hnorm_a :
          ‖a n‖ = (720 : ℝ) * ((n + 1 : ℕ) : ℝ) * (σ 3 (n + 1) : ℝ) := by
        simpa [a] using (norm_A_E_coeff (n := n))
      have hexp : Real.exp (-(2 * π * (1 : ℝ)) * (n : ℝ)) = r ^ n := by
        -- `exp (-(2π) * n) = (exp (-2π))^n`.
        calc
          Real.exp (-(2 * π * (1 : ℝ)) * (n : ℝ)) = Real.exp (-2 * Real.pi) ^ n := by
            simpa [mul_assoc, mul_left_comm, mul_comm] using (Real.exp_nat_mul (-2 * Real.pi) n)
          _ = r ^ n := by simp [r]
      -- Combine the bounds.
      rw [hnorm_a, hexp]
      have hnexp : 0 ≤ r ^ n := by positivity
      have hmul := mul_le_mul_of_nonneg_right hcoeff hnexp
      nlinarith [hmul]
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hs_shift.mul_left (720 : ℝ)) <;>
      first | exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le | exact hbound n
  simpa [cpow_one, A_E] using
    (tendsto_rpow_mul_resToImagAxis_of_fourier_shift (F := A_E) (a := a) (n₀ := 1) (c := (1 : ℝ))
      (by norm_num) hA_series ha 1)

/-- `S • (it) = i/t` on the imaginary axis. -/
private lemma modular_S_smul_imagAxis (t : ℝ) (ht : 0 < t) :
    ModularGroup.S • UpperHalfPlane.mk (Complex.I * t) (by simp [ht]) =
      UpperHalfPlane.mk (Complex.I * t⁻¹) (by simp [inv_pos.2 ht]) := by
  ext1
  -- `modular_S_smul` gives `S • z = mk (-z)⁻¹ ...`.
  -- After coercion to `ℂ` and simplification, this is `(- (I*t))⁻¹ = I*(t⁻¹)`.
  simpa [Complex.ofReal_inv, mul_assoc, mul_left_comm, mul_comm] using
    congrArg (fun z : ℍ => (z : ℂ))
      (UpperHalfPlane.modular_S_smul (z := UpperHalfPlane.mk (Complex.I * t) (by simp [ht])))

/-- The `A_E` combination transforms on the imaginary axis as
`A_E(i/t) = -t^6 A_E(it) + (6/π) t^5 E₄(it)`. -/
private lemma A_E_resToImagAxis_inv (t : ℝ) (ht : 0 < t) :
    A_E.resToImagAxis t⁻¹ =
      -((t : ℂ) ^ (6 : ℕ)) * (A_E.resToImagAxis t) + ((6 : ℂ) / π) * ((t : ℂ) ^ (5 : ℕ)) *
        ((E₄.toFun).resToImagAxis t) := by
  have htinv : 0 < t⁻¹ := inv_pos.2 ht
  -- Use the `S`-transformation laws for `E₂, E₄, E₆` at `z = it`.
  set z : ℍ := UpperHalfPlane.mk (Complex.I * t) (by simp [ht])
  have hS : ModularGroup.S • z = UpperHalfPlane.mk (Complex.I * t⁻¹) (by simp [htinv]) := by
    simpa [z] using modular_S_smul_imagAxis t ht
  have hE2 : E2 (ModularGroup.S • z) = z ^ 2 * (E2 z + 6 / (π * Complex.I * z)) :=
    E₂_S_transform z
  have hE4 : E₄ (ModularGroup.S • z) = z ^ (4 : ℕ) * E₄ z := E₄_S_transform z
  have hE6 : E₆ (ModularGroup.S • z) = z ^ (6 : ℕ) * E₆ z := E₆_S_transform z
  -- Simplify the powers of `z = i*t` appearing in the transformation.
  have hz2 : (z : ℂ) ^ (2 : ℕ) = -((t : ℂ) ^ (2 : ℕ)) := by
    simp [z, mul_pow]
  have hz4 : (z : ℂ) ^ (4 : ℕ) = (t : ℂ) ^ (4 : ℕ) := by
    simp [z, mul_pow]
  have hz6 : (z : ℂ) ^ (6 : ℕ) = -((t : ℂ) ^ (6 : ℕ)) := by
    have hI6 : (Complex.I ^ (6 : ℕ) : ℂ) = -1 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Complex.I_sq]; norm_num
    calc
      (z : ℂ) ^ (6 : ℕ) = (Complex.I * (t : ℂ)) ^ (6 : ℕ) := by simp [z]
      _ = (Complex.I ^ (6 : ℕ)) * ((t : ℂ) ^ (6 : ℕ)) := by simp [mul_pow]
      _ = -((t : ℂ) ^ (6 : ℕ)) := by simp [hI6]
  have hz5 : (z : ℂ) ^ (5 : ℕ) = Complex.I * ((t : ℂ) ^ (5 : ℕ)) := by
    have hI5 : (Complex.I ^ (5 : ℕ) : ℂ) = Complex.I := by
      rw [pow_succ, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
    calc
      (z : ℂ) ^ (5 : ℕ) = (Complex.I * (t : ℂ)) ^ (5 : ℕ) := by simp [z]
      _ = (Complex.I ^ (5 : ℕ)) * ((t : ℂ) ^ (5 : ℕ)) := by simp [mul_pow]
      _ = Complex.I * ((t : ℂ) ^ (5 : ℕ)) := by simp [hI5]
  have hdiv : (6 : ℂ) / (π * Complex.I * z) = -((6 : ℂ) / π) * ((t : ℂ)⁻¹) := by
    grind only
  -- Put everything together and simplify.
  have hAE :
      A_E (ModularGroup.S • z) =
        -((t : ℂ) ^ (6 : ℕ)) * (A_E z) + ((6 : ℂ) / π) * ((t : ℂ) ^ (5 : ℕ)) * (E₄ z) := by
    set a : ℂ := (6 : ℂ) / (π * Complex.I * z)
    have ha : a = -((6 : ℂ) / π) * ((t : ℂ)⁻¹) := by simpa [a] using hdiv
    have hcorr :
        (-((t : ℂ) ^ (6 : ℕ))) * (a * E₄ z) =
          ((6 : ℂ) / π) * ((t : ℂ) ^ (5 : ℕ)) * E₄ z := by grind only
    simp only [A_E]
    rw [hE2, hE4, hE6]
    linear_combination (E2 z * E₄ z + a * E₄ z - E₆ z) * hz6 + hcorr
  -- Convert back to `resToImagAxis`.
  let zinv : ℍ := ⟨Complex.I * t⁻¹, by simp [htinv]⟩
  have hres_inv : A_E.resToImagAxis t⁻¹ = A_E (ModularGroup.S • z) := by
    have hleft : A_E.resToImagAxis t⁻¹ = A_E zinv := by
      simp [Function.resToImagAxis, htinv, zinv]
    exact hleft.trans (congrArg A_E hS.symm)
  have hres_t : A_E.resToImagAxis t = A_E z := by
    simp [Function.resToImagAxis, ht, z]
  have hE4_t : (E₄.toFun).resToImagAxis t = E₄ z := by
    simp [Function.resToImagAxis, ht, z]
  rw [hres_inv, hAE, hres_t, hE4_t]

/-- As a consequence, `F(i/t)` is a quadratic polynomial in `t` with coefficients given by values at
`it`. -/
private lemma F_resToImagAxis_inv (t : ℝ) (ht : 0 < t) :
    F.resToImagAxis t⁻¹ =
      ((t : ℂ) ^ (12 : ℕ)) * (F.resToImagAxis t) -
        ((12 : ℂ) / π) * ((t : ℂ) ^ (11 : ℕ)) *
          (A_E.resToImagAxis t) * ((E₄.toFun).resToImagAxis t) +
          ((36 : ℂ) / (π ^ (2 : ℕ))) * ((t : ℂ) ^ (10 : ℕ)) * ((E₄.toFun).resToImagAxis t) ^ 2 := by
  -- Use `F = A_E^2` and expand `(A_E(i/t))^2` using `A_E_resToImagAxis_inv`.
  have hF (s : ℝ) (hs : 0 < s) : F.resToImagAxis s = (A_E.resToImagAxis s) ^ 2 := by
    simp [F, A_E, Function.resToImagAxis, hs, pow_two, sub_eq_add_neg]
  -- Expand and simplify.
  rw [hF _ (inv_pos.2 ht), A_E_resToImagAxis_inv t ht]
  -- `ring_nf` handles the binomial expansion; then rewrite `A_E^2` as `F`.
  ring_nf
  -- Rewrite `F.resToImagAxis t` as `A_E.resToImagAxis t ^ 2` and normalize.
  rw [hF _ ht]

/-- Transformation of `H₂` on the imaginary axis: `H₂(i/t) = t^2 * H₄(it)`. -/
private lemma resToImagAxis_inv_of_S_action₂ (F G : ℍ → ℂ)
    (hS : (F ∣[(2 : ℤ)] ModularGroup.S) = -G) (t : ℝ) (ht : 0 < t) :
    F.resToImagAxis (1 / t) = ((t : ℂ) ^ (2 : ℕ)) * G.resToImagAxis t := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hS0 := resToImagAxis_slash_S (F := F) (k := (2 : ℤ)) (t := t) ht
  have hS1 :
      -(G.resToImagAxis t) =
        (Complex.I : ℂ) ^ (-(2 : ℤ)) * (t : ℂ) ^ (-(2 : ℤ)) * F.resToImagAxis (1 / t) := by
    simpa [hS, Function.resToImagAxis, ht] using hS0
  have hS2 : G.resToImagAxis t = (t : ℂ) ^ (-(2 : ℤ)) * F.resToImagAxis (1 / t) := by
    have hIz : (Complex.I : ℂ) ^ (-(2 : ℤ)) = (-1 : ℂ) := by
      rw [zpow_neg, zpow_two, Complex.I_mul_I]; norm_num
    have : -(G.resToImagAxis t) = -((t : ℂ) ^ (-(2 : ℤ)) * F.resToImagAxis (1 / t)) := by
      simpa [hIz, mul_assoc] using hS1
    exact neg_injective this
  have hcancel : (t : ℂ) ^ (2 : ℤ) * (t : ℂ) ^ (-(2 : ℤ)) = (1 : ℂ) := by
    simpa [mul_comm] using (zpow_neg_mul_zpow_self (a := (t : ℂ)) (n := (2 : ℤ)) ht0)
  have hmul : (t : ℂ) ^ (2 : ℤ) * G.resToImagAxis t = F.resToImagAxis (1 / t) := by
    calc
      (t : ℂ) ^ (2 : ℤ) * G.resToImagAxis t =
          (t : ℂ) ^ (2 : ℤ) * ((t : ℂ) ^ (-(2 : ℤ)) * F.resToImagAxis (1 / t)) := by
            rw [hS2]
      _ = ((t : ℂ) ^ (2 : ℤ) * (t : ℂ) ^ (-(2 : ℤ))) * F.resToImagAxis (1 / t) := by
            simp [mul_assoc]
      _ = F.resToImagAxis (1 / t) := by
            rw [hcancel]
            simp
  simpa [zpow_natCast] using hmul.symm

private lemma H₂_resToImagAxis_inv (t : ℝ) (ht : 0 < t) :
    H₂.resToImagAxis t⁻¹ = ((t : ℂ) ^ (2 : ℕ)) * (H₄.resToImagAxis t) := by
  simpa [one_div] using (resToImagAxis_inv_of_S_action₂ H₂ H₄ H₂_S_action t ht)

/-- Transformation of `H₄` on the imaginary axis: `H₄(i/t) = t^2 * H₂(it)`. -/
private lemma H₄_resToImagAxis_inv (t : ℝ) (ht : 0 < t) :
    H₄.resToImagAxis t⁻¹ = ((t : ℂ) ^ (2 : ℕ)) * (H₂.resToImagAxis t) := by
  simpa [one_div] using (resToImagAxis_inv_of_S_action₂ H₄ H₂ H₄_S_action t ht)

/-- The corresponding `S`-transform formula for `G` on the imaginary axis. -/
private lemma G_resToImagAxis_inv (t : ℝ) (ht : 0 < t) :
    G.resToImagAxis t⁻¹ =
      ((t : ℂ) ^ (10 : ℕ)) *
        (H₄.resToImagAxis t) ^ 3 *
          (2 * (H₄.resToImagAxis t) ^ 2 + 5 * (H₄.resToImagAxis t) * (H₂.resToImagAxis t) +
            5 * (H₂.resToImagAxis t) ^ 2) := by
  have htinv : 0 < t⁻¹ := inv_pos.2 ht
  have hG_eval :
      G.resToImagAxis t⁻¹ =
        (H₂.resToImagAxis t⁻¹) ^ 3 *
          (2 * (H₂.resToImagAxis t⁻¹) ^ 2 + 5 * (H₂.resToImagAxis t⁻¹) * (H₄.resToImagAxis t⁻¹) +
            5 * (H₄.resToImagAxis t⁻¹) ^ 2) := by
    simp [G, Function.resToImagAxis, htinv, pow_succ, mul_assoc]
  rw [hG_eval, H₂_resToImagAxis_inv t ht, H₄_resToImagAxis_inv t ht]
  ring_nf

/-- `E₄(it) → 1` along the imaginary axis as `t → ∞`. -/
private lemma tendsto_E₄_resToImagAxis_atTop :
    Tendsto (E₄.toFun.resToImagAxis) atTop (nhds (1 : ℂ)) := by
  simpa using (Function.tendsto_resToImagAxis_atImInfty (E₄ : ℍ → ℂ) (1
      : ℂ) (EisensteinSeries.tendsto_E_atImInfty (k := 4)))

/-- `H₂(it) → 0` along the imaginary axis as `t → ∞`. -/
private lemma tendsto_H₂_resToImagAxis_atTop :
    Tendsto (H₂.resToImagAxis) atTop (nhds (0 : ℂ)) := by
  simpa using (Function.tendsto_resToImagAxis_atImInfty H₂ (0 : ℂ) H₂_tendsto_atImInfty)

/-- `H₄(it) → 1` along the imaginary axis as `t → ∞`. -/
private lemma tendsto_H₄_resToImagAxis_atTop :
    Tendsto (H₄.resToImagAxis) atTop (nhds (1 : ℂ)) := by
  simpa using (Function.tendsto_resToImagAxis_atImInfty H₄ (1 : ℂ) H₄_tendsto_atImInfty)

/-- Cusp decay for `F = A_E^2` on the imaginary axis: `t^2 * F(it) → 0`. -/
private lemma tendsto_mul_t_sq_resToImagAxis_F :
    Tendsto (fun t : ℝ => ((t : ℂ) ^ (2 : ℕ)) * F.resToImagAxis t) atTop (nhds (0 : ℂ)) := by
  have hA : Tendsto (fun t : ℝ => (t : ℂ) * (A_E.resToImagAxis t)) atTop (nhds (0 : ℂ)) :=
    tendsto_mul_t_resToImagAxis_A_E
  have hA2 : Tendsto (fun t : ℝ => ((t : ℂ) * (A_E.resToImagAxis t)) ^ 2) atTop (nhds (0 : ℂ)) := by
    simpa [pow_two, mul_zero] using hA.mul hA
  refine hA2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp [F, A_E, Function.resToImagAxis, ht, pow_two, mul_assoc,
    mul_left_comm, mul_comm, sub_eq_add_neg]

/-- The numerator in the formula for `F(i/t)/G(i/t)` tends to `36/π^2`. -/
private lemma tendsto_FmodG_num_atTop :
    Tendsto
      (fun t : ℝ =>
        ((t : ℂ) ^ (2 : ℕ)) * F.resToImagAxis t -
          ((12 : ℂ) / π) * ((t : ℂ) * (A_E.resToImagAxis t) * (E₄.toFun.resToImagAxis t)) +
            ((36 : ℂ) / (π ^ (2 : ℕ))) * (E₄.toFun.resToImagAxis t) ^ 2)
      atTop (nhds ((36 : ℂ) / (π ^ (2 : ℕ)))) := by
  have hE4 := tendsto_E₄_resToImagAxis_atTop
  have hmiddle :
      Tendsto
        (fun t : ℝ =>
          ((12 : ℂ) / π) * ((t : ℂ) * (A_E.resToImagAxis t) * (E₄.toFun.resToImagAxis t)))
        atTop (nhds (0 : ℂ)) := by
    have hprod :
        Tendsto (fun t : ℝ => ((t : ℂ) * (A_E.resToImagAxis t)) * (E₄.toFun.resToImagAxis t)) atTop
          (nhds (0 : ℂ)) := by
      simpa [zero_mul] using tendsto_mul_t_resToImagAxis_A_E.mul hE4
    simpa [mul_assoc, mul_zero] using (tendsto_const_nhds.mul hprod)
  have hE4sq : Tendsto (fun t : ℝ => (E₄.toFun.resToImagAxis t) ^ 2) atTop (nhds (1 : ℂ)) := by
    simpa [pow_two] using hE4.mul hE4
  have hlast :
      Tendsto (fun t : ℝ => ((36 : ℂ) / (π ^ (2 : ℕ))) * (E₄.toFun.resToImagAxis t) ^ 2) atTop
        (nhds (((36 : ℂ) / (π ^ (2 : ℕ))) * (1 : ℂ))) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using (tendsto_const_nhds.mul hE4sq)
  simpa [sub_eq_add_neg, add_assoc, mul_assoc]
    using (tendsto_mul_t_sq_resToImagAxis_F.sub hmiddle).add hlast

/-- The denominator in the formula for `F(i/t)/G(i/t)` tends to `2`. -/
private lemma tendsto_FmodG_den_atTop :
    Tendsto
      (fun t : ℝ =>
        (H₄.resToImagAxis t) ^ 3 *
          (2 * (H₄.resToImagAxis t) ^ 2 + 5 * (H₄.resToImagAxis t) * (H₂.resToImagAxis t) +
            5 * (H₂.resToImagAxis t) ^ 2))
      atTop (nhds (2 : ℂ)) := by
  have hH2 := tendsto_H₂_resToImagAxis_atTop
  have hH4 := tendsto_H₄_resToImagAxis_atTop
  have hH4sq : Tendsto (fun t : ℝ => (H₄.resToImagAxis t) ^ 2) atTop (nhds (1 : ℂ)) := by
    simpa [pow_two] using hH4.mul hH4
  have hH2sq : Tendsto (fun t : ℝ => (H₂.resToImagAxis t) ^ 2) atTop (nhds (0 : ℂ)) := by
    simpa [pow_two, zero_mul] using hH2.mul hH2
  have hH4H2 :
      Tendsto (fun t : ℝ => (H₄.resToImagAxis t) * (H₂.resToImagAxis t)) atTop (nhds (0 : ℂ)) := by
    simpa [mul_zero] using hH4.mul hH2
  have hpoly :
      Tendsto
        (fun t : ℝ =>
          2 * (H₄.resToImagAxis t) ^ 2 + 5 * (H₄.resToImagAxis t) * (H₂.resToImagAxis t) +
            5 * (H₂.resToImagAxis t) ^ 2)
        atTop (nhds (2 : ℂ)) := by
    have h1 : Tendsto (fun t : ℝ => (2 : ℂ) * (H₄.resToImagAxis t) ^ 2) atTop (nhds (2 : ℂ)) := by
      simpa [mul_assoc] using tendsto_const_nhds.mul hH4sq
    have h2 :
        Tendsto (fun t : ℝ => (5 : ℂ) * ((H₄.resToImagAxis t) * (H₂.resToImagAxis t))) atTop
          (nhds (0 : ℂ)) := by simpa [mul_assoc] using tendsto_const_nhds.mul hH4H2
    have h3 : Tendsto (fun t : ℝ => (5 : ℂ) * (H₂.resToImagAxis t) ^ 2) atTop (nhds (0 : ℂ)) := by
      simpa [mul_assoc] using tendsto_const_nhds.mul hH2sq
    simpa [add_assoc, add_left_comm, add_comm, mul_assoc] using h1.add (h2.add h3)
  have hH4cube : Tendsto (fun t : ℝ => (H₄.resToImagAxis t) ^ 3) atTop (nhds (1 : ℂ)) := by
    simpa [pow_succ, pow_two, Nat.succ_eq_add_one, mul_assoc] using hH4sq.mul hH4
  simpa [mul_assoc] using hH4cube.mul hpoly

/-- The quotient formula on the imaginary axis after applying `S` and canceling `t^10`. -/
private lemma FmodG_resToImagAxis_inv_formula (t : ℝ) (ht : 0 < t) :
    F.resToImagAxis t⁻¹ / G.resToImagAxis t⁻¹ =
      (((t : ℂ) ^ (2 : ℕ)) * F.resToImagAxis t -
          ((12 : ℂ) / π) * ((t : ℂ) * (A_E.resToImagAxis t) * (E₄.toFun.resToImagAxis t)) +
            ((36 : ℂ) / (π ^ (2 : ℕ))) * (E₄.toFun.resToImagAxis t) ^ 2) /
        ((H₄.resToImagAxis t) ^ 3 *
          (2 * (H₄.resToImagAxis t) ^ 2 + 5 * (H₄.resToImagAxis t) * (H₂.resToImagAxis t) +
            5 * (H₂.resToImagAxis t) ^ 2)) := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  -- Substitute the `S`-transform formulas and cancel the common `t^10`.
  rw [F_resToImagAxis_inv t ht, G_resToImagAxis_inv t ht]
  -- `field_simp` with `t ≠ 0` clears the division by `(t : ℂ)^10`.
  field_simp [ht0]

/-- `F(i/t)/G(i/t) → 18/π^2` as `t → ∞`. -/
private lemma tendsto_FmodG_resToImagAxis_inv_atTop :
    Tendsto (fun t : ℝ => F.resToImagAxis t⁻¹ / G.resToImagAxis t⁻¹) atTop
      (nhds ((18 : ℂ) / (π ^ (2 : ℕ)))) := by
  have hEq :
      (fun t : ℝ => F.resToImagAxis t⁻¹ / G.resToImagAxis t⁻¹) =ᶠ[atTop]
        fun t : ℝ =>
          (((t : ℂ) ^ (2 : ℕ)) * F.resToImagAxis t -
              ((12 : ℂ) / π) * ((t : ℂ) * (A_E.resToImagAxis t) * (E₄.toFun.resToImagAxis t)) +
                ((36 : ℂ) / (π ^ (2 : ℕ))) * (E₄.toFun.resToImagAxis t) ^ 2) /
            ((H₄.resToImagAxis t) ^ 3 *
              (2 * (H₄.resToImagAxis t) ^ 2 + 5 * (H₄.resToImagAxis t) * (H₂.resToImagAxis t) +
                5 * (H₂.resToImagAxis t) ^ 2)) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    simpa using (FmodG_resToImagAxis_inv_formula t ht)
  have hnum := tendsto_FmodG_num_atTop
  have hden := tendsto_FmodG_den_atTop
  have hquot : Tendsto (fun t : ℝ => F.resToImagAxis t⁻¹ / G.resToImagAxis t⁻¹) atTop
      (nhds (((36 : ℂ) / (π ^ (2 : ℕ))) / (2 : ℂ))) :=
    (hnum.div hden (by norm_num)).congr' hEq.symm
  have hconst : ((36 : ℂ) / (π ^ (2 : ℕ))) / (2 : ℂ) = (18 : ℂ) / (π ^ (2 : ℕ)) := by ring_nf
  simpa [hconst] using hquot

/-- The function `FmodGReal`, which is $t \mapsto \operatorname{Re} F(it)/\operatorname{Re} G(it)$
for $t > 0$, tends to $18/\pi^2$ as $t \to 0^+$ [Lee, Proposition 5.1]. -/
public theorem tendsto_FmodGReal_nhdsGT_zero :
    Tendsto FmodGReal (𝓝[>] 0) (𝓝 (18 * (π ^ (-2 : ℤ)))) := by
  -- Work in `ℂ` and take real parts at the end.
  have hQc :
      Tendsto (fun t : ℝ => F.resToImagAxis t / G.resToImagAxis t) (𝓝[>] (0 : ℝ))
        (nhds ((18 : ℂ) / (π ^ (2 : ℕ)))) :=
    (tendsto_FmodG_resToImagAxis_inv_atTop.comp tendsto_inv_nhdsGT_zero).congr'
      (Eventually.of_forall fun t => by simp [Function.comp, inv_inv])
  have hRe :
      Tendsto (fun t : ℝ => (F.resToImagAxis t / G.resToImagAxis t).re) (𝓝[>] (0 : ℝ))
        (nhds (18 / (π ^ (2 : ℕ)) : ℝ)) := by
    have hRe' :
        Tendsto (fun t : ℝ => (F.resToImagAxis t / G.resToImagAxis t).re) (𝓝[>] (0 : ℝ))
          (nhds (((18 : ℂ) / (π ^ (2 : ℕ))).re)) :=
      (Complex.continuous_re.tendsto ((18 : ℂ) / (π ^ (2 : ℕ)))).comp hQc
    have hre : (((18 : ℂ) / (π ^ (2 : ℕ))).re) = (18 / (π ^ (2 : ℕ)) : ℝ) := by
      rw [← Complex.ofReal_ofNat 18, ← Complex.ofReal_pow, ← Complex.ofReal_div,
        Complex.ofReal_re]
    simpa [hre] using hRe'
  have hEq :
      FmodGReal =ᶠ[𝓝[>] (0 : ℝ)] fun t : ℝ => (F.resToImagAxis t / G.resToImagAxis t).re := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h := congrArg Complex.re (FmodG_eq_FmodGReal (t := t) ht)
    rw [Complex.ofReal_re] at h
    exact h
  simpa [div_eq_mul_inv] using hRe.congr' hEq.symm

/-- For $t > 0$, $\operatorname{Re} F(it) + \frac{18}{\pi^2} \operatorname{Re} G(it) > 0$
[Lee, (52)], where `FReal` $t = \operatorname{Re} F(it)$ and `GReal` $t = \operatorname{Re} G(it)$.
-/
public theorem FReal_add_mul_GReal_pos {t : ℝ} (ht : 0 < t) :
    FReal t + 18 * (π ^ (-2 : ℤ)) * GReal t > 0 := by
  have hcoef : 0 < (18 : ℝ) * (π ^ (-2 : ℤ)) := mul_pos (by norm_num) (zpow_pos Real.pi_pos _)
  have hF : 0 < FReal t := by simpa [FReal] using (F_pos.2 t ht)
  have hG : 0 < GReal t := by simpa [GReal] using (G_pos.2 t ht)
  exact add_pos hF (mul_pos hcoef hG)

private lemma FmodGReal_le_rightLimitAt_zero {t : ℝ} (ht : 0 < t) :
    FmodGReal t ≤ 18 * (π ^ (-2 : ℤ)) := by
  have hlim : Tendsto FmodGReal (𝓝[>] (0 : ℝ)) (nhds (18 * (π ^ (-2 : ℤ)))) := by
    simpa using tendsto_FmodGReal_nhdsGT_zero
  refine ge_of_tendsto hlim ?_
  have hul : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ≤ t :=
    mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds ht))
      (fun u hu => le_of_lt (by simpa [Set.mem_Iio] using hu.2))
  filter_upwards [self_mem_nhdsWithin, hul] with u hu0 hut
  exact FmodG_strictAntiOn.antitoneOn hu0 ht hut

/-- For $t > 0$, $\operatorname{Re} F(it) - \frac{18}{\pi^2} \operatorname{Re} G(it) < 0$
[Lee, (53)], where `FReal` $t = \operatorname{Re} F(it)$ and `GReal` $t = \operatorname{Re} G(it)$.
-/
public theorem FReal_sub_mul_GReal_neg {t : ℝ} (ht : 0 < t) :
    FReal t - 18 * (π ^ (-2 : ℤ)) * GReal t < 0 := by
  have hGpos : 0 < GReal t := by simpa [GReal] using (G_pos.2 t ht)
  have hquot : FReal t / GReal t < 18 * (π ^ (-2 : ℤ)) := by
    simpa [FmodGReal] using lt_of_lt_of_le
      (FmodG_strictAntiOn (by simpa using half_pos ht) ht (half_lt_self ht))
      (FmodGReal_le_rightLimitAt_zero (t := t / 2) (half_pos ht))
  refine sub_lt_zero.2 ?_
  simpa [div_eq_mul_inv, ne_of_gt hGpos, mul_assoc, mul_left_comm, mul_comm]
    using mul_lt_mul_of_pos_right hquot hGpos

end MathlibExt.Geometry.SpherePacking.Dim8
