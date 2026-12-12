/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Radial Laguerre-Gaussians and the Fourier transform

On a nonzero finite-dimensional real inner product space `V` of dimension `d`, with
`𝓕 f(ξ) = ∫ f(x) e^{-2πi⟨x, ξ⟩} dx`, this file treats radial polynomial-Gaussians
`x ↦ p(π‖x‖²) e^{-π‖x‖²}`, the ansatz of the Cohn-Elkies linear programming bound
(H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Ann. of Math. 157 (2003)).

* `polyGaussR`, `polyGaussC`: polynomial-Gaussians as Schwartz functions, for every polynomial.
* `fourier_gaussC`: the Gaussian `e^{-π‖x‖²}` is its own Fourier transform.
* `laplacian_polyGaussC`: the radial Laplacian `Δ (p(u) e^{-u}) = 4π (lapOp p)(u) e^{-u}`.
* `fourier_polyGaussC`: `𝓕` maps `p(u) e^{-u}` to `(fourierProfile p)(u) e^{-u}`.
* `fourier_laguerreGaussian`: the Laguerre eigenbasis, for all `k` and `d ≥ 1`,
  `𝓕 (L_k^{(d/2-1)}(2π‖x‖²) e^{-π‖x‖²}) = (-1)^k L_k^{(d/2-1)}(2π‖x‖²) e^{-π‖x‖²}`.
* `fourier_laguerreSum`: `𝓕 (∑ a_k φ_k) = ∑ (-1)^k a_k φ_k`.
* `cohnElkies_of_polyGaussR`, `cohnElkies_of_laguerre_sos`: adapters from a profile pair with
  sum-of-squares sign certificates to the body of `IsCohnElkiesFunction`.

The eigenbasis is proved without integrals beyond the Gaussian: `𝓕` turns multiplication by
`‖x‖²` into `-Δ / (4π²)` and `Δ` into multiplication by `-4π² ‖ξ‖²`, so on profiles it commutes
with the oscillator `hamOp p = u p - lapOp p`. That operator is triangular on polynomials with
diagonal `2n + d/2`, the profile Fourier map preserves degree with leading sign `(-1)^n`, and the
Laguerre profile is the degree-`k` eigenvector, which forces the sign `(-1)^k`.
-/

@[expose] public section

open scoped SchwartzMap FourierTransform Laplacian
open Polynomial Real

namespace MathlibExt.Analysis.Fourier.RadialLaguerreGaussian

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma polynomial_gaussian_bound (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ m * Real.exp (-r ^ 2) ≤ m.factorial * Real.exp 2 := by
  have h := (div_le_iff₀ (by positivity : 0 < (m.factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp (1 + r) (by linarith) m)
  calc
    _ ≤ (Real.exp (1 + r) * m.factorial) * Real.exp (-r ^ 2) := by gcongr
    _ = m.factorial * Real.exp (1 + r - r ^ 2) := by
      rw [sub_eq_add_neg, Real.exp_add (1 + r)]
      ring
    _ ≤ _ := by gcongr; nlinarith [sq_nonneg (r - 1 / 2)]

/-- The Gaussian `x ↦ exp (-π ‖x‖²)` as a real Schwartz function. -/
def gaussR : 𝓢(V, ℝ) where
  toFun x := Real.exp (-(π * ‖x‖ ^ 2))
  smooth' := by
    have hq : (fun x : V ↦ -(π * ‖x‖ ^ 2)).HasTemperateGrowth := by fun_prop
    exact Real.contDiff_exp.comp hq.1
  decay' := by
    let q : V → ℝ := fun x ↦ -(π * ‖x‖ ^ 2)
    have hq : q.HasTemperateGrowth := by fun_prop
    intro k n
    obtain ⟨d, C, hC, hq_bound⟩ := hq.norm_iteratedFDeriv_le_uniform n
    use n.factorial * (1 + C) ^ n * ((k + d * n).factorial * Real.exp 2)
    intro x
    have hderiv : ‖iteratedFDeriv ℝ n (Real.exp ∘ q) x‖ ≤
        n.factorial * Real.exp (q x) * ((1 + C) * (1 + ‖x‖) ^ d) ^ n := by
      apply norm_iteratedFDeriv_comp_le Real.contDiff_exp hq.1 (mod_cast le_top) x
      · intro i _
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
          Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_nonneg _)]
      · intro i hi hin
        calc
          _ ≤ C * (1 + ‖x‖) ^ d := hq_bound i hin x
          _ ≤ (1 + C) * (1 + ‖x‖) ^ d := by gcongr; linarith
          _ ≤ _ := le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith)
            (one_le_pow₀ (by simp))) (by omega)
    have hqx : Real.exp (q x) ≤ Real.exp (-‖x‖ ^ 2) := by
      apply Real.exp_le_exp.2
      have := Real.two_le_pi
      have : 0 ≤ ‖x‖ ^ 2 := by positivity
      simp only [q]; nlinarith
    change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (Real.exp ∘ q) x‖ ≤ _
    calc
      _ ≤ (1 + ‖x‖) ^ k * (n.factorial * Real.exp (-‖x‖ ^ 2) *
          ((1 + C) * (1 + ‖x‖) ^ d) ^ n) := by
        gcongr
        · linarith [norm_nonneg x]
        · exact hderiv.trans (by gcongr)
      _ = n.factorial * (1 + C) ^ n * ((1 + ‖x‖) ^ (k + d * n) * Real.exp (-‖x‖ ^ 2)) := by
        rw [mul_pow, pow_add, pow_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (polynomial_gaussian_bound _ (norm_nonneg x))
        (by positivity)

@[simp] lemma gaussR_apply (x : V) : gaussR x = Real.exp (-(π * ‖x‖ ^ 2)) := rfl

/-- `π ‖x‖²`, the radial variable in which the profiles below are polynomials. -/
def radVar (x : V) : ℝ := π * ‖x‖ ^ 2

lemma hasTemperateGrowth_radVar : (radVar : V → ℝ).HasTemperateGrowth := by
  unfold radVar; fun_prop

lemma hasTemperateGrowth_evalC (p : ℂ[X]) :
    (fun x : V ↦ p.eval (radVar x : ℂ)).HasTemperateGrowth := by
  have h : (fun x : V ↦ p.eval (radVar x : ℂ)) =
      fun x ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * ((radVar x : ℂ)) ^ i := by
    funext x; exact p.eval_eq_sum_range _
  rw [h]
  have hc : (fun x : V ↦ (radVar x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hasTemperateGrowth_radVar
  exact Function.HasTemperateGrowth.sum fun i _ ↦
    (Function.HasTemperateGrowth.const _).mul (hc.pow i)

lemma hasTemperateGrowth_evalR (p : ℝ[X]) :
    (fun x : V ↦ p.eval (radVar x)).HasTemperateGrowth := by
  have h : (fun x : V ↦ p.eval (radVar x)) =
      fun x ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (radVar x) ^ i := by
    funext x; exact p.eval_eq_sum_range _
  rw [h]
  exact Function.HasTemperateGrowth.sum fun i _ ↦
    (Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_radVar.pow i)

/-- The complex Gaussian `x ↦ exp (-π ‖x‖²)`. -/
def gaussC : 𝓢(V, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM gaussR

/-- **Polynomial-Gaussian Schwartz function** (complex form): `x ↦ p(π‖x‖²) exp (-π‖x‖²)`. -/
def polyGaussC (p : ℂ[X]) : 𝓢(V, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : V ↦ p.eval (radVar x : ℂ)) gaussC

/-- **Polynomial-Gaussian Schwartz function** (real form): `x ↦ p(π‖x‖²) exp (-π‖x‖²)`. -/
def polyGaussR (p : ℝ[X]) : 𝓢(V, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (fun x : V ↦ p.eval (radVar x)) gaussR

@[simp] lemma polyGaussC_apply (p : ℂ[X]) (x : V) :
    polyGaussC p x = p.eval (radVar x : ℂ) * (Real.exp (-radVar x) : ℂ) := by
  rw [polyGaussC, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_evalC p)]
  simp [gaussC, radVar]

@[simp] lemma polyGaussR_apply (p : ℝ[X]) (x : V) :
    polyGaussR p x = p.eval (radVar x) * Real.exp (-radVar x) := by
  rw [polyGaussR, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_evalR p)]
  simp [radVar]

/-- The complexification of a real polynomial-Gaussian is the complex polynomial-Gaussian of the
mapped polynomial. -/
lemma ofReal_polyGaussR (p : ℝ[X]) (x : V) :
    ((polyGaussR p x : ℝ) : ℂ) = polyGaussC (p.map (algebraMap ℝ ℂ)) x := by
  simp only [polyGaussR_apply, polyGaussC_apply, Polynomial.eval_map_algebraMap,
    Complex.ofReal_mul]
  congr 1
  exact Polynomial.ofReal_eval (K := ℂ) p _

lemma polyGaussC_add (p q : ℂ[X]) :
    (polyGaussC (p + q) : 𝓢(V, ℂ)) = polyGaussC p + polyGaussC q := by
  ext x; simp [add_mul]

lemma polyGaussC_smul (c : ℂ) (p : ℂ[X]) :
    (polyGaussC (c • p) : 𝓢(V, ℂ)) = c • polyGaussC p := by
  ext x; simp [mul_assoc]

lemma polyGaussC_X_mul (p : ℂ[X]) :
    (polyGaussC (X * p) : 𝓢(V, ℂ)) =
      (π : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun x : V ↦ ‖x‖ ^ 2) (polyGaussC p) := by
  have h : (fun x : V ↦ ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  ext x
  simp [SchwartzMap.smulLeftCLM_apply_apply h, radVar]
  ring

lemma gaussC_coe : (gaussC : V → ℂ) = fun v ↦ Complex.exp (-(π : ℂ) * (‖v‖ : ℂ) ^ 2) := by
  funext v
  simp [gaussC]

section Fourier

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

open FourierTransform LineDeriv

/-- The Gaussian `exp (-π ‖x‖²)` is its own Fourier transform. -/
theorem fourier_gaussC : 𝓕 (gaussC : 𝓢(V, ℂ)) = gaussC := by
  ext ξ
  rw [SchwartzMap.fourier_coe, gaussC_coe,
    fourier_gaussian_innerProductSpace (by simpa using Real.pi_pos)]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [div_self hπ, Complex.one_cpow, one_mul]
  congr 1
  field_simp

/-- Laplacian of a Fourier transform: `Δ (𝓕 f) = 𝓕 (-(2π)² ‖x‖² f)`. -/
theorem laplacian_fourier (f : 𝓢(V, ℂ)) :
    Δ (𝓕 f) = 𝓕 ((-(2 * π) ^ 2 : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun x : V ↦ ‖x‖ ^ 2) f) := by
  let b := stdOrthonormalBasis ℝ V
  rw [SchwartzMap.laplacian_eq_sum b]
  simp_rw [SchwartzMap.lineDerivOp_fourier_eq]
  rw [← fourier_sum]
  congr 1
  have hsq : (fun x : V ↦ ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  have hin : ∀ m : V, (fun x : V ↦ inner ℝ x m).HasTemperateGrowth := fun m ↦ by fun_prop
  ext x
  simp only [sum_apply, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hsq, SchwartzMap.smulLeftCLM_apply_apply (hin _)]
  rw [← b.sum_sq_inner_left x]
  simp only [smul_eq_mul, Complex.real_smul, Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-- Fourier transform of a Laplacian: `𝓕 (Δ f) = -(2π)² ‖ξ‖² 𝓕 f`. -/
theorem fourier_laplacian (f : 𝓢(V, ℂ)) :
    𝓕 (Δ f) = (-(2 * π) ^ 2 : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun x : V ↦ ‖x‖ ^ 2) (𝓕 f) := by
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, SchwartzMap.fourierMultiplierCLM_apply]
  rw [fourier_smul, FourierTransform.fourier_fourierInv_eq]
  ext x
  simp

end Fourier

section RadialLaplacian

/-- The half-dimension `d / 2`, the Laguerre parameter `α = d / 2 - 1` plus one. -/
def halfDim (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : ℂ :=
  (Module.finrank ℝ V : ℂ) / 2


/-- The radial Laplacian on profiles: with `u = π ‖x‖²` and `δ = d / 2`,
`Δ (p(u) e^{-u}) = 4π (u (p'' - 2p' + p) + δ (p' - p))(u) e^{-u}`. -/
def lapOp (δ : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun p := X * (derivative (derivative p) - 2 * derivative p + p) + C δ * (derivative p - p)
  map_add' p q := by simp only [map_add]; ring
  map_smul' c p := by
    simp only [smul_eq_C_mul, RingHom.id_apply, derivative_mul, derivative_C, zero_mul, zero_add]
    ring

lemma lapOp_apply (δ : ℂ) (p : ℂ[X]) :
    lapOp δ p =
      X * (derivative (derivative p) - 2 * derivative p + p) + C δ * (derivative p - p) := rfl

/-- The entire function `w ↦ p(π w) e^{-π w}`. -/
def profExp (p : ℂ[X]) (w : ℂ) : ℂ := p.eval ((π : ℂ) * w) * Complex.exp (-((π : ℂ) * w))

lemma hasDerivAt_profExp (p : ℂ[X]) (w : ℂ) :
    HasDerivAt (profExp p) ((π : ℂ) * profExp (derivative p - p) w) w := by
  have hl : HasDerivAt (fun w : ℂ ↦ (π : ℂ) * w) (π : ℂ) w := by
    simpa using (hasDerivAt_id w).const_mul (π : ℂ)
  have h1 := (p.hasDerivAt ((π : ℂ) * w)).comp w hl
  have h2 := hl.neg.cexp
  have h3 := h1.mul h2
  unfold profExp
  convert h3 using 1
  · rfl
  · simp only [Function.comp_apply, Pi.neg_apply, eval_sub]; ring

private lemma hasDerivAt_profExp_line (p : ℂ[X]) (a b : ℝ) (z : ℂ) :
    HasDerivAt (fun z : ℂ ↦ profExp p ((a : ℂ) + 2 * b * z + z ^ 2))
      ((π : ℂ) * profExp (derivative p - p) ((a : ℂ) + 2 * b * z + z ^ 2) * (2 * b + 2 * z)) z := by
  have hQ : HasDerivAt (fun z : ℂ ↦ (a : ℂ) + 2 * b * z + z ^ 2) (2 * b + 2 * z) z := by
    have h1 : HasDerivAt (fun z : ℂ ↦ (a : ℂ) + 2 * b * z) (2 * b) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * (b : ℂ))).const_add (a : ℂ)
    have h2 : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * z) z := by
      simpa using hasDerivAt_pow 2 z
    exact h1.add h2
  exact (hasDerivAt_profExp p _).comp z hQ

private lemma hasDerivAt_profExp_line_real (p : ℂ[X]) (a b : ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ profExp p ((a : ℂ) + 2 * b * s + (s : ℂ) ^ 2))
      ((π : ℂ) * profExp (derivative p - p) ((a : ℂ) + 2 * b * s + (s : ℂ) ^ 2) * (2 * b + 2 * s))
      s :=
  (hasDerivAt_profExp_line p a b s).comp_ofReal

private lemma deriv_deriv_profExp_line (p : ℂ[X]) (a b : ℝ) :
    deriv (deriv fun s : ℝ ↦ profExp p ((a : ℂ) + 2 * b * s + (s : ℂ) ^ 2)) 0 =
      (π : ℂ) * ((π : ℂ) * profExp (derivative (derivative p - p) - (derivative p - p)) a *
        (2 * b) * (2 * b) + profExp (derivative p - p) a * 2) := by
  have hd : deriv (fun s : ℝ ↦ profExp p ((a : ℂ) + 2 * b * s + (s : ℂ) ^ 2)) =
      fun s : ℝ ↦ (π : ℂ) * profExp (derivative p - p) ((a : ℂ) + 2 * b * s + (s : ℂ) ^ 2) *
        (2 * b + 2 * s) := by
    funext s; exact (hasDerivAt_profExp_line_real p a b s).deriv
  rw [hd]
  have hlin : HasDerivAt (fun s : ℝ ↦ (2 * b + 2 * s : ℂ)) 2 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (2 : ℂ)).const_add (2 * (b : ℂ))
    simpa using this
  have h := ((hasDerivAt_profExp_line_real (derivative p - p) a b 0).const_mul (π : ℂ)).mul hlin
  refine h.deriv.trans ?_
  simp
  ring

/-- **Second derivative along a line**, for complex-valued functions. -/
private lemma iteratedFDeriv_two_apply_eq_deriv_deriv' {f : V → ℂ} {z : V}
    (hf : ContDiffAt ℝ 2 f z) (e : V) :
    iteratedFDeriv ℝ 2 f z ![e, e] = deriv (deriv fun t : ℝ ↦ f (z + t • e)) 0 := by
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hℓ : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ z + t • e) e t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const e).const_add z
  have hcont : Filter.Tendsto (fun t : ℝ ↦ z + t • e) (nhds 0) (nhds z) := by
    have : Continuous fun t : ℝ ↦ z + t • e := by fun_prop
    simpa using this.tendsto 0
  have hdiff : ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ f (z + t • e) :=
    hcont.eventually ((hf.eventually (by simp)).mono fun y hy ↦
      hy.differentiableAt (by simp))
  have hderiv : deriv (fun t : ℝ ↦ f (z + t • e)) =ᶠ[nhds 0]
      fun t ↦ fderiv ℝ f (z + t • e) e := by
    filter_upwards [hdiff] with t ht
    exact ((ht.hasFDerivAt).comp_hasDerivAt t (hℓ t)).deriv
  rw [hderiv.deriv_eq]
  have hd2 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hd2' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) (z + (0 : ℝ) • e) := by
    simpa using hd2.hasFDerivAt
  have h := ((ContinuousLinearMap.apply ℝ ℂ e).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hd2'.comp_hasDerivAt (0 : ℝ) (hℓ 0)))
  rw [show (fun t : ℝ ↦ fderiv ℝ f (z + t • e) e) =
    ⇑(ContinuousLinearMap.apply ℝ ℂ e) ∘ fderiv ℝ f ∘ fun t : ℝ ↦ z + t • e from rfl, h.deriv]
  simp

lemma polyGaussC_eq_profExp (p : ℂ[X]) (x : V) : polyGaussC p x = profExp p (‖x‖ ^ 2 : ℝ) := by
  simp [profExp, radVar, Complex.ofReal_exp]

/-- **Radial Laplacian of a polynomial-Gaussian.** With `δ = d / 2`,
`Δ (p(π‖x‖²) e^{-π‖x‖²}) = 4π (lapOp δ p)(π‖x‖²) e^{-π‖x‖²}`. -/
theorem laplacian_polyGaussC [FiniteDimensional ℝ V] (p : ℂ[X]) :
    Δ (polyGaussC p : 𝓢(V, ℂ)) =
      (4 * π : ℂ) • polyGaussC (lapOp (halfDim V) p) := by
  ext x
  rw [SchwartzMap.laplacian_apply,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hsmooth : ContDiffAt ℝ 2 (polyGaussC p : V → ℂ) x :=
    ((polyGaussC p).smooth 2).contDiffAt
  set b := stdOrthonormalBasis ℝ V
  have key : ∀ i, iteratedFDeriv ℝ 2 (polyGaussC p : V → ℂ) x ![b i, b i] =
      (π : ℂ) * ((π : ℂ) * profExp (derivative (derivative p - p) - (derivative p - p))
        (‖x‖ ^ 2 : ℝ) * (2 * (inner ℝ x (b i) : ℝ)) * (2 * (inner ℝ x (b i) : ℝ)) +
        profExp (derivative p - p) (‖x‖ ^ 2 : ℝ) * 2) := by
    intro i
    rw [iteratedFDeriv_two_apply_eq_deriv_deriv' hsmooth, ← deriv_deriv_profExp_line]
    congr 2
    funext s
    rw [polyGaussC_eq_profExp]
    congr 1
    rw [norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs,
      b.norm_eq_one i]
    push_cast
    ring
  change ∑ i, iteratedFDeriv ℝ 2 (polyGaussC p : V → ℂ) x ![b i, b i] = _
  rw [Finset.sum_congr rfl fun i _ ↦ key i]
  set P1 := profExp (derivative (derivative p - p) - (derivative p - p)) (‖x‖ ^ 2 : ℝ)
  set P2 := profExp (derivative p - p) (‖x‖ ^ 2 : ℝ)
  have hb : ∑ i, ((inner ℝ x (b i) : ℝ) : ℂ) ^ 2 = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← b.sum_sq_inner_left x]; push_cast; rfl
  calc
    _ = ∑ i, ((4 * (π : ℂ) ^ 2 * P1) * ((inner ℝ x (b i) : ℝ) : ℂ) ^ 2 + 2 * π * P2) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 4 * (π : ℂ) ^ 2 * P1 * ((‖x‖ ^ 2 : ℝ) : ℂ) +
        (Module.finrank ℝ V : ℂ) * (2 * π * P2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hb]
      simp
    _ = _ := by
      simp only [P1, P2, halfDim, smul_apply, polyGaussC_eq_profExp, profExp, lapOp_apply, eval_add,
        eval_mul,
        eval_X, eval_C, eval_sub, smul_eq_mul, derivative_sub, eval_ofNat]
      field_simp
      ring

end RadialLaplacian

section Profiles

/-- The harmonic-oscillator operator on profiles, `u ↦ u p - lapOp δ p`; it corresponds to
`π ‖x‖² - Δ / (4π)`. -/
def hamOp (δ : ℂ) (p : ℂ[X]) : ℂ[X] := X * p - lapOp δ p

lemma hamOp_eq (δ : ℂ) (p : ℂ[X]) :
    hamOp δ p = X * (2 * derivative p - derivative (derivative p)) + C δ * (p - derivative p) := by
  rw [hamOp, lapOp_apply]; ring

/-- Coefficients of `hamOp`: `(H p)_j = (2j + δ) p_j - (j + 1)(j + δ) p_{j+1}`. -/
lemma coeff_hamOp (δ : ℂ) (p : ℂ[X]) (j : ℕ) :
    (hamOp δ p).coeff j = (2 * j + δ) * p.coeff j - (j + 1) * (j + δ) * p.coeff (j + 1) := by
  rw [hamOp_eq]
  rcases j with _ | m
  · simp [coeff_derivative]
    ring
  · simp only [coeff_add, coeff_X_mul, coeff_C_mul, coeff_sub, coeff_derivative, coeff_ofNat_mul]
    push_cast
    ring

lemma natDegree_hamOp_le (δ : ℂ) {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    (hamOp δ p).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_hamOp, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hN),
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < N + 1)]
  ring

/-- **Eigen-uniqueness.** A profile of degree `≤ k` with vanishing `k`-th coefficient that is an
eigenvector of `hamOp δ` with eigenvalue `2k + δ` is zero: `hamOp` is triangular with distinct
diagonal entries `2n + δ`. -/
lemma eq_zero_of_hamOp_eigen {δ : ℂ} {k : ℕ} {r : ℂ[X]} (h : hamOp δ r = (2 * k + δ) • r)
    (hdeg : r.natDegree ≤ k) (hk : r.coeff k = 0) : r = 0 := by
  by_contra hr
  set n := r.natDegree with hn
  have hlead : r.coeff n ≠ 0 := by
    rw [hn, coeff_natDegree]; exact leadingCoeff_ne_zero.2 hr
  have hnk : n ≠ k := by rintro rfl; exact hlead hk
  have hc := congrArg (fun q : ℂ[X] ↦ q.coeff n) h
  simp only [coeff_hamOp, smul_eq_C_mul, coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < n + 1), mul_zero, sub_zero] at hc
  have h2 : (2 * ((n : ℂ) - k)) * r.coeff n = 0 := by linear_combination hc
  rcases mul_eq_zero.1 h2 with h3 | h3
  · apply hnk
    have : (n : ℂ) = k := by linear_combination h3 / 2
    exact_mod_cast this
  · exact hlead h3

/-- The Fourier transform on profiles: `p ↦ p(-lapOp δ) 1`. -/
def fourierProfile (δ : ℂ) (p : ℂ[X]) : ℂ[X] := aeval (-(lapOp δ)) p 1

lemma fourierProfile_add (δ : ℂ) (p q : ℂ[X]) :
    fourierProfile δ (p + q) = fourierProfile δ p + fourierProfile δ q := by
  simp [fourierProfile]

lemma fourierProfile_smul (δ c : ℂ) (p : ℂ[X]) :
    fourierProfile δ (c • p) = c • fourierProfile δ p := by
  simp [fourierProfile]

lemma fourierProfile_C (δ c : ℂ) : fourierProfile δ (C c) = C c := by
  simp [fourierProfile, aeval_C, Algebra.algebraMap_eq_smul_one, smul_eq_C_mul]

lemma fourierProfile_X_mul (δ : ℂ) (p : ℂ[X]) :
    fourierProfile δ (X * p) = -lapOp δ (fourierProfile δ p) := by
  simp [fourierProfile, aeval_X]

lemma fourierProfile_sum (δ : ℂ) (s : Finset ℕ) (f : ℕ → ℂ[X]) :
    fourierProfile δ (∑ i ∈ s, f i) = ∑ i ∈ s, fourierProfile δ (f i) := by
  simp [fourierProfile, map_sum, LinearMap.sum_apply]

lemma fourierProfile_X_pow (δ : ℂ) (n : ℕ) :
    (fourierProfile δ (X ^ n)).natDegree ≤ n ∧ (fourierProfile δ (X ^ n)).coeff n = (-1) ^ n := by
  induction n with
  | zero => simp [fourierProfile]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    set q := fourierProfile δ (X ^ n)
    have hq : fourierProfile δ (X ^ (n + 1)) = hamOp δ q - X * q := by
      rw [pow_succ', fourierProfile_X_mul, hamOp]; ring
    rw [hq]
    have hH := natDegree_hamOp_le δ h1
    refine ⟨?_, ?_⟩
    · refine (natDegree_sub_le _ _).trans (max_le (hH.trans (Nat.le_succ n)) ?_)
      exact (natDegree_mul_le).trans (by simp [natDegree_X]; omega)
    · rw [coeff_sub, coeff_X_mul, h2, coeff_eq_zero_of_natDegree_lt (by omega)]
      ring

lemma fourierProfile_degree (δ : ℂ) {p : ℂ[X]} {k : ℕ} (hp : p.natDegree ≤ k) :
    (fourierProfile δ p).natDegree ≤ k ∧
      (fourierProfile δ p).coeff k = (-1) ^ k * p.coeff k := by
  have hsum : p = ∑ i ∈ Finset.range (k + 1), p.coeff i • X ^ i := by
    conv_lhs => rw [p.as_sum_range' (k + 1) (by omega)]
    simp [smul_eq_C_mul, C_mul_X_pow_eq_monomial]
  rw [hsum, fourierProfile_sum]
  simp only [fourierProfile_smul]
  refine ⟨?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    refine (natDegree_smul_le _ _).trans ((fourierProfile_X_pow δ i).1.trans ?_)
    rw [Finset.mem_range] at hi; omega
  · rw [finsetSum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp [(fourierProfile_X_pow δ k).2, mul_comm]
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [smul_eq_C_mul, coeff_C_mul, coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (fourierProfile_X_pow δ i).1 hi), mul_zero]

end Profiles

section FourierProfiles

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

open FourierTransform

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma polyGaussC_one : (polyGaussC 1 : 𝓢(V, ℂ)) = gaussC := by
  ext x; simp [gaussC, radVar]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma polyGaussC_neg (p : ℂ[X]) : (polyGaussC (-p) : 𝓢(V, ℂ)) = -polyGaussC p := by
  ext x; simp

private lemma fourier_sq_mul (g : 𝓢(V, ℂ)) :
    𝓕 (SchwartzMap.smulLeftCLM ℂ (fun x : V ↦ ‖x‖ ^ 2) g) =
      ((-(2 * π) ^ 2 : ℂ)⁻¹) • Δ (𝓕 g) := by
  have hc : (-(2 * π) ^ 2 : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [this]
  rw [laplacian_fourier, fourier_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **Fourier transform of a polynomial-Gaussian.** `𝓕 (p(π‖x‖²) e^{-π‖x‖²})` is again a
polynomial-Gaussian, with profile `fourierProfile (d/2) p`. -/
theorem fourier_polyGaussC (p : ℂ[X]) :
    𝓕 (polyGaussC p : 𝓢(V, ℂ)) = polyGaussC (fourierProfile (halfDim V) p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [fourierProfile_C, ← mul_one (C a), ← smul_eq_C_mul, polyGaussC_smul,
      fourier_smul, polyGaussC_one, fourier_gaussC]
  | add p q hp hq =>
    rw [polyGaussC_add, FourierAdd.fourier_add, hp, hq, fourierProfile_add, polyGaussC_add]
  | monomial n a ih =>
    have hX : C a * X ^ (n + 1) = X * (C a * X ^ n) := by ring
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [hX, polyGaussC_X_mul, fourier_smul, fourier_sq_mul, ih, laplacian_polyGaussC,
      fourierProfile_X_mul, polyGaussC_neg, smul_smul, smul_smul]
    ext x
    simp only [smul_apply, smul_eq_mul, neg_apply, halfDim]
    field_simp
    ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma polyGaussC_eq_zero [Nontrivial V] {r : ℂ[X]} (h : (polyGaussC r : 𝓢(V, ℂ)) = 0) :
    r = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (n : ℂ)) Nat.cast_injective
  intro n
  obtain ⟨x, hx⟩ := exists_norm_eq V (Real.sqrt_nonneg ((n : ℝ) / π))
  have hv : radVar x = n := by
    rw [radVar, hx, Real.sq_sqrt (by positivity)]
    field_simp
  have := congrArg (fun f : 𝓢(V, ℂ) ↦ f x) h
  simp only [polyGaussC_apply, hv, zero_apply] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · exact h1
  · exact absurd h1 (by exact_mod_cast (Real.exp_pos _).ne')

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma sq_mul_polyGaussC (r : ℂ[X]) :
    SchwartzMap.smulLeftCLM ℂ (fun x : V ↦ ‖x‖ ^ 2) (polyGaussC r) =
      (π : ℂ)⁻¹ • polyGaussC (X * r) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [polyGaussC_X_mul, smul_smul, inv_mul_cancel₀ hπ, one_smul]

/-- The profile Fourier transform intertwines `lapOp` with multiplication by `-u`. -/
lemma fourierProfile_lapOp [Nontrivial V] (p : ℂ[X]) :
    fourierProfile (halfDim V) (lapOp (halfDim V) p) =
      -(X * fourierProfile (halfDim V) p) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h := fourier_laplacian (polyGaussC p : 𝓢(V, ℂ))
  rw [laplacian_polyGaussC, fourier_smul, fourier_polyGaussC, fourier_polyGaussC,
    sq_mul_polyGaussC, smul_smul] at h
  apply sub_eq_zero.1
  apply polyGaussC_eq_zero (V := V)
  rw [sub_eq_add_neg, polyGaussC_add, polyGaussC_neg, polyGaussC_neg, neg_neg]
  have h4 : (4 * π : ℂ) ≠ 0 := by simp [hπ]
  have h' := congrArg (fun f ↦ (4 * π : ℂ)⁻¹ • f) h
  simp only [smul_smul, inv_mul_cancel₀ h4, one_smul] at h'
  rw [h']
  ext x
  simp only [add_apply, smul_apply, smul_eq_mul, halfDim, zero_apply]
  field_simp
  ring

/-- The profile Fourier transform commutes with the harmonic oscillator `hamOp`. -/
lemma fourierProfile_hamOp [Nontrivial V] (p : ℂ[X]) :
    fourierProfile (halfDim V) (hamOp (halfDim V) p) =
      hamOp (halfDim V) (fourierProfile (halfDim V) p) := by
  have hsub : ∀ q r : ℂ[X], fourierProfile (halfDim V) (q - r) =
      fourierProfile (halfDim V) q - fourierProfile (halfDim V) r := by
    intro q r
    rw [sub_eq_add_neg, fourierProfile_add, ← neg_one_smul ℂ r, fourierProfile_smul]
    simp [sub_eq_add_neg]
  rw [hamOp, hsub, fourierProfile_X_mul, fourierProfile_lapOp (V := V), hamOp]
  ring

/-- **Eigenfunctions of the Fourier transform.** If a profile `h` of degree `≤ k` satisfies the
radial Laguerre equation `hamOp (d/2) h = (2k + d/2) h`, then
`𝓕 (h(π‖x‖²) e^{-π‖x‖²}) = (-1)^k h(π‖x‖²) e^{-π‖x‖²}`. -/
theorem fourier_polyGaussC_of_hamOp [Nontrivial V] {h : ℂ[X]} {k : ℕ} (hdeg : h.natDegree ≤ k)
    (heig : hamOp (halfDim V) h = (2 * k + halfDim V) • h) :
    𝓕 (polyGaussC h : 𝓢(V, ℂ)) = ((-1 : ℂ) ^ k) • polyGaussC h := by
  rw [fourier_polyGaussC, ← polyGaussC_smul]
  congr 1
  set T := fourierProfile (halfDim V) h
  obtain ⟨hTdeg, hTk⟩ := fourierProfile_degree (halfDim V) hdeg
  have hr := eq_zero_of_hamOp_eigen (δ := halfDim V) (k := k) (r := T - (-1 : ℂ) ^ k • h) ?_ ?_ ?_
  · exact sub_eq_zero.1 hr
  · have hlin : ∀ q r : ℂ[X], hamOp (halfDim V) (q - r) =
        hamOp (halfDim V) q - hamOp (halfDim V) r := by
      intro q r; simp only [hamOp, map_sub]; ring
    have hsm : ∀ (c : ℂ) (q : ℂ[X]), hamOp (halfDim V) (c • q) = c • hamOp (halfDim V) q := by
      intro c q; rw [hamOp, hamOp, map_smul, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul]; ring
    rw [hlin, hsm, heig, ← fourierProfile_hamOp (V := V), heig, fourierProfile_smul,
      smul_sub, smul_comm]
  · refine (natDegree_sub_le _ _).trans (max_le hTdeg ((natDegree_smul_le _ _).trans hdeg))
  · rw [coeff_sub, hTk, smul_eq_C_mul, coeff_C_mul, sub_self]

end FourierProfiles

section Laguerre

/-- The generalized Laguerre polynomial
`L_k^{(α)}(y) = ∑_{j ≤ k} (-1)^j binom(k + α, k - j) y^j / j!`, with the generalized binomial
coefficient written as `binom(k + α, k - j) = ∏_{i < k - j} (α + j + 1 + i) / (k - j)!`. -/
def laguerre (α : ℂ) (k : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (k + 1),
    C ((-1) ^ j / ((j.factorial : ℂ) * ((k - j).factorial : ℂ)) *
      ∏ i ∈ Finset.range (k - j), (α + j + 1 + i)) * X ^ j

/-- Coefficients of the radial Laguerre profile `u ↦ L_k^{(δ-1)}(2u)`. -/
def lagCoeff (δ : ℂ) (k j : ℕ) : ℂ :=
  (-2) ^ j / ((j.factorial : ℂ) * ((k - j).factorial : ℂ)) * ∏ i ∈ Finset.range (k - j), (δ + j + i)

/-- The radial Laguerre profile `u ↦ L_k^{(δ-1)}(2u)`; with `δ = d/2` and `u = π ‖x‖²` it gives the
Laguerre-Gaussian `φ_k(x) = L_k^{(d/2-1)}(2π‖x‖²) e^{-π‖x‖²}`. -/
def laguerreProfile (δ : ℂ) (k : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (k + 1), C (lagCoeff δ k j) * X ^ j

lemma eval_laguerreProfile (δ : ℂ) (k : ℕ) (u : ℂ) :
    (laguerreProfile δ k).eval u = (laguerre (δ - 1) k).eval (2 * u) := by
  simp only [laguerreProfile, laguerre, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    lagCoeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have : ∏ i ∈ Finset.range (k - j), (δ + j + i) =
      ∏ i ∈ Finset.range (k - j), (δ - 1 + j + 1 + i) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [this, mul_pow, neg_pow]
  ring

lemma coeff_laguerreProfile (δ : ℂ) (k j : ℕ) :
    (laguerreProfile δ k).coeff j = if j ≤ k then lagCoeff δ k j else 0 := by
  simp only [laguerreProfile, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

lemma natDegree_laguerreProfile_le (δ : ℂ) (k : ℕ) : (laguerreProfile δ k).natDegree ≤ k := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  rw [Finset.mem_range] at hj; omega

private lemma lagCoeff_succ (δ : ℂ) {k j : ℕ} (hj : j + 1 ≤ k) :
    ((j : ℂ) + 1) * (j + δ) * lagCoeff δ k (j + 1) = -2 * ((k : ℂ) - j) * lagCoeff δ k j := by
  obtain ⟨m, rfl⟩ : ∃ m, k = j + 1 + m := ⟨k - (j + 1), by omega⟩
  have h1 : j + 1 + m - j = m + 1 := by omega
  have h2 : j + 1 + m - (j + 1) = m := by omega
  simp only [lagCoeff, h1, h2, Finset.prod_range_succ', Nat.factorial_succ]
  have hP : ∏ i ∈ Finset.range m, (δ + (j : ℕ) + ((i + 1 : ℕ) : ℂ)) =
      ∏ i ∈ Finset.range m, (δ + ((j + 1 : ℕ) : ℂ) + i) :=
    Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
  rw [hP]
  have hjf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have hmf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  push_cast
  field_simp
  ring

/-- **Laguerre equation for the radial profile.**
`hamOp δ (L_k^{(δ-1)}(2u)) = (2k + δ) L_k^{(δ-1)}(2u)`. -/
theorem hamOp_laguerreProfile (δ : ℂ) (k : ℕ) :
    hamOp δ (laguerreProfile δ k) = (2 * k + δ) • laguerreProfile δ k := by
  ext j
  rw [coeff_hamOp, smul_eq_C_mul, coeff_C_mul, coeff_laguerreProfile, coeff_laguerreProfile]
  by_cases hjk : j + 1 ≤ k
  · simp only [show j ≤ k by omega, hjk, ↓reduceIte]
    linear_combination (-1 : ℂ) * lagCoeff_succ δ hjk
  · simp only [hjk, ↓reduceIte]
    by_cases hj : j ≤ k
    · have : j = k := by omega
      subst this
      simp only [hj, ↓reduceIte]
      ring
    · simp only [hj, ↓reduceIte]
      ring

section FourierLaguerre

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

open FourierTransform

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The Laguerre-Gaussian `φ_k^{(d)}(x) = L_k^{(d/2-1)}(2π‖x‖²) e^{-π‖x‖²}`. -/
lemma polyGaussC_laguerreProfile_apply (k : ℕ) (x : V) :
    polyGaussC (laguerreProfile (halfDim V) k) x =
      (laguerre (halfDim V - 1) k).eval (2 * ((π * ‖x‖ ^ 2 : ℝ) : ℂ)) *
        (Real.exp (-(π * ‖x‖ ^ 2)) : ℂ) := by
  rw [polyGaussC_apply, eval_laguerreProfile]
  rfl

/-- **Laguerre Fourier eigenbasis.** For every `k` and every nonzero finite-dimensional real
inner product space of dimension `d`,
`𝓕 (φ_k^{(d)}) = (-1)^k φ_k^{(d)}` where `φ_k^{(d)}(x) = L_k^{(d/2-1)}(2π‖x‖²) e^{-π‖x‖²}` and
`𝓕 f(ξ) = ∫ f(x) e^{-2πi⟨x, ξ⟩} dx`. -/
theorem fourier_laguerreGaussian [Nontrivial V] (k : ℕ) :
    𝓕 (polyGaussC (laguerreProfile (halfDim V) k) : 𝓢(V, ℂ)) =
      ((-1 : ℂ) ^ k) • polyGaussC (laguerreProfile (halfDim V) k) :=
  fourier_polyGaussC_of_hamOp (natDegree_laguerreProfile_le _ k) (hamOp_laguerreProfile _ k)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma polyGaussC_sum (s : Finset ℕ) (f : ℕ → ℂ[X]) :
    (polyGaussC (∑ k ∈ s, f k) : 𝓢(V, ℂ)) = ∑ k ∈ s, polyGaussC (f k) := by
  induction s using Finset.induction_on with
  | empty => ext x; simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, polyGaussC_add, ih]

/-- **Fourier transform of a Laguerre expansion.** If `f = ∑ a_k φ_k` then
`𝓕 f = ∑ (-1)^k a_k φ_k`. -/
theorem fourier_laguerreSum [Nontrivial V] (s : Finset ℕ) (a : ℕ → ℂ) :
    𝓕 (polyGaussC (∑ k ∈ s, a k • laguerreProfile (halfDim V) k) : 𝓢(V, ℂ)) =
      polyGaussC (∑ k ∈ s, ((-1 : ℂ) ^ k * a k) • laguerreProfile (halfDim V) k) := by
  rw [polyGaussC_sum, polyGaussC_sum, fourier_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [polyGaussC_smul, polyGaussC_smul, fourier_smul, fourier_laguerreGaussian, smul_smul,
    mul_comm]

end FourierLaguerre

end Laguerre

section CohnElkies

/-- A sum of squares plus `(X - a)` times a sum of squares is nonnegative on `[a, ∞)`. -/
lemma eval_nonneg_of_sos {m n : ℕ} (g : Fin m → ℝ[X]) (h : Fin n → ℝ[X]) (a : ℝ) {y : ℝ}
    (hy : a ≤ y) : 0 ≤ (∑ i, g i ^ 2 + (X - C a) * ∑ i, h i ^ 2).eval y := by
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_finsetSum, eval_pow]
  have h1 : 0 ≤ ∑ i, (g i).eval y ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ i, (h i).eval y ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have : 0 ≤ y - a := by linarith
  have := mul_nonneg this h2
  linarith

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

open FourierTransform

/-- **Polynomial-Gaussian to Cohn-Elkies adapter.** Let `f(x) = p(π‖x‖²) e^{-π‖x‖²}` with Fourier
transform `𝓕 f(ξ) = q(π‖ξ‖²) e^{-π‖ξ‖²}`. If `p(0) = q(0) = 1`, `p ≤ 0` on `[π r², ∞)` and
`q ≥ 0` on `[0, ∞)`, then `f` satisfies the Cohn-Elkies conditions for radius `r`: it is
radial, `f(0) = 𝓕 f(0) = 1`, `f(x) ≤ 0` for `‖x‖ ≥ r`, and `𝓕 f` is real and nonnegative.
The conclusion is the body of `IsCohnElkiesFunction r f` from
`WantedExt/Analysis/CohnElkiesMagicFunctionsOWR782Problem004Wanted.lean`. -/
theorem cohnElkies_of_polyGaussR (p q : ℝ[X]) {r : ℝ} (hr : 0 ≤ r)
    (hF : ∀ ξ : V, 𝓕 (fun x : V ↦ (polyGaussR p x : ℂ)) ξ = (polyGaussR q ξ : ℂ))
    (hp0 : p.eval 0 = 1) (hq0 : q.eval 0 = 1)
    (hneg : ∀ y, π * r ^ 2 ≤ y → p.eval y ≤ 0) (hpos : ∀ y, 0 ≤ y → 0 ≤ q.eval y) :
    (∀ x y : V, ‖x‖ = ‖y‖ → polyGaussR p x = polyGaussR p y) ∧ polyGaussR p (0 : V) = 1 ∧
      𝓕 (fun x : V ↦ (polyGaussR p x : ℂ)) 0 = 1 ∧
      (∀ x : V, r ≤ ‖x‖ → polyGaussR p x ≤ 0) ∧
      ∀ ξ : V, (𝓕 (fun x : V ↦ (polyGaussR p x : ℂ)) ξ).im = 0 ∧
        0 ≤ (𝓕 (fun x : V ↦ (polyGaussR p x : ℂ)) ξ).re := by
  refine ⟨fun x y hxy ↦ by simp [radVar, hxy], by simp [radVar, hp0], ?_, fun x hx ↦ ?_,
    fun ξ ↦ ?_⟩
  · rw [hF]; simp [radVar, hq0]
  · rw [polyGaussR_apply]
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    apply hneg
    unfold radVar
    gcongr
  · rw [hF]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re, polyGaussR_apply]
    exact mul_nonneg (hpos _ (by unfold radVar; positivity)) (Real.exp_pos _).le

/-- **Laguerre-SOS to Cohn-Elkies adapter.** Let `p, q` be real profiles with Laguerre expansions
`p = ∑ a_k L_k^{(d/2-1)}(2u)` and `q = ∑ (-1)^k a_k L_k^{(d/2-1)}(2u)`, normalized by
`p(0) = q(0) = 1`, and with sum-of-squares certificates
`-p = σ₀ + (X - π r²) σ₁` and `q = τ₀ + X τ₁`. Then `x ↦ p(π‖x‖²) e^{-π‖x‖²}` satisfies the
Cohn-Elkies conditions for radius `r` (the body of `IsCohnElkiesFunction r`). -/
theorem cohnElkies_of_laguerre_sos [Nontrivial V] (s : Finset ℕ) (a : ℕ → ℝ) (p q : ℝ[X])
    {r : ℝ} (hr : 0 ≤ r)
    (hp : p.map (algebraMap ℝ ℂ) = ∑ k ∈ s, (a k : ℂ) • laguerreProfile (halfDim V) k)
    (hq : q.map (algebraMap ℝ ℂ) =
      ∑ k ∈ s, ((-1 : ℂ) ^ k * a k) • laguerreProfile (halfDim V) k)
    (hp0 : p.eval 0 = 1) (hq0 : q.eval 0 = 1)
    {m₀ m₁ m₂ m₃ : ℕ} (σ₀ : Fin m₀ → ℝ[X]) (σ₁ : Fin m₁ → ℝ[X]) (τ₀ : Fin m₂ → ℝ[X])
    (τ₁ : Fin m₃ → ℝ[X])
    (hpsos : -p = ∑ i, σ₀ i ^ 2 + (X - C (π * r ^ 2)) * ∑ i, σ₁ i ^ 2)
    (hqsos : q = ∑ i, τ₀ i ^ 2 + (X - C 0) * ∑ i, τ₁ i ^ 2) :
    (∀ x y : V, ‖x‖ = ‖y‖ → polyGaussR p x = polyGaussR p y) ∧ polyGaussR p (0 : V) = 1 ∧
      𝓕 (fun x : V ↦ (polyGaussR p x : ℂ)) 0 = 1 ∧
      (∀ x : V, r ≤ ‖x‖ → polyGaussR p x ≤ 0) ∧
      ∀ ξ : V, (𝓕 (fun x : V ↦ (polyGaussR p x : ℂ)) ξ).im = 0 ∧
        0 ≤ (𝓕 (fun x : V ↦ (polyGaussR p x : ℂ)) ξ).re := by
  refine cohnElkies_of_polyGaussR p q hr ?_ hp0 hq0 ?_ ?_
  · intro ξ
    have hcoe : (fun x : V ↦ (polyGaussR p x : ℂ)) =
        ⇑(polyGaussC (p.map (algebraMap ℝ ℂ)) : 𝓢(V, ℂ)) := by
      funext x; exact ofReal_polyGaussR p x
    rw [hcoe, ← SchwartzMap.fourier_coe, hp, fourier_laguerreSum, ← hq, ofReal_polyGaussR]
  · intro y hy
    have := eval_nonneg_of_sos σ₀ σ₁ (π * r ^ 2) hy
    rw [← hpsos, eval_neg] at this
    linarith
  · intro y hy
    rw [hqsos]
    exact eval_nonneg_of_sos τ₀ τ₁ 0 hy

end CohnElkies

end

end MathlibExt.Analysis.Fourier.RadialLaguerreGaussian
