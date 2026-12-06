/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.CortexSTNGPe.Resonance
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Characteristic factors of the delayed cortex–STN–GPe model

For the common positive relaxation time and nonnegative delay of Chen et al. (2020),
[§2.1, (3)–(18), (24)–(25)](https://doi.org/10.1155/2020/8824760), the delayed Jacobian
at a four-sigmoid equilibrium has two feedback loops and a feed-forward cortical projection.
Its characteristic determinant factors independently of the feed-forward entry when the other
entries are fixed. For decay `s=1/τ` and cortical feedback product `c<0`, a positive cortical
frequency exists at some nonnegative delay exactly when `−c>s²`; then it is `√(−c−s²)`.
Both sine and cosine matter: (18)'s principal arcsine loses the quadrant for `s²<−c<2s²`.
Expanding the zero-delay determinant gives `6s²` in the quadratic coefficient and `+a₂₂cs`
in the constant coefficient; equation (25) prints `4s²` and `−a₂₂cs`, respectively.
For the STN–GPe factor we prove a necessary polynomial condition, not its converse. We do not
derive four admissible frequencies from it, and (16) can divide by zero. These linear
mode results do not establish a nonlinear Hopf bifurcation, a stability interval, oscillation
in patients, or any empirical fit. They do not cover the separate delays and times of (1).
-/

@[expose] public noncomputable section

namespace Domains.Biology.Neuroscience.CortexSTNGPe

open MathlibExt.Analysis.ODE.DelayInstability Matrix Complex Set

/-- Complexified point-delay linearization at rates `x`, justified as a linearization when
`x` is a four-response equilibrium; `T` is the common nonnegative delay. -/
def linearField (P : Params) {T : ℝ} (hT : 0 ≤ T) (x : Fin 4 → ℝ) :
    C(Icc (-T) 0, Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
  pointDelay hT (-((P.tau⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _)
    (((delayedMatrix P x).map Complex.ofReal).mulVecLin.toContinuousLinearMap)

/-- Matrix of the exponential-mode residual for the common-time-constant model at rates
`x`, with spectral parameter `z`. At an equilibrium it uses the Jacobian of the history field.
The formula also has an algebraic meaning for arbitrary real `T`. -/
def characteristicMatrix (P : Params) (x : Fin 4 → ℝ) (T : ℝ) (z : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (z + (P.tau⁻¹ : ℝ)) • 1 - Complex.exp (-(T : ℂ) * z) • (delayedMatrix P x).map Complex.ofReal

/-- At any nonnegative common delay, a nonzero exponential solution of the complex point-delay
field exists exactly when its characteristic determinant vanishes. At a four-response fixed
point this field is the complexified equilibrium linearization, not the nonlinear equation. -/
theorem mode_iff_det_zero (P : Params) {T : ℝ} (hT : 0 ≤ T) (x : Fin 4 → ℝ) (z : ℂ) :
    (∃ v : Fin 4 → ℂ, v ≠ 0 ∧ IsSolution T (linearField P hT x) (expSolution z v)) ↔
      (characteristicMatrix P x T z).det = 0 := by
  let A := characteristicMatrix P x T z
  have h (v : Fin 4 → ℂ) :
      IsSolution T (linearField P hT x) (expSolution z v) ↔ A.mulVec v = 0 := by
    rw [isSolution_expSolution_iff, linearField, pointDelay_expSegment]
    change -((P.tau⁻¹ : ℝ) : ℂ) • v + _ • ((delayedMatrix P x).map ofReal).mulVec v = z • v ↔ _
    simp only [A, characteristicMatrix, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero,
      neg_smul]
    rw [add_smul]
    constructor <;> intro he <;> linear_combination (norm := abel) -he
  simp_rw [h]
  have hk := A.ker_mulVecLin_eq_bot_iff
  rw [LinearMap.ker_eq_bot, Matrix.coe_mulVecLin, Matrix.mulVec_injective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hk
  change (∃ v, v ≠ 0 ∧ A.mulVec v = 0) ↔ A.det = 0
  constructor
  · rintro ⟨v, hv, hz⟩
    by_contra hn
    exact hv (hk.mp hn v hz)
  · intro hz
    by_contra! hn
    exact hk.mpr (fun v h₀ => by by_contra hv; exact hn v hv h₀) hz

/-- The sparse characteristic matrix with diagonal shift `X`, delay multiplier `q` and
six signed Jacobian entries, ordered as in (5). This algebraic display accepts arbitrary
complex entries; only the equilibrium derivative gives the model interpretation. -/
def circuitMatrix (X q a₁₂ a₁₃ a₂₁ a₂₂ a₃₄ a₄₃ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![X, -q * a₁₂, -q * a₁₃, 0; -q * a₂₁, X - q * a₂₂, 0, 0; 0, 0, X, -q * a₃₄; 0, 0, -q * a₄₃, X]

/-- For arbitrary complex entries in the circuit's sparse pattern, the determinant is the
product of the two loop factors. In particular it has no dependence on `a₁₃` at fixed
remaining entries, including when either diagonal block is singular. -/
theorem det_circuitMatrix (X q a₁₂ a₁₃ a₂₁ a₂₂ a₃₄ a₄₃ : ℂ) :
    (circuitMatrix X q a₁₂ a₁₃ a₂₁ a₂₂ a₃₄ a₄₃).det =
      (X ^ 2 - a₂₂ * X * q - a₁₂ * a₂₁ * q ^ 2) * (X ^ 2 - a₃₄ * a₄₃ * q ^ 2) := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let A := circuitMatrix X q a₁₂ a₁₃ a₂₁ a₂₂ a₃₄ a₄₃
  have he : A.submatrix e e = Matrix.fromBlocks !![X, -q * a₁₂; -q * a₂₁, X - q * a₂₂]
      !![-q * a₁₃, 0; 0, 0] 0 !![X, -q * a₃₄; -q * a₄₃, X] := by
    ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;> rfl
  change A.det = _
  rw [← det_submatrix_equiv_self e, he, det_fromBlocks_zero₂₁, det_fin_two, det_fin_two]
  dsimp
  ring

/-- For real rates `x` and any real common lag, (7)–(8) follow from the actual model matrix;
at a four-response equilibrium both loop products below are strictly negative. -/
theorem characteristic_det (P : Params) (x : Fin 4 → ℝ) (T : ℝ) (z : ℂ) :
    let B := delayedMatrix P x
    let X := z + (P.tau⁻¹ : ℝ)
    let q := Complex.exp (-(T : ℂ) * z)
    (characteristicMatrix P x T z).det =
      (X ^ 2 - B 1 1 * X * q - (B 0 1 * B 1 0 : ℝ) * q ^ 2) *
        (X ^ 2 - (B 2 3 * B 3 2 : ℝ) * q ^ 2) := by
  dsimp only
  let B := delayedMatrix P x
  let X := z + (P.tau⁻¹ : ℝ)
  let q := Complex.exp (-(T : ℂ) * z)
  have he : characteristicMatrix P x T z = circuitMatrix X q (B 0 1) (B 0 2)
      (B 1 0) (B 1 1) (B 2 3) (B 3 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [characteristicMatrix, circuitMatrix, X, q, B, delayedMatrix, weights]
  rw [he, det_circuitMatrix]
  simp only [B, X, q, ofReal_mul]

/-- Expanding the actual determinant at zero delay gives the monic quartic in the exponent
`z`. With `s=1/τ, a=a₂₂, p=a₁₂a₂₁, c=a₃₄a₄₃`, the quadratic coefficient begins with
`6s²`, not `4s²`, and the constant coefficient contains `+acs`, not `−acs` as in (25).
For interpretation as a linearization the rates must form an equilibrium of (3). -/
theorem zero_delay_det (P : Params) (x : Fin 4 → ℝ) (z : ℂ) :
    let B := delayedMatrix P x
    let s : ℂ := (P.tau⁻¹ : ℝ)
    let a : ℂ := B 1 1
    let p : ℂ := (B 0 1 * B 1 0 : ℝ)
    let c : ℂ := (B 2 3 * B 3 2 : ℝ)
    (characteristicMatrix P x 0 z).det = z ^ 4 + (4 * s - a) * z ^ 3 +
      (6 * s ^ 2 - 3 * s * a - p - c) * z ^ 2 +
      (4 * s ^ 3 - 3 * a * s ^ 2 - 2 * (p + c) * s + a * c) * z +
      (s ^ 4 - a * s ^ 3 - (p + c) * s ^ 2 + a * c * s + p * c) := by
  dsimp only
  rw [characteristic_det]
  simp only [ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one, one_pow]
  ring

/-- The cortical factor in (8) at the purely imaginary exponent `iω`, with decay `s`, real
loop product `c` and lag `T`. In (3), `s=1/τ>0`, `c=a₃₄a₄₃<0` at equilibrium and `T≥0`. -/
def corticalFactor (s c ω T : ℝ) : ℂ :=
  ((ω : ℂ) * I + s) ^ 2 - c * Complex.exp (-(T : ℂ) * ((ω : ℂ) * I)) ^ 2

private theorem phase_square (ω T : ℝ) :
    Complex.exp (-(T : ℂ) * ((ω : ℂ) * I)) ^ 2 =
      (Real.cos (2 * ω * T) : ℂ) - Real.sin (2 * ω * T) * I := by
  rw [pow_two, ← Complex.exp_add]
  have he : -(T : ℂ) * ((ω : ℂ) * I) + -T * ((ω : ℂ) * I) = ((-(2 * ω * T) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, ofReal_neg]
  ring

private theorem cortical_components (s c ω T : ℝ) : corticalFactor s c ω T = 0 ↔
    c * Real.cos (2 * ω * T) = s ^ 2 - ω ^ 2 ∧ c * Real.sin (2 * ω * T) = -(2 * s * ω) := by
  rw [corticalFactor, phase_square, sub_eq_zero, Complex.ext_iff]
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, I_re, I_im,
    mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

private theorem phase_eq_of_components {α θ : ℝ} (ha : α ≤ Real.pi) (ht : 0 ≤ θ)
    (hc : Real.cos θ = Real.cos α) (hs : Real.sin θ = Real.sin α) :
    ∃ j : ℕ, θ = α + 2 * Real.pi * j := by
  have he : Complex.exp ((θ : ℂ) * I) = Complex.exp ((α : ℂ) * I) := by
    simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hθ := congrArg Complex.im hn
  norm_num [Complex.mul_im, Complex.mul_re] at hθ
  have hn₀ : 0 ≤ n := by
    by_contra! h
    have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show (n : ℝ) + 1 ≤ 0 by linarith)
      Real.pi_pos.le, Real.pi_pos]
  have hn' : (n.toNat : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn₀
  exact ⟨n.toNat, by rw [hn']; linarith⟩

private theorem cortical_angle {s c ω : ℝ} (hs : 0 < s) (hc : c < 0) (hw : 0 < ω)
    (hr : s ^ 2 + ω ^ 2 = -c) :
    Real.cos (Real.arccos ((s ^ 2 - ω ^ 2) / c)) = (s ^ 2 - ω ^ 2) / c ∧
    Real.sin (Real.arccos ((s ^ 2 - ω ^ 2) / c)) = -(2 * s * ω) / c := by
  have hu : -1 ≤ (s ^ 2 - ω ^ 2) / c := (le_div_iff_of_neg hc).2 (by nlinarith [sq_nonneg ω])
  have hv : (s ^ 2 - ω ^ 2) / c ≤ 1 := (div_le_iff_of_neg hc).2 (by nlinarith [sq_nonneg s])
  refine ⟨Real.cos_arccos hu hv, ?_⟩
  rw [Real.sin_arccos, Real.sqrt_eq_iff_mul_self_eq]
  · field_simp [hc.ne]
    linear_combination (s ^ 2 + ω ^ 2 - c) * -hr
  · nlinarith [sq_nonneg ((s ^ 2 - ω ^ 2) / c), mul_nonneg (sub_nonneg.mpr hv)
      (show 0 ≤ 1 + (s ^ 2 - ω ^ 2) / c by linarith)]
  · rw [le_div_iff_of_neg hc]; nlinarith [mul_pos hs hw]

/-- For positive decay `s`, negative cortical loop product `c`, positive frequency `ω` and
nonnegative common lag `T`, the cortical factor at `iω` vanishes exactly on this radius and
these phases. The inverse cosine, unlike the principal arcsine in (18), retains the quadrant
when `s² < −c < 2s²`; the integer period index starts at zero. -/
theorem cortical_root_iff {s c ω T : ℝ} (hs : 0 < s) (hc : c < 0) (hw : 0 < ω) (hT : 0 ≤ T) :
    corticalFactor s c ω T = 0 ↔ s ^ 2 + ω ^ 2 = -c ∧
      ∃ j : ℕ, 2 * ω * T = Real.arccos ((s ^ 2 - ω ^ 2) / c) + 2 * Real.pi * j := by
  rw [cortical_components]
  constructor
  · rintro ⟨h₁, h₂⟩
    have he := Real.sin_sq_add_cos_sq (2 * ω * T)
    have hn : (s ^ 2 + ω ^ 2) ^ 2 = c ^ 2 := by
      linear_combination c ^ 2 * he - (s ^ 2 - ω ^ 2 + c * Real.cos (2 * ω * T)) * h₁ -
        (-(2 * s * ω) + c * Real.sin (2 * ω * T)) * h₂
    have hr : s ^ 2 + ω ^ 2 = -c := by nlinarith [sq_nonneg s, sq_nonneg ω]
    obtain ⟨hcos, hsin⟩ := cortical_angle hs hc hw hr
    refine ⟨hr, phase_eq_of_components (Real.arccos_le_pi _) (by positivity) ?_ ?_⟩
    · rw [hcos, eq_div_iff hc.ne]; linarith
    · rw [hsin, eq_div_iff hc.ne]; linarith
  · rintro ⟨hr, j, hj⟩
    obtain ⟨hcos, hsin⟩ := cortical_angle hs hc hw hr
    rw [hj, show 2 * Real.pi * (j : ℝ) = (j : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, hcos, hsin]
    constructor <;> field_simp [hc.ne]

/-- For positive decay and negative cortical loop product, some nonnegative common delay
admits a positive cortical frequency iff `−c > s²`. The only possible positive frequency is
`√(−c−s²)`; equality at threshold does not give a positive frequency. -/
theorem cortical_frequency_iff {s c ω : ℝ} (hs : 0 < s) (hc : c < 0) :
    (0 < ω ∧ ∃ T : ℝ, 0 ≤ T ∧ corticalFactor s c ω T = 0) ↔
      s ^ 2 < -c ∧ ω = Real.sqrt (-c - s ^ 2) := by
  constructor
  · rintro ⟨hw, T, hT, h⟩
    obtain ⟨hr, _⟩ := (cortical_root_iff hs hc hw hT).mp h
    exact ⟨by nlinarith [sq_pos_of_pos hw], by rw [show -c - s ^ 2 = ω ^ 2 by linarith,
      Real.sqrt_sq hw.le]⟩
  · rintro ⟨h, rfl⟩
    let ω := Real.sqrt (-c - s ^ 2)
    have hw : 0 < ω := Real.sqrt_pos.2 (sub_pos.mpr h)
    let α := Real.arccos ((s ^ 2 - ω ^ 2) / c)
    have hd : 0 < 2 * ω := by positivity
    have hT := div_nonneg (Real.arccos_nonneg ((s ^ 2 - ω ^ 2) / c)) hd.le
    refine ⟨hw, α / (2 * ω), hT, (cortical_root_iff hs hc hw hT).2 ⟨?_, 0, ?_⟩⟩
    · dsimp [ω]; rw [Real.sq_sqrt (sub_nonneg.mpr h.le)]; ring
    · simp [mul_div_cancel₀, hd.ne']

/-- For the cortical factor of (8), positive decay `s` and inhibitory feedback `c<0`, there
exist a strictly positive imaginary frequency and a nonnegative common lag if and only if
`−c > s²`. This is an existence statement over delays, not a root at every delay. -/
theorem exists_cortical_frequency_iff {s c : ℝ} (hs : 0 < s) (hc : c < 0) :
    (∃ ω > 0, ∃ T ≥ 0, corticalFactor s c ω T = 0) ↔ s ^ 2 < -c := by
  constructor
  · rintro ⟨ω, hw, h⟩
    exact ((cortical_frequency_iff hs hc).mp ⟨hw, h⟩).1
  · intro h
    exact ⟨_, (cortical_frequency_iff hs hc).mpr ⟨h, rfl⟩⟩

/-- An imaginary root of the STN–GPe factor (8) satisfies this necessary polynomial condition
(its converse is not proved here). Here `s=1/τ`, `a=a₂₂`, `p=a₁₂a₂₁` in the model; the algebra works
for arbitrary real coefficients and lag. The proof never divides by `Q+p`, so also covers
its zero, where using (16) to recover a phase can entail `0/0`. -/
theorem stn_eliminant {s a p ω T : ℝ}
    (h : let X := (ω : ℂ) * I + s
         let q := Complex.exp (-(T : ℂ) * ((ω : ℂ) * I))
         X ^ 2 - a * X * q - p * q ^ 2 = 0) :
    let Q := s ^ 2 + ω ^ 2
    (Q + p) ^ 2 * ((Q - p) ^ 2 - a ^ 2 * Q) = 0 := by
  let X := (ω : ℂ) * I + s
  let q := Complex.exp (-(T : ℂ) * ((ω : ℂ) * I))
  let y := X / q
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  have hy : y ^ 2 - a * y - p = 0 := by
    dsimp only [y]
    field_simp [hq]
    linear_combination h
  have hnq : ‖q‖ = 1 := by simp [q, Complex.norm_exp, Complex.mul_re]
  have hQ : y.re ^ 2 + y.im ^ 2 = s ^ 2 + ω ^ 2 := by
    have hn : ‖y‖ ^ 2 = ‖X‖ ^ 2 := by simp [y, hnq]
    rw [Complex.sq_norm, Complex.sq_norm] at hn
    simpa [Complex.normSq_apply, X, pow_two, Complex.mul_re, Complex.mul_im] using hn
  have hr := congrArg Complex.re hy
  have hi := congrArg Complex.im hy
  norm_num [pow_two, Complex.mul_re, Complex.mul_im] at hr hi
  have hd : (2 * y.re - a) * y.im = 0 := by linarith
  rcases mul_eq_zero.mp hd with h₁ | h₂
  · have e : s ^ 2 + ω ^ 2 + p = 0 := by linear_combination -hr - hQ + y.re * h₁
    simp [e]
  · have e : s ^ 2 + ω ^ 2 - p = a * y.re := by rw [h₂] at hQ hr; linarith
    have e' : s ^ 2 + ω ^ 2 = y.re ^ 2 := by rw [h₂] at hQ; linarith
    dsimp only
    rw [e, e']
    ring

/-- At a four-response equilibrium, a positive cortical frequency always yields a nonzero
exponential solution of the *four*-population linearization at each corresponding nonnegative
common delay, whether or not the other loop factor also vanishes. This implication makes
no nonlinear stability or bifurcation assertion. -/
theorem mode_of_cortical_phase (P : Params) {x : Fin 4 → ℝ} (hx : IsEquilibrium P x)
    {T ω : ℝ} (hT : 0 ≤ T) (hw : 0 < ω) (j : ℕ) :
    let c := delayedMatrix P x 2 3 * delayedMatrix P x 3 2
    let s := P.tau⁻¹
    s ^ 2 + ω ^ 2 = -c → 2 * ω * T = Real.arccos ((s ^ 2 - ω ^ 2) / c) + 2 * Real.pi * j →
      ∃ v : Fin 4 → ℂ, v ≠ 0 ∧ IsSolution T (linearField P hT x) (expSolution (ω * I) v) := by
  intro c s hr ha
  have h := (cortical_root_iff (inv_pos.mpr P.tau_pos) (loop_signs P hx).2.1 hw hT).2
    ⟨hr, j, ha⟩
  rw [mode_iff_det_zero, characteristic_det]
  exact mul_eq_zero_of_right _ h

end Domains.Biology.Neuroscience.CortexSTNGPe
