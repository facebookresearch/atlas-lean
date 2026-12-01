/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
import Mathlib.Tactic.FinCases

/-!
# Characteristic modes of a delayed Hindmarsh–Rose network

We use ordinary difference coupling on a finite static network of at least two vertices with
symmetric nonnegative weights. The two diffusion strengths and the slow-feedback delay are
nonnegative; the slow rate and sensitivity are positive. At a spatially constant equilibrium,
we consider separated exponential solutions of the first variation along an actual spatial
eigenvector. This tests a mode's spectrum, not nonlinear stability or a complete expansion of
arbitrary delay histories.

Reference: Q. Zheng et al., *Spatiotemporal Patterns in a General Networked Hindmarsh-Rose
Model*, Frontiers in Physiology 13 (2022), equations (1)–(8), ordinary diffusion (`q = 1`),
<https://doi.org/10.3389/fphys.2022.936982>.
-/

namespace Domains.Biology.Neuroscience.HindmarshRoseModes

open Matrix
open scoped NNReal

public section

/-- Reaction parameters and nonnegative voltage and recovery diffusion strengths. The slow
rate `r` and sensitivity `s` are strictly positive. -/
structure Parameters where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  current : ℝ
  r : ℝ
  s : ℝ
  reference : ℝ
  d₁ : ℝ
  d₂ : ℝ
  rate_pos : 0 < r
  sensitivity_pos : 0 < s
  voltage_nonneg : 0 ≤ d₁
  recovery_nonneg : 0 ≤ d₂

/-- A static finite network with symmetric nonnegative edge weights and at least two vertices. -/
structure Network (n : ℕ) where
  weight : Matrix (Fin n) (Fin n) ℝ
  symmetric : weight.IsSymm
  nonneg : ∀ i j, 0 ≤ weight i j
  two_le : 2 ≤ n

/-- A scalar resting state solves all three uncoupled reaction equations. -/
structure Rest (p : Parameters) where
  x : ℝ
  y : ℝ
  z : ℝ
  voltage : y - p.a * x ^ 3 + p.b * x ^ 2 + p.current - z = 0
  recovery : p.c - p.d * x ^ 2 - y = 0
  slow : p.r * (p.s * (x - p.reference) - z) = 0

variable {n : ℕ} {K : Type*}

/-- Signed graph Laplacian action: sum of weighted neighbor-minus-local differences. The
coefficient map allows the same real network to act on real or complex fields. -/
@[expose] noncomputable def diffusion [CommRing K] (G : Network n) (f : ℝ →+* K)
    (v : Fin n → K) (i : Fin n) : K := ∑ j, f (G.weight i j) * (v j - v i)

/-- The network field at a vertex, given current voltage, recovery and slow variables and the
slow variable sampled at the delayed time. Only voltage receives the delayed feedback. -/
@[expose] noncomputable def field [CommRing K] (G : Network n) (p : Parameters) (f : ℝ →+* K)
    (U : Fin 3 → Fin n → K) (lag : Fin n → K) (i : Fin n) : Fin 3 → K :=
  ![U 1 i - f p.a * U 0 i ^ 3 + f p.b * U 0 i ^ 2 + f p.current - lag i +
      f p.d₁ * diffusion G f (U 0) i,
    f p.c - f p.d * U 0 i ^ 2 - U 1 i + f p.d₂ * diffusion G f (U 1) i,
    f p.r * (f p.s * (U 0 i - f p.reference) - U 2 i)]

/-- Spatially and temporally constant histories at a scalar resting state have zero derivative
and satisfy the real network equations, for every nonnegative slow-feedback delay. -/
theorem rest_solution (G : Network n) (p : Parameters) (e : Rest p) (τ : ℝ≥0)
    (t : ℝ) (i : Fin n) (k : Fin 3) :
    let U := fun (_ : ℝ) (j : Fin 3) (_ : Fin n) => ![e.x, e.y, e.z] j
    HasDerivAt (fun t => U t k i)
      (field G p (RingHom.id ℝ) (U t) (U (t - τ) 2) i k) t := by
  dsimp only
  convert hasDerivAt_const t (![e.x, e.y, e.z] k) using 1
  fin_cases k <;> simp [field, diffusion, e.voltage, e.recovery, e.slow]

/-- Instantaneous first variation on current perturbations and an independently supplied
perturbation of delayed slow feedback, evaluated about the scalar rest `e`. -/
@[expose] noncomputable def variation [CommRing K] (G : Network n) (p : Parameters) (e : Rest p)
    (f : ℝ →+* K) (V : Fin 3 → Fin n → K) (lag : Fin n → K) (i : Fin n) : Fin 3 → K :=
  ![V 1 i - f (3 * p.a * e.x ^ 2 - 2 * p.b * e.x) * V 0 i - lag i +
      f p.d₁ * diffusion G f (V 0) i,
    -f (2 * p.d * e.x) * V 0 i - V 1 i + f p.d₂ * diffusion G f (V 1) i,
    f p.r * (f p.s * V 0 i - V 2 i)]

private theorem affine_deriv [NontriviallyNormedField K] (a b : K) :
    HasDerivAt (fun t : K => a + t * b) b 0 := by
  simpa using ((hasDerivAt_id (0 : K)).mul_const b).const_add a

private theorem diffusion_deriv [NontriviallyNormedField K] (G : Network n) (f : ℝ →+* K)
    (a : K) (v : Fin n → K) (i : Fin n) :
    HasDerivAt (fun t : K => diffusion G f (fun j => a + t * v j) i) (diffusion G f v i) 0 :=
  HasDerivAt.fun_sum fun j _ => ((affine_deriv a (v j)).sub (affine_deriv a (v i))).const_mul _

/-- Differentiating the nonlinear network field at a scalar resting state in any current and
lag direction gives `variation`. The same polynomial calculation over the reals and over the
complex numbers provides the real first variation and its complex extension. -/
theorem field_first_variation [NontriviallyNormedField K] (G : Network n) (p : Parameters)
    (e : Rest p) (f : ℝ →+* K) (V : Fin 3 → Fin n → K) (lag : Fin n → K) (i : Fin n) :
    HasDerivAt (fun h : K => field G p f
      (fun k j => f (![e.x, e.y, e.z] k) + h * V k j) (fun j => f e.z + h * lag j) i)
      (variation G p e f V lag i) 0 := by
  have h₂ : f 2 = 2 := map_natCast f 2
  have h₃ : f 3 = 3 := map_natCast f 3
  have hx := affine_deriv (f e.x) (V 0 i)
  have hy := affine_deriv (f e.y) (V 1 i)
  have hz := affine_deriv (f e.z) (V 2 i)
  have hl := affine_deriv (f e.z) (lag i)
  apply hasDerivAt_pi.mpr
  intro k
  fin_cases k
  · have h := (hy.sub ((hx.pow 3).const_mul (f p.a))).add ((hx.pow 2).const_mul (f p.b))
    convert ((h.add_const (f p.current)).sub hl).add
      ((diffusion_deriv G f (f e.x) (V 0) i).const_mul (f p.d₁)) using 1
    · funext t; rfl
    · norm_num [variation, *]
      ring
  · convert ((((hx.pow 2).const_mul (f p.d)).const_sub (f p.c)).sub hy).add
      ((diffusion_deriv G f (f e.y) (V 1) i).const_mul (f p.d₂)) using 1
    · funext t; rfl
    · norm_num [variation, *]
      ring
  · convert (((hx.sub_const (f p.reference)).const_mul (f p.s)).sub hz).const_mul (f p.r)
      using 1 <;> rfl

/-- The Fréchet derivative of the real network field at a homogeneous rest, applied to joint
current and delayed directions, is the stated first variation at each vertex. -/
theorem field_fderiv (G : Network n) (p : Parameters) (e : Rest p) (i : Fin n)
    (V : Fin 3 → Fin n → ℝ) (lag : Fin n → ℝ) :
    let F := fun q : (Fin 3 → Fin n → ℝ) × (Fin n → ℝ) => field G p (RingHom.id ℝ) q.1 q.2 i
    let q₀ := (fun (j : Fin 3) (_ : Fin n) => ![e.x, e.y, e.z] j, fun _ : Fin n => e.z)
    fderiv ℝ F q₀ (V, lag) = variation G p e (RingHom.id ℝ) V lag i := by
  dsimp only
  let F := fun q : (Fin 3 → Fin n → ℝ) × (Fin n → ℝ) => field G p (RingHom.id ℝ) q.1 q.2 i
  have hd : Differentiable ℝ F := by
    apply differentiable_pi.mpr
    intro j
    fin_cases j <;> dsimp [F, field, diffusion] <;> fun_prop
  exact ((hd _).hasFDerivAt.hasLineDerivAt (V, lag)).unique (field_first_variation G p e _ V lag i)

/-- The real first variation embeds in the complex one, with the same network weights,
resting state and current and delayed perturbations. -/
theorem variation_ofReal (G : Network n) (p : Parameters) (e : Rest p)
    (V : Fin 3 → Fin n → ℝ) (lag : Fin n → ℝ) (i : Fin n) (k : Fin 3) :
    ((variation G p e (RingHom.id ℝ) V lag i k : ℝ) : ℂ) =
      variation G p e Complex.ofRealHom (fun j l => (V j l : ℂ)) (fun l => (lag l : ℂ)) i k := by
  fin_cases k <;> simp [variation, diffusion, Complex.ofReal_sum]

/-- An actual real eigenpair of the signed difference Laplacian, including a nonzero spatial
profile; a proposed growth band alone does not provide such a pair. -/
structure SpatialMode (G : Network n) where
  eigenvalue : ℝ
  profile : Fin n → ℝ
  ne_zero : profile ≠ 0
  eigen : ∀ i, diffusion G (RingHom.id ℝ) profile i = eigenvalue * profile i

/-- A separated complex perturbation at real time `t`, with growth exponent `z`, spatial
profile `m.profile` and three-component amplitude `b`. -/
@[expose] noncomputable def wave {G : Network n} (m : SpatialMode G) (z : ℂ) (b : Fin 3 → ℂ)
    (t : ℝ) (k : Fin 3) (i : Fin n) : ℂ := Complex.exp (z * t) * b k * m.profile i

private theorem wave_deriv {G : Network n} (m : SpatialMode G) (z : ℂ) (b : Fin 3 → ℂ)
    (t : ℝ) (k : Fin 3) (i : Fin n) :
    HasDerivAt (fun t => wave m z b t k i) (z * wave m z b t k i) t := by
  have h := ((Complex.hasDerivAt_exp (z * (t : ℂ))).comp (t : ℂ)
    ((hasDerivAt_id (t : ℂ)).const_mul z)).comp_ofReal
  convert (h.mul_const (b k)).mul_const (m.profile i : ℂ) using 1
  · funext q; rfl
  · dsimp [wave]; ring

private theorem diffusion_profile {G : Network n} (m : SpatialMode G) (v : ℂ) (i : Fin n) :
    diffusion G Complex.ofRealHom (fun j => v * m.profile j) i =
      v * (m.eigenvalue * m.profile i : ℝ) := by
  rw [← m.eigen]
  simp only [diffusion, RingHom.id_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_sub, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (G.weight i j : ℂ) * _ = _
  ring

/-- A nonzero amplitude on a nonzero spatial eigenfunction gives a perturbation nonzero
already at time zero, independent of its exponent. -/
theorem wave_ne_zero {G : Network n} (m : SpatialMode G) (z : ℂ) {b : Fin 3 → ℂ} (hb : b ≠ 0) :
    wave m z b 0 ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp m.ne_zero
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hb
  intro h
  have heq := congrFun (congrFun h k) i
  change wave m z b 0 k i = 0 at heq
  change m.profile i ≠ 0 at hi
  change b k ≠ 0 at hk
  simp [wave, hk, hi] at heq

/-- Voltage diagonal shift evaluated at a real parameter `Λ`, including the derivative of the
cubic reaction at the scalar rest. It is a modal shift when `Λ` is the signed Laplacian
eigenvalue of a nonzero graph eigenfunction. -/
@[expose] noncomputable def voltageShift (p : Parameters) (e : Rest p) (Λ : ℝ) : ℝ :=
  3 * p.a * e.x ^ 2 - 2 * p.b * e.x - p.d₁ * Λ

/-- Recovery diagonal shift evaluated at a real parameter `Λ` for recovery diffusion `d₂`.
It is a modal shift when `Λ` is the signed Laplacian eigenvalue of a nonzero graph eigenfunction. -/
@[expose] noncomputable def recoveryShift (p : Parameters) (Λ : ℝ) : ℝ := 1 - p.d₂ * Λ

/-- Modal characteristic matrix for a nonnegative delay in slow feedback. Its argument `Λ`
represents a spatial eigenvalue only when accompanied by a spatial mode of the network. -/
@[expose] noncomputable def characteristic (p : Parameters) (e : Rest p) (Λ : ℝ) (τ : ℝ≥0)
    (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![z + voltageShift p e Λ, -1, Complex.exp (-z * τ);
     (2 * p.d * e.x : ℝ), z + recoveryShift p Λ, 0;
     -(p.r * p.s : ℝ), 0, z + p.r]

/-- The real-time delay differential equations for the complex first variation at `e`,
with `U (t - τ) 2` supplying the delayed slow perturbation. -/
@[expose] def SolvesVariation (G : Network n) (p : Parameters) (e : Rest p) (τ : ℝ≥0)
    (U : ℝ → Fin 3 → Fin n → ℂ) : Prop := ∀ t i k,
  HasDerivAt (fun q => U q k i) (variation G p e Complex.ofRealHom (U t) (U (t - τ) 2) i k) t

private theorem wave_residual {G : Network n} (m : SpatialMode G) (p : Parameters) (e : Rest p)
    (τ : ℝ≥0) (z : ℂ) (b : Fin 3 → ℂ) (t : ℝ) (i : Fin n) (k : Fin 3) :
    z * wave m z b t k i - variation G p e Complex.ofRealHom (wave m z b t)
        (wave m z b (t - τ) 2) i k =
      Complex.exp (z * t) * m.profile i * ((characteristic p e m.eigenvalue τ z) *ᵥ b) k := by
  have hd (j : Fin 3) : diffusion G Complex.ofRealHom (wave m z b t j) i =
      Complex.exp (z * t) * b j * (m.eigenvalue * m.profile i : ℝ) :=
    diffusion_profile m (Complex.exp (z * t) * b j) i
  have ht : Complex.exp (z * ((t : ℂ) - (τ : ℝ))) =
      Complex.exp (z * t) * Complex.exp (-(z * τ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hf (x : ℝ) : Complex.ofRealHom x = (x : ℂ) := rfl
  fin_cases k <;>
    simp [variation, wave, hd, ht, characteristic, voltageShift, recoveryShift, mulVec, dotProduct,
      Fin.sum_univ_three, hf] <;> ring

/-- For any actual nonzero spatial eigenfunction at a homogeneous rest, the separated wave
satisfies the delayed first variation exactly when its amplitude is in the modal matrix kernel. -/
theorem wave_solves_iff {G : Network n} (m : SpatialMode G) (p : Parameters) (e : Rest p)
    (τ : ℝ≥0) (z : ℂ) (b : Fin 3 → ℂ) :
    SolvesVariation G p e τ (wave m z b) ↔ characteristic p e m.eigenvalue τ z *ᵥ b = 0 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp m.ne_zero
    change m.profile i ≠ 0 at hi
    funext k
    have he := (wave_deriv m z b 0 k i).unique (h 0 i k)
    have hr := wave_residual m p e τ z b 0 i k
    simpa [he, hi] using hr.symm
  · intro h t i k
    have hr := wave_residual m p e τ z b t i k
    rw [h] at hr
    have he := sub_eq_zero.mp (by simpa only [Pi.zero_apply, mul_zero] using hr)
    rw [← he]
    exact wave_deriv m z b t k i

/-- A growth exponent has a nonzero separated amplitude solving the network first variation
about the scalar rest on this actual spatial mode, at the specified nonnegative delay. -/
@[expose] def IsExponent {G : Network n} (m : SpatialMode G) (p : Parameters) (e : Rest p)
    (τ : ℝ≥0) (z : ℂ) : Prop :=
  ∃ b : Fin 3 → ℂ, b ≠ 0 ∧ SolvesVariation G p e τ (wave m z b)

private theorem nonzero_kernel_iff (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (∃ b, b ≠ 0 ∧ M *ᵥ b = 0) ↔ M.det = 0 := by
  classical
  have hinj : Function.Injective M.mulVec ↔ M.det ≠ 0 := by
    rw [Matrix.mulVec_injective_iff_isUnit, M.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  constructor
  · rintro ⟨b, hb, hz⟩
    by_contra h
    exact hb (hinj.mpr h (hz.trans M.mulVec_zero.symm))
  · intro h
    by_contra! hall
    apply (hinj.mp ?_) h
    intro a b hab
    apply sub_eq_zero.mp
    by_contra hne
    exact hall (a - b) hne (by rw [Matrix.mulVec_sub, hab, sub_self])

/-- For a scalar rest on an actual nonzero graph eigenfunction, at any nonnegative delay,
a nonzero exponential amplitude exists exactly at the zeros of the delayed modal determinant. -/
theorem isExponent_iff {G : Network n} (m : SpatialMode G) (p : Parameters) (e : Rest p)
    (τ : ℝ≥0) (z : ℂ) :
    IsExponent m p e τ z ↔
      (z + voltageShift p e m.eigenvalue) * (z + recoveryShift p m.eigenvalue) * (z + p.r) +
        (2 * p.d * e.x : ℝ) * (z + p.r) +
        (p.r * p.s : ℝ) * (z + recoveryShift p m.eigenvalue) * Complex.exp (-z * τ) = 0 := by
  simp only [IsExponent, wave_solves_iff, nonzero_kernel_iff]
  rw [Matrix.det_fin_three]
  apply eq_iff_eq_cancel_right.mpr
  simp [characteristic]
  ring

/-- Quadratic, linear and constant coefficients evaluated at a real parameter `Λ`, with `u`
and `w` the voltage and recovery shifts at that parameter. These are the coefficients of the
zero-delay modal cubic when `Λ` is the signed Laplacian eigenvalue of a nonzero graph
eigenfunction. -/
@[expose] noncomputable def coefficients (p : Parameters) (e : Rest p) (Λ : ℝ) : ℝ × ℝ × ℝ :=
  let u := voltageShift p e Λ
  let w := recoveryShift p Λ
  (u + w + p.r, u * w + p.r * (u + w) + 2 * p.d * e.x + p.r * p.s,
    p.r * (u * w + 2 * p.d * e.x) + p.r * p.s * w)

/-- On an actual nonzero spatial eigenfunction about the scalar rest, the nonzero-amplitude
exponents at zero delay are exactly the roots of the explicit monic cubic. -/
theorem isExponent_zero_iff {G : Network n} (m : SpatialMode G) (p : Parameters) (e : Rest p)
    (z : ℂ) : IsExponent m p e 0 z ↔ let (A, B, C) := coefficients p e m.eigenvalue
      z ^ 3 + (A : ℂ) * z ^ 2 + (B : ℂ) * z + (C : ℂ) = 0 := by
  rw [isExponent_iff]
  dsimp [coefficients]
  push_cast
  simp only [mul_zero, Complex.exp_zero, mul_one]
  apply eq_iff_eq_cancel_right.mpr
  ring

/-- At a homogeneous equilibrium on a nonzero spatial eigenfunction, let `A`, `B`, `C` be
the quadratic, linear and constant coefficients of its zero-delay monic cubic. All exponents of
this mode have negative real part exactly when `A > 0`, `C > 0` and `A * B > C`. -/
theorem strict_spectrum_iff {G : Network n} (m : SpatialMode G) (p : Parameters) (e : Rest p) :
    (∀ z : ℂ, IsExponent m p e 0 z → z.re < 0) ↔
      let (A, B, C) := coefficients p e m.eigenvalue
      0 < A ∧ 0 < C ∧ C < A * B := by
  simp only [isExponent_zero_iff]
  exact MetaMathlibExt.routhHurwitzCubic_iff _ _ _

/-- A negative constant coefficient at a genuine spatial mode of a homogeneous rest yields a
strictly positive real growth exponent at zero delay. This concerns the first variation only. -/
theorem exists_positive_exponent {G : Network n} (m : SpatialMode G) (p : Parameters) (e : Rest p)
    (hC : (coefficients p e m.eigenvalue).2.2 < 0) :
    ∃ x : ℝ, 0 < x ∧ IsExponent m p e 0 (x : ℂ) := by
  let A := (coefficients p e m.eigenvalue).1
  let B := (coefficients p e m.eigenvalue).2.1
  let C := (coefficients p e m.eigenvalue).2.2
  let f := fun x : ℝ => ((x + A) * x + B) * x + C
  let T := 1 + |A| + |B| + |C|
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hA : 1 ≤ T + A := by dsimp [T]; linarith [neg_abs_le A, abs_nonneg B, abs_nonneg C]
  have hB : 1 ≤ (T + A) * T + B := by
    have h := mul_le_mul_of_nonneg_right hA hT
    dsimp [T] at h ⊢
    linarith [neg_abs_le B, abs_nonneg A, abs_nonneg C]
  have hT' : 0 < f T := by
    have h := mul_le_mul_of_nonneg_right hB hT
    dsimp [f, T] at h ⊢
    linarith [neg_abs_le C, abs_nonneg A, abs_nonneg B]
  have h₀ : f 0 < 0 := by simpa [f, C] using hC
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo hT (f := f) (by fun_prop) ⟨h₀, hT'⟩
  refine ⟨x, hx.1, (isExponent_zero_iff m p e _).mpr ?_⟩
  change (x : ℂ) ^ 3 + (A : ℂ) * x ^ 2 + (B : ℂ) * x + (C : ℂ) = 0
  exact_mod_cast (show x ^ 3 + A * x ^ 2 + B * x + C = 0 by linear_combination he)

namespace UnitEdge

/-- Two neurons joined by a single symmetric edge of unit weight, with no self-coupling. -/
@[expose] noncomputable def network : Network 2 where
  weight := !![0, 1; 1, 0]
  symmetric := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  nonneg := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  two_le := le_rfl

/-- The two-neuron unit-edge example uses reaction parameters `(a,b,c,d,I,r,s,xr) =
(1,7/4,1,1,-3/4,1,1/4,1)` and ordinary diffusion strengths `(d₁,d₂) = (1/100,5)`. -/
@[expose] noncomputable def params : Parameters :=
  ⟨1, 7/4, 1, 1, -3/4, 1, 1/4, 1, 1/100, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The homogeneous resting state `(1,0,0)` for the two-neuron example parameters. -/
@[expose] noncomputable def rest : Rest params :=
  ⟨1, 0, 0, by norm_num [params], by norm_num [params], by norm_num [params]⟩

/-- The spatially constant eigenfunction of the two-neuron unit edge has eigenvalue zero. -/
@[expose] noncomputable def homogeneous : SpatialMode network where
  eigenvalue := 0
  profile := fun _ => 1
  ne_zero := by intro h; simpa using congrFun h 0
  eigen := by simp [diffusion]

/-- The alternating spatial eigenfunction of the two-neuron unit edge has eigenvalue `-2`. -/
@[expose] noncomputable def alternating : SpatialMode network where
  eigenvalue := -2
  profile := ![1, -1]
  ne_zero := by intro h; simpa using congrFun h 0
  eigen := by intro i; fin_cases i <;> norm_num [diffusion, network, Fin.sum_univ_two]

/-- On the two-neuron unit edge, take `(a,b,c,d,I,r,s,xr) = (1,7/4,1,1,-3/4,1,1/4,1)`,
`(d₁,d₂) = (1/100,5)`, the homogeneous rest `(1,0,0)` and zero delay. All homogeneous exponents
have negative real part, whereas the alternating mode has constant coefficient `-53/100` and a
strictly positive real exponent. -/
theorem spectral_contrast :
    (∀ z : ℂ, IsExponent homogeneous params rest 0 z → z.re < 0) ∧
    (coefficients params rest alternating.eigenvalue).2.2 = -53/100 ∧
    ∃ x : ℝ, 0 < x ∧ IsExponent alternating params rest 0 (x : ℂ) := by
  have hc : (coefficients params rest alternating.eigenvalue).2.2 = -53/100 := by
    norm_num [coefficients, voltageShift, recoveryShift, params, rest, alternating]
  refine ⟨(strict_spectrum_iff _ _ _).mpr ?_, hc, exists_positive_exponent _ _ _ ?_⟩
  · norm_num [coefficients, voltageShift, recoveryShift, params, rest, homogeneous]
  · rw [hc]; norm_num

end UnitEdge

end

end Domains.Biology.Neuroscience.HindmarshRoseModes
