/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace


/-!
# Nonlocal multi-species advection–diffusion instability

Periodic lifts use Euclidean coordinates and ordinary Lebesgue measure on a rectangular box.
The kernel is periodic, even, nonnegative, integrable on that box, and has integral one.
The theorem gives the homogeneous steady state, its classical linearization, the signed-frequency
dispersion relation, and the spectral and two-species instability criteria.

## Definitions

* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.Space`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.periodBox`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.IsPeriodic`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.torusVolume`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.homogeneousDensity`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.waveVector`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.character`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.torusConvolution`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.kernelFourierCoeff`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.nonlinearRHS`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.linearizedRHS`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.IsLinearizedSolution`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.fourierMode`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.IsLinearlyUnstable`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.modalMatrix`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.twoSpeciesDiscriminant`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.twoSpeciesRoots`.

## Main results

* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.linear_instability_iff` proves the complete dispersion and instability statement.

## Private proof helpers

* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.periodBox_volume`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.periodBox_real_volume`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.homogeneous_pos_mass`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.periodBox_compact`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.nonlinear_const`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.waveVector_neg`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.waveVector_sq_pos`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.character_neg`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.fourierMode_conjugate`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.character_add`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.kernelFourierCoeff_conjugate`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.twoSpeciesDiscriminant_nonneg`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.twoSpeciesRoots_real`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.modalMatrix_symm`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.character_lattice`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.character_periodic_iff`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.modalMatrix_eigenvalue_real`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.torusConvolution_contDiff`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.character_neg_argument`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.kernelFourierCoeff_even`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.kernelFourierCoeff_real`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.instability_sign_representatives`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.torusConvolution_character`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.norm_fourierMode_origin`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.fourierMode_growth_iff`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.phaseMap`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.phaseMap_apply`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.character_contDiff`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.character_fderiv`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.character_second_fderiv`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.character_laplacian`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.scalar_character_laplacian`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.linearized_fourier`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.fourierMode_time_derivative`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.fourierMode_solution_iff`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.instability_of_dispersion`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.character_integral_zero`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.fourierMode_mean_zero`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.twoSpecies_eigenvalues`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.unit_twoSpeciesRoots`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.unit_instability_iff`.
* `WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted.nonlinear_linearization`.

## Reference

V. Giunta, T. Hillen, M. A. Lewis and J. R. Potts, "Detecting minimum energy states and
multi-stability in nonlocal advection–diffusion models for interacting species", Journal of
Mathematical Biology (2022), equations (1) and (4)–(14), https://doi.org/10.1007/s00285-022-01824-1.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted

open MeasureTheory Matrix Filter
open scoped Topology

/-- Euclidean coordinates for periodic lifts of functions on a rectangular flat torus. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- For side lengths $L = (L_1, \ldots, L_n)$ in dimension $n$, the closed box
$[0, L_1] \times \cdots \times [0, L_n]$ in $\mathbb{R}^n$: the points $x$ with $0 \le x_h \le L_h$
for every coordinate $h$. -/
def periodBox {n : ℕ} (L : Fin n → ℝ) : Set (Space n) :=
  {x | ∀ h, 0 ≤ x h ∧ x h ≤ L h}

/-- Periodicity under the full rectangular lattice of translations. -/
def IsPeriodic {n : ℕ} {α : Type*} (L : Fin n → ℝ) (f : Space n → α) : Prop :=
  ∀ (x : Space n) (z : Fin n → ℤ),
    f (x + WithLp.toLp 2 (fun h => L h * (z h : ℝ))) = f x

/-- The unnormalized spatial volume of the torus. -/
def torusVolume {n : ℕ} (L : Fin n → ℝ) : ℝ := ∏ h, L h

/-- The homogeneous densities corresponding to the species masses. -/
def homogeneousDensity {n N : ℕ} (L : Fin n → ℝ) (p : Fin N → ℝ) : Fin N → ℝ :=
  fun i => p i / torusVolume L

/-- The admissible wave vector indexed by a signed integer vector. -/
def waveVector {n : ℕ} (L : Fin n → ℝ) (q : Fin n → ℤ) : Space n :=
  WithLp.toLp 2 (fun h => 2 * Real.pi * (q h : ℝ) / L h)

/-- The spatial complex exponential with wave vector `κ`. -/
def character {n : ℕ} (κ x : Space n) : ℂ :=
  Complex.exp (Complex.I * ((∑ h, κ h * x h : ℝ) : ℂ))

/-- Periodic convolution, using Lebesgue measure on one box, without dividing by its volume. -/
def torusConvolution {n : ℕ} (L : Fin n → ℝ) (K : Space n → ℝ)
    (f : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ y in periodBox L, (K y : ℂ) * f (x - y)

/-- The kernel's Fourier coefficient in the unnormalized spatial convention. -/
def kernelFourierCoeff {n : ℕ} (L : Fin n → ℝ) (K : Space n → ℝ)
    (q : Fin n → ℤ) : ℂ :=
  ∫ x in periodBox L, (K x : ℂ) * character (-waveVector L q) x

/-- The complexification of the nonlinear diffusion and nonlocal advection right-hand side. -/
def nonlinearRHS {n N : ℕ} (L : Fin n → ℝ) (K : Space n → ℝ)
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ)
    (u : Space n → Fin N → ℂ) (x : Space n) (i : Fin N) : ℂ :=
  (D i : ℂ) * Laplacian.laplacian (fun y => u y i) x +
    ∑ h, fderiv ℝ
      (fun y => u y i * ∑ j, (γ i j : ℂ) *
        fderiv ℝ (torusConvolution L K (fun z => u z j)) y
          (EuclideanSpace.single h 1)) x (EuclideanSpace.single h 1)

/-- For $N$ species with diffusion rates $D_i$, interaction coefficients $\gamma_{ij}$, a kernel $K$
and constant densities $\rho = (\rho_1, \ldots, \rho_N)$, the map sending complex-valued
$v = (v_1, \ldots, v_N)$ to $D_i \Delta v_i + \rho_i \sum_j \gamma_{ij} \Delta (K * v_j)$ in each
component $i$, where $K * v_j$ is the convolution over the period box
$[0, L_1] \times \cdots \times [0, L_n]$ with side lengths $L = (L_1, \ldots, L_n)$. -/
def linearizedRHS {n N : ℕ} (L : Fin n → ℝ) (K : Space n → ℝ)
    (D ρ : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ)
    (v : Space n → Fin N → ℂ) (x : Space n) (i : Fin N) : ℂ :=
  (D i : ℂ) * Laplacian.laplacian (fun y => v y i) x +
    ∑ j, (ρ i * γ i j : ℝ) *
      Laplacian.laplacian (torusConvolution L K (fun y => v y j)) x

/-- For $N$ species with diffusion rates $D_i$, constant densities $\rho_i$, interaction
coefficients $\gamma_{ij}$, a kernel $K$ and side lengths $L_1, \ldots, L_n$: a function
$v(t, x) = (v_1, \ldots, v_N)$, defined for every real time $t$ (negative times included), such that
for each $t$ every $v_i(t, \cdot)$ is $C^2$ and periodic for the lattice
$L_1\mathbb{Z} \times \cdots \times L_n\mathbb{Z}$, and $\partial_t v_i(t, x) = D_i \Delta v_i(t,
x) + \rho_i \sum_j \gamma_{ij} \Delta (K * v_j(t, \cdot))(x)$ for every $t$, $x$ and $i$. -/
def IsLinearizedSolution {n N : ℕ} (L : Fin n → ℝ) (K : Space n → ℝ)
    (D ρ : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ)
    (v : ℝ → Space n → Fin N → ℂ) : Prop :=
  ∀ t, IsPeriodic L (v t) ∧ (∀ i, ContDiff ℝ 2 (fun x => v t x i)) ∧
    ∀ x i, HasDerivAt (fun s => v s x i) (linearizedRHS L K D ρ γ (v t) x i) t

/-- A complex Fourier perturbation with temporal growth rate `σ` and species amplitude `w`. -/
def fourierMode {n N : ℕ} (L : Fin n → ℝ) (q : Fin n → ℤ)
    (σ : ℂ) (w : Fin N → ℂ) (t : ℝ) (x : Space n) : Fin N → ℂ :=
  fun i => w i * Complex.exp (σ * (t : ℂ)) * character (waveVector L q) x

/-- Linear modal instability: a Fourier perturbation with `q ≠ 0` and `w ≠ 0` solves
the linearized PDE for every real time, and its species-vector norm at the spatial origin
tends to infinity as time tends to infinity. -/
def IsLinearlyUnstable {n N : ℕ} (L : Fin n → ℝ) (K : Space n → ℝ)
    (D ρ : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ (q : Fin n → ℤ) (σ : ℂ) (w : Fin N → ℂ), q ≠ 0 ∧ w ≠ 0 ∧
    IsLinearizedSolution L K D ρ γ (fourierMode L q σ w) ∧
    Tendsto (fun t => ‖fourierMode L q σ w t 0‖) atTop atTop

/-- For $N$ species with diffusion rates $D_i$, constant densities $\rho_i$, interaction
coefficients $\gamma_{ij}$, a kernel $K$ and an integer frequency vector $q$, the real $N \times N$
matrix with entries $-D_i \delta_{ij} - \gamma_{ij} \rho_i \operatorname{Re} \hat K(q)$, where
$\hat K(q)$ is the kernel's Fourier coefficient at the wave vector $\kappa(q)$; only its real part
enters. -/
def modalMatrix {n N : ℕ} (L : Fin n → ℝ) (K : Space n → ℝ)
    (D ρ : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ)
    (q : Fin n → ℤ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => (if i = j then -D i else 0) - γ i j * ρ i * (kernelFourierCoeff L K q).re

/-- For two species with diffusion rates $D_0, D_1$, densities $\rho_0, \rho_1$ and
interaction matrix $\gamma$, the discriminant quadratic
$\Delta(k) = \big((\gamma_{00}\rho_0 - \gamma_{11}\rho_1)^2 +
4\gamma_{01}\gamma_{10}\rho_0\rho_1\big) k^2 +
2(D_0 - D_1)(\gamma_{00}\rho_0 - \gamma_{11}\rho_1) k + (D_0 - D_1)^2$ in $k$;
unequal diffusion rates and asymmetric interactions are allowed. -/
def twoSpeciesDiscriminant (D ρ : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (k : ℝ) : ℝ :=
  ((γ 0 0 * ρ 0 - γ 1 1 * ρ 1) ^ 2 + 4 * γ 0 1 * γ 1 0 * ρ 0 * ρ 1) * k ^ 2 +
    2 * (D 0 - D 1) * (γ 0 0 * ρ 0 - γ 1 1 * ρ 1) * k + (D 0 - D 1) ^ 2

/-- For two species with diffusion rates $D_0, D_1$, densities $\rho_0, \rho_1$, interaction matrix
$\gamma$ and a real number $k$, the two complex numbers $\lambda_\pm(k) = \tfrac12\big(-
(\gamma_{00}\rho_0 + \gamma_{11}\rho_1) k - (D_0 + D_1)\big) \pm \tfrac12 \sqrt{\Delta(k)}$ (index
$0$ takes $+$, index $1$ takes $-$), where $\Delta(k)$ is the two-species discriminant and
$\sqrt{\cdot}$ is the principal complex square root, so a negative $\Delta(k)$ is allowed. -/
def twoSpeciesRoots (D ρ : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (k : ℝ) : Fin 2 → ℂ :=
  fun a => (-(γ 0 0 * ρ 0 + γ 1 1 * ρ 1) * k - (D 0 + D 1) : ℝ) / 2 +
    (if a = 0 then 1 else -1) * Complex.sqrt (twoSpeciesDiscriminant D ρ γ k : ℂ) / 2



private theorem periodBox_volume {n : ℕ} (L : Fin n → ℝ) :
    volume (periodBox L) = ∏ h, ENNReal.ofReal (L h) := by
  have h := (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    ((measurableSet_Icc : MeasurableSet (Set.Icc (0 : Fin n → ℝ) L)).nullMeasurableSet)
  have hs : WithLp.ofLp ⁻¹' Set.Icc (0 : Fin n → ℝ) L = periodBox L := by
    ext x
    simp [periodBox, Set.mem_Icc, Pi.le_def, forall_and]
  rw [hs] at h
  rw [h, Real.volume_Icc_pi]
  simp

private theorem periodBox_real_volume {n : ℕ} (L : Fin n → ℝ)
    (hL : ∀ h, 0 < L h) : volume.real (periodBox L) = torusVolume L := by
  simp [Measure.real, periodBox_volume, ENNReal.toReal_prod,
    ENNReal.toReal_ofReal (le_of_lt (hL _)), torusVolume]

private theorem homogeneous_pos_mass {n N : ℕ} (L : Fin n → ℝ)
    (hL : ∀ h, 0 < L h) (p : Fin N → ℝ) (hp : ∀ i, 0 < p i) :
    ∀ i, 0 < homogeneousDensity L p i ∧
      (∫ _x in periodBox L, homogeneousDensity L p i) = p i := by
  have hv : 0 < torusVolume L := Finset.prod_pos fun i _ => hL i
  intro i
  constructor
  · exact div_pos (hp i) hv
  · rw [setIntegral_const, smul_eq_mul, periodBox_real_volume L hL]
    exact mul_div_cancel₀ _ hv.ne'

private theorem periodBox_compact {n : ℕ} (L : Fin n → ℝ) :
    IsCompact (periodBox L) := by
  have h := (isCompact_Icc : IsCompact (Set.Icc (0 : Fin n → ℝ) L))
  convert h.image (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)) using 1
  ext x
  constructor
  · intro hx
    exact ⟨WithLp.ofLp x, ⟨fun i => (hx i).1, fun i => (hx i).2⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact fun i => ⟨hy.1 i, hy.2 i⟩

private theorem nonlinear_const {n N : ℕ} (L : Fin n → ℝ)
    (K : Space n → ℝ) (D ρ : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ)
    (x : Space n) (i : Fin N) :
    nonlinearRHS L K D γ (fun _ j => (ρ j : ℂ)) x i = 0 := by
  have hc (j : Fin N) : torusConvolution L K (fun _ => (ρ j : ℂ)) =
      fun _ => ∫ y in periodBox L, (K y : ℂ) * (ρ j : ℂ) := rfl
  simp [nonlinearRHS, hc]

private theorem waveVector_neg {n : ℕ} (L : Fin n → ℝ) (q : Fin n → ℤ) :
    waveVector L (-q) = -waveVector L q := by
  ext h
  simp [waveVector, neg_div]

private theorem waveVector_sq_pos {n : ℕ} (L : Fin n → ℝ)
    (hL : ∀ h, 0 < L h) (q : Fin n → ℤ) (hq : q ≠ 0) :
    0 < ∑ h, (waveVector L q h) ^ 2 := by
  obtain ⟨h, hh⟩ : ∃ h, q h ≠ 0 := by
    by_contra h
    apply hq
    ext i
    simpa using not_exists.mp h i
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  refine ⟨h, Finset.mem_univ h, sq_pos_of_ne_zero ?_⟩
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    (Int.cast_ne_zero.mpr hh)) (hL h).ne'

private theorem character_neg {n : ℕ} (κ x : Space n) :
    character (-κ) x = star (character κ x) := by
  change character (-κ) x = (starRingEnd ℂ) (character κ x)
  rw [character, character, ← Complex.exp_conj]
  congr 1
  simp

private theorem fourierMode_conjugate {n N : ℕ} (L : Fin n → ℝ)
    (q : Fin n → ℤ) (σ : ℂ) (w : Fin N → ℂ) (t : ℝ) (x : Space n) (i : Fin N) :
    fourierMode L (-q) (star σ) (fun j => star (w j)) t x i =
      star (fourierMode L q σ w t x i) := by
  simp only [fourierMode, waveVector_neg, character_neg, star_mul]
  have h : Complex.exp (star σ * (t : ℂ)) = star (Complex.exp (σ * (t : ℂ))) := by
    change Complex.exp (star σ * (t : ℂ)) = (starRingEnd ℂ) (Complex.exp (σ * (t : ℂ)))
    rw [← Complex.exp_conj]
    simp
  rw [h]
  ring

private theorem character_add {n : ℕ} (κ x y : Space n) :
    character κ (x + y) = character κ x * character κ y := by
  simp [character, mul_add, Finset.sum_add_distrib, Complex.exp_add]

private theorem kernelFourierCoeff_conjugate {n : ℕ} (L : Fin n → ℝ)
    (K : Space n → ℝ) (q : Fin n → ℤ) :
    kernelFourierCoeff L K (-q) = star (kernelFourierCoeff L K q) := by
  simp only [kernelFourierCoeff, waveVector_neg, neg_neg]
  change _ = (starRingEnd ℂ) (∫ x in periodBox L,
    (K x : ℂ) * character (-waveVector L q) x)
  rw [← integral_conj]
  congr 1
  ext x
  have hc : character (waveVector L q) x =
      (starRingEnd ℂ) (character (-waveVector L q) x) := by
    simpa only [neg_neg, starRingEnd_apply] using character_neg (-waveVector L q) x
  simp only [map_mul, Complex.conj_ofReal]
  rw [hc]

private theorem twoSpeciesDiscriminant_nonneg (D ρ : Fin 2 → ℝ)
    (hρ : ∀ i, 0 < ρ i) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (hγ : γ 0 1 = γ 1 0) (k : ℝ) : 0 ≤ twoSpeciesDiscriminant D ρ γ k := by
  have h : twoSpeciesDiscriminant D ρ γ k =
      ((D 0 - D 1) + (γ 0 0 * ρ 0 - γ 1 1 * ρ 1) * k) ^ 2 +
        4 * (γ 0 1 * k) ^ 2 * ρ 0 * ρ 1 := by
    rw [twoSpeciesDiscriminant, ← hγ]
    ring
  rw [h]
  exact add_nonneg (sq_nonneg _) (mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hρ 0).le) (hρ 1).le)

open ComplexOrder in
private theorem twoSpeciesRoots_real (D ρ : Fin 2 → ℝ)
    (hρ : ∀ i, 0 < ρ i) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (hγ : γ 0 1 = γ 1 0) (k : ℝ) (a : Fin 2) :
    (twoSpeciesRoots D ρ γ k a).im = 0 := by
  have h : (0 : ℂ) ≤ (twoSpeciesDiscriminant D ρ γ k : ℂ) :=
    RCLike.ofReal_nonneg.mpr (twoSpeciesDiscriminant_nonneg D ρ hρ γ hγ k)
  simp [twoSpeciesRoots, Complex.sqrt_of_nonneg h]; split <;> simp

private theorem modalMatrix_symm {n N : ℕ} (L : Fin n → ℝ)
    (K : Space n → ℝ) (D ρ : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ)
    (hγ : γ.IsSymm) (hρ : ∀ i j, ρ i = ρ j) (q : Fin n → ℤ) :
    (modalMatrix L K D ρ γ q).IsSymm := by
  ext i j
  change (if j = i then -D j else 0) - γ j i * ρ j * _ =
    (if i = j then -D i else 0) - γ i j * ρ i * _
  rw [hγ.apply i j, hρ j i]
  by_cases h : i = j
  · subst j
    rfl
  · simp [h, Ne.symm h]

private theorem character_lattice {n : ℕ} (L : Fin n → ℝ)
    (hL : ∀ h, 0 < L h) (q z : Fin n → ℤ) :
    character (waveVector L q) (WithLp.toLp 2 (fun h => L h * (z h : ℝ))) = 1 := by
  have hs : (∑ h, waveVector L q h * (L h * (z h : ℝ))) =
      2 * Real.pi * ((∑ h, q h * z h : ℤ) : ℝ) := by
    simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    dsimp [waveVector]
    field_simp [(hL h).ne']
  change Complex.exp (Complex.I * ((∑ h,
    waveVector L q h * (L h * (z h : ℝ)) : ℝ) : ℂ)) = 1
  rw [hs]
  convert Complex.exp_int_mul_two_pi_mul_I (∑ h, q h * z h) using 1
  congr 1
  push_cast
  ring

private theorem character_periodic_iff {n : ℕ} (L : Fin n → ℝ)
    (hL : ∀ h, 0 < L h) (κ : Space n) :
    IsPeriodic L (character κ) ↔ ∃ q : Fin n → ℤ, κ = waveVector L q := by
  constructor
  · intro hp
    have hc (h : Fin n) : ∃ q : ℤ, κ h = 2 * Real.pi * (q : ℝ) / L h := by
      have he := hp 0 (Pi.single h 1)
      have hs : (∑ i, κ i * (L i * ((Pi.single h (1 : ℤ) : Fin n → ℤ) i : ℝ))) = κ h * L h := by
        simp [Pi.single_apply]
      simp only [zero_add, character] at he
      change Complex.exp (Complex.I * ((∑ i,
        κ i * (L i * ((Pi.single h (1 : ℤ) : Fin n → ℤ) i : ℝ)) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((∑ i, κ i * (0 : Space n) i : ℝ) : ℂ)) at he
      rw [hs] at he
      simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero,
        Complex.ofReal_zero, Complex.exp_zero] at he
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp he
      refine ⟨q, (eq_div_iff (hL h).ne').mpr ?_⟩
      have hi := congrArg Complex.im hq
      simpa [mul_comm, mul_left_comm, mul_assoc] using hi
    classical
    choose q hq using hc
    refine ⟨q, ?_⟩
    ext h
    exact hq h
  · rintro ⟨q, rfl⟩ x z
    rw [character_add, character_lattice L hL q z, mul_one]

private theorem modalMatrix_eigenvalue_real {n N : ℕ} (L : Fin n → ℝ)
    (K : Space n → ℝ) (D ρ : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ)
    (hγ : γ.IsSymm) (hρ : ∀ i j, ρ i = ρ j) (q : Fin n → ℤ) (μ : ℂ)
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((modalMatrix L K D ρ γ q).map Complex.ofReal)) μ) : μ.im = 0 := by
  have hm : ((modalMatrix L K D ρ γ q).map Complex.ofReal).IsHermitian :=
    (Matrix.isHermitian_map_iff (fun x => by simp) Complex.ofReal_injective).mpr
      (Matrix.isHermitian_iff_isSymm.mpr (modalMatrix_symm L K D ρ γ hγ hρ q))
  have hs : μ ∈ spectrum ℂ ((modalMatrix L K D ρ γ q).map Complex.ofReal) := by
    rw [← AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv (Pi.basisFun ℂ (Fin N)))]
    exact hμ.mem_spectrum
  rw [hm.spectrum_eq_image_range] at hs
  obtain ⟨r, _, hr⟩ := hs
  rw [← hr]
  simp

private theorem torusConvolution_contDiff {n : ℕ} (L : Fin n → ℝ)
    (K : Space n → ℝ) (hKnonneg : ∀ x, 0 ≤ K x)
    (hKint : IntegrableOn K (periodBox L)) (f : Space n → ℂ)
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (torusConvolution L K f) := by
  have hμ : (volume.withDensity (fun y => ENNReal.ofReal (K y))) (periodBox L) ≠ ⊤ := by
    rw [withDensity_apply _ (periodBox_compact L).measurableSet]
    exact hKint.lintegral_lt_top.ne
  have hd : ContDiff ℝ 2
      (fun x => ∫ y in periodBox L, f (x - y)
        ∂volume.withDensity (fun y => ENNReal.ofReal (K y))) :=
    ContDiff.parametric_integral (periodBox_compact L) Set.Subset.rfl hμ
      (hf.comp (contDiff_fst.sub contDiff_snd))
  convert hd using 1
  ext x
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀' (periodBox L)
    hKint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun y => ENNReal.ofReal_lt_top))]
  simp [torusConvolution, ENNReal.toReal_ofReal (hKnonneg _), Complex.real_smul]

private theorem character_neg_argument {n : ℕ} (κ x : Space n) :
    character κ (-x) = character (-κ) x := by
  simp [character, Finset.sum_neg_distrib]

private theorem kernelFourierCoeff_even {n : ℕ} (L : Fin n → ℝ)
    (hL : ∀ h, 0 < L h) (K : Space n → ℝ) (hKperiodic : IsPeriodic L K)
    (hKeven : ∀ x, K (-x) = K x) (q : Fin n → ℤ) :
    kernelFourierCoeff L K (-q) = kernelFourierCoeff L K q := by
  let ℓ : Space n := WithLp.toLp 2 L
  have hb : (fun x : Space n => ℓ - x) ⁻¹' periodBox L = periodBox L := by
    ext x
    change (∀ i, 0 ≤ L i - x i ∧ L i - x i ≤ L i) ↔
      (∀ i, 0 ≤ x i ∧ x i ≤ L i)
    constructor <;> intro h i <;> have hi := h i <;> constructor <;> linarith
  have hneg : MeasurePreserving (fun x : Space n => -x) volume volume :=
    (LinearIsometryEquiv.neg ℝ (E := Space n)).measurePreserving
  have hm := ((measurePreserving_add_left volume ℓ).comp hneg).restrict_preimage
    (periodBox_compact L).measurableSet
  change MeasurePreserving (fun x : Space n => ℓ - x)
    (volume.restrict ((fun x : Space n => ℓ - x) ⁻¹' periodBox L))
    (volume.restrict (periodBox L)) at hm
  rw [hb] at hm
  have hi := hm.integral_comp (MeasurableEquiv.subLeft ℓ).measurableEmbedding
    (fun x => (K x : ℂ) * character (waveVector L q) x)
  have hc : character (waveVector L q) ℓ = 1 := by
    simpa [ℓ] using character_lattice L hL q (fun _ => 1)
  have hk (x : Space n) : K (ℓ - x) = K x := by
    have hp := hKperiodic (-x) (fun _ => 1)
    have he : -x + WithLp.toLp 2 (fun h => L h * ((1 : ℤ) : ℝ)) = ℓ - x := by
      ext i
      simp [ℓ, sub_eq_add_neg, add_comm]
    rwa [he, hKeven] at hp
  have hcoef : kernelFourierCoeff L K (-q) =
      ∫ x in periodBox L, (K x : ℂ) * character (waveVector L q) x := by
    simp only [kernelFourierCoeff, waveVector_neg, neg_neg]
  rw [hcoef, ← hi]
  unfold kernelFourierCoeff
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [hk, sub_eq_add_neg, character_add, hc, one_mul, character_neg_argument]

private theorem kernelFourierCoeff_real {n : ℕ} (L : Fin n → ℝ)
    (hL : ∀ h, 0 < L h) (K : Space n → ℝ) (hKperiodic : IsPeriodic L K)
    (hKeven : ∀ x, K (-x) = K x) (q : Fin n → ℤ) :
    (kernelFourierCoeff L K q).im = 0 := by
  have he := kernelFourierCoeff_even L hL K hKperiodic hKeven q
  rw [kernelFourierCoeff_conjugate] at he
  have hi := congrArg Complex.im he
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

private theorem instability_sign_representatives {n N : ℕ} (L : Fin n → ℝ)
    (hL : ∀ h, 0 < L h) (K : Space n → ℝ) (hKperiodic : IsPeriodic L K)
    (hKeven : ∀ x, K (-x) = K x) (D ρ : Fin N → ℝ)
    (γ : Matrix (Fin N) (Fin N) ℝ)
    (hi : IsLinearlyUnstable L K D ρ γ ↔ ∃ (q : Fin n → ℤ) (μ : ℂ),
      q ≠ 0 ∧ 0 < μ.re ∧ Module.End.HasEigenvalue
        (Matrix.toLin' ((modalMatrix L K D ρ γ q).map Complex.ofReal)) μ)
    (R : Set (Fin n → ℤ)) (hR : ∀ q, q ≠ 0 → (q ∈ R ↔ -q ∉ R)) :
    IsLinearlyUnstable L K D ρ γ ↔ ∃ (q : Fin n → ℤ) (μ : ℂ),
      q ≠ 0 ∧ q ∈ R ∧ 0 < μ.re ∧ Module.End.HasEigenvalue
        (Matrix.toLin' ((modalMatrix L K D ρ γ q).map Complex.ofReal)) μ := by
  classical
  rw [hi]
  constructor
  · rintro ⟨q, μ, hq, hμ, he⟩
    by_cases hr : q ∈ R
    · exact ⟨q, μ, hq, hr, hμ, he⟩
    · refine ⟨-q, μ, neg_ne_zero.mpr hq, ?_, hμ, ?_⟩
      · exact (hR (-q) (neg_ne_zero.mpr hq)).mpr (by simpa using hr)
      · have hm : modalMatrix L K D ρ γ (-q) = modalMatrix L K D ρ γ q := by
          ext i j
          simp only [modalMatrix, kernelFourierCoeff_even L hL K hKperiodic hKeven]
        rwa [hm]
  · rintro ⟨q, μ, hq, _, hμ, he⟩
    exact ⟨q, μ, hq, hμ, he⟩

private theorem torusConvolution_character {n : ℕ} (L : Fin n → ℝ)
    (K : Space n → ℝ) (q : Fin n → ℤ) (a : ℂ) (x : Space n) :
    torusConvolution L K (fun y => a * character (waveVector L q) y) x =
      kernelFourierCoeff L K q * (a * character (waveVector L q) x) := by
  unfold torusConvolution
  simp_rw [sub_eq_add_neg, character_add, character_neg_argument]
  calc
    _ = ∫ y in periodBox L, ((K y : ℂ) * character (-waveVector L q) y) *
        (a * character (waveVector L q) x) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by ring
    _ = _ := integral_mul_const _ _

private theorem norm_fourierMode_origin {n N : ℕ} (L : Fin n → ℝ)
    (q : Fin n → ℤ) (σ : ℂ) (w : Fin N → ℂ) (t : ℝ) :
    ‖fourierMode L q σ w t 0‖ = Real.exp (σ.re * t) * ‖w‖ := by
  have he : fourierMode L q σ w t 0 = Complex.exp (σ * (t : ℂ)) • w := by
    ext i
    simp [fourierMode, character, mul_comm]
  rw [he, norm_smul, Complex.norm_exp]
  simp

private theorem fourierMode_growth_iff {n N : ℕ} (L : Fin n → ℝ)
    (q : Fin n → ℤ) (σ : ℂ) (w : Fin N → ℂ) (hw : w ≠ 0) :
    Tendsto (fun t => ‖fourierMode L q σ w t 0‖) atTop atTop ↔ 0 < σ.re := by
  simp only [norm_fourierMode_origin]
  constructor
  · intro ht
    by_contra hσ
    have hσ' : σ.re ≤ 0 := le_of_not_gt hσ
    obtain ⟨t, ht0, hgt⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (ht.eventually_gt_atTop ‖w‖)).exists
    have he : Real.exp (σ.re * t) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg hσ' ht0)
    exact (not_lt_of_ge (by nlinarith [norm_nonneg w])) hgt
  · intro hσ
    apply (tendsto_mul_const_atTop_of_pos (norm_pos_iff.mpr hw)).mpr
    exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hσ)

private def phaseMap {n : ℕ} (κ : Space n) : Space n →L[ℝ] ℂ :=
  Complex.I • Complex.ofRealCLM.comp (innerSL ℝ κ)

private theorem phaseMap_apply {n : ℕ} (κ x : Space n) :
    phaseMap κ x = Complex.I * ((∑ h, κ h * x h : ℝ) : ℂ) := by
  simp [phaseMap, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private theorem character_contDiff {n : ℕ} (κ : Space n) :
    ContDiff ℝ 2 (character κ) := by
  have he : character κ = fun x => Complex.exp (phaseMap κ x) := by
    ext x
    rw [phaseMap_apply]
    rfl
  rw [he]
  exact (phaseMap κ).contDiff.cexp

private theorem character_fderiv {n : ℕ} (κ x : Space n) :
    fderiv ℝ (character κ) x = character κ x • phaseMap κ := by
  have he : character κ = fun x => Complex.exp (phaseMap κ x) := by
    ext x
    rw [phaseMap_apply]
    rfl
  rw [he]
  exact ((phaseMap κ).hasFDerivAt.cexp).fderiv

private theorem character_second_fderiv {n : ℕ} (κ x v u : Space n) :
    fderiv ℝ (fderiv ℝ (character κ)) x v u =
      character κ x * phaseMap κ v * phaseMap κ u := by
  have he : character κ = fun x => Complex.exp (phaseMap κ x) := by
    ext x
    rw [phaseMap_apply]
    rfl
  have hd := ((phaseMap κ).hasFDerivAt (x := x)).cexp.smul_const (phaseMap κ)
  have hf : fderiv ℝ (character κ) = fun x => Complex.exp (phaseMap κ x) • phaseMap κ := by
    ext x v
    rw [character_fderiv, he]
  rw [hf, hd.fderiv]
  rw [he]
  simp [ContinuousLinearMap.smulRight_apply, mul_assoc]

private theorem character_laplacian {n : ℕ} (κ x : Space n) :
    Laplacian.laplacian (character κ) x =
      -((∑ h, (κ h) ^ 2 : ℝ) : ℂ) * character κ x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (character κ) (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    character_second_fderiv]
  have hp (i : Fin n) : phaseMap κ ((EuclideanSpace.basisFun (Fin n) ℝ) i) =
      Complex.I * (κ i : ℂ) := by
    rw [phaseMap_apply]
    simp [EuclideanSpace.basisFun_apply]
  simp_rw [hp]
  calc
    _ = ∑ i, -(κ i : ℂ) ^ 2 * character κ x := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = Complex.I ^ 2 * (κ i : ℂ) ^ 2 * character κ x := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    _ = _ := by push_cast; simp [Finset.sum_mul]

private theorem scalar_character_laplacian {n : ℕ} (κ : Space n) (a : ℂ) (x : Space n) :
    Laplacian.laplacian (fun y => a * character κ y) x =
      -((∑ h, (κ h) ^ 2 : ℝ) : ℂ) * (a * character κ x) := by
  change Laplacian.laplacian (a • character κ) x = _
  rw [InnerProductSpace.laplacian_smul a (character_contDiff κ).contDiffAt,
    character_laplacian]
  simp only [smul_eq_mul]
  ring

private theorem linearized_fourier {n N : ℕ} (L : Fin n → ℝ)
    (K : Space n → ℝ) (D ρ : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ)
    (q : Fin n → ℤ) (hKreal : (kernelFourierCoeff L K q).im = 0)
    (σ : ℂ) (w : Fin N → ℂ) (t : ℝ) (x : Space n) (i : Fin N) :
    linearizedRHS L K D ρ γ (fourierMode L q σ w t) x i =
      ((∑ h, (waveVector L q h) ^ 2 : ℝ) : ℂ) *
        (((modalMatrix L K D ρ γ q).map Complex.ofReal *ᵥ w) i) *
          Complex.exp (σ * (t : ℂ)) * character (waveVector L q) x := by
  have hconv (j : Fin N) : torusConvolution L K (fun y => fourierMode L q σ w t y j) =
      fun x => (kernelFourierCoeff L K q * (w j * Complex.exp (σ * (t : ℂ)))) *
        character (waveVector L q) x := by
    ext x
    change torusConvolution L K
      (fun y => (w j * Complex.exp (σ * (t : ℂ))) * character (waveVector L q) y) x = _
    rw [torusConvolution_character]
    ring
  have hk : kernelFourierCoeff L K q = ((kernelFourierCoeff L K q).re : ℂ) := by
    apply Complex.ext <;> simp [hKreal]
  unfold linearizedRHS
  simp_rw [hconv]
  change (D i : ℂ) * Laplacian.laplacian
    (fun y => (w i * Complex.exp (σ * (t : ℂ))) * character (waveVector L q) y) x + _ = _
  simp_rw [scalar_character_laplacian]
  rw [hk]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, modalMatrix]
  have hcast (j : Fin N) : ((if i = j then -D i else 0 : ℝ) : ℂ) =
      if i = j then -(D i : ℂ) else 0 := by split <;> simp
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, hcast]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  let g : Fin N → Fin N → ℝ := γ
  let a : ℂ := ((∑ h, (waveVector L q h) ^ 2 : ℝ) : ℂ)
  let k : ℂ := ((kernelFourierCoeff L K q).re : ℂ)
  let b := Complex.exp (σ * (t : ℂ))
  let c := character (waveVector L q) x
  change (D i : ℂ) * (-a * (w i * b * c)) +
    ∑ j, (ρ i : ℂ) * (g i j : ℂ) * (-a * (k * (w j * b) * c)) =
      a * (-(D i : ℂ) * w i - ∑ j, (g i j : ℂ) * (ρ i : ℂ) * k * w j) * b * c
  simp only [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  have hd : (D i : ℂ) * (-a * (w i * b * c)) = a * (-(D i : ℂ) * w i) * b * c := by ring
  rw [hd]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem fourierMode_time_derivative {n N : ℕ} (L : Fin n → ℝ)
    (q : Fin n → ℤ) (σ : ℂ) (w : Fin N → ℂ) (t : ℝ) (x : Space n) (i : Fin N) :
    HasDerivAt (fun s => fourierMode L q σ w s x i)
      (σ * w i * Complex.exp (σ * (t : ℂ)) * character (waveVector L q) x) t := by
  have ht : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    convert (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt using 1 <;> rfl
  convert ((ht.const_mul σ).cexp.const_mul (w i)).mul_const
    (character (waveVector L q) x) using 1 <;> first | rfl | ring

private theorem fourierMode_solution_iff {n N : ℕ} (L : Fin n → ℝ)
    (hL : ∀ h, 0 < L h) (K : Space n → ℝ) (D ρ : Fin N → ℝ)
    (γ : Matrix (Fin N) (Fin N) ℝ) (q : Fin n → ℤ)
    (hk : (kernelFourierCoeff L K q).im = 0) (σ : ℂ) (w : Fin N → ℂ) :
    IsLinearizedSolution L K D ρ γ (fourierMode L q σ w) ↔
      σ • w = ((∑ h, (waveVector L q h) ^ 2 : ℝ) : ℂ) •
        ((modalMatrix L K D ρ γ q).map Complex.ofReal *ᵥ w) := by
  constructor
  · intro hs
    ext i
    have he := (fourierMode_time_derivative L q σ w 0 0 i).unique ((hs 0).2.2 0 i)
    simpa [linearized_fourier L K D ρ γ q hk, character] using he
  · intro he t
    refine ⟨?_, ?_, ?_⟩
    · intro x z
      ext i
      simp only [fourierMode, (character_periodic_iff L hL (waveVector L q)).mpr ⟨q, rfl⟩ x z]
    · intro i
      exact (contDiff_const.mul contDiff_const).mul (character_contDiff (waveVector L q))
    · intro x i
      have hi := congr_fun he i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      rw [linearized_fourier L K D ρ γ q hk, ← hi]
      exact fourierMode_time_derivative L q σ w t x i

private theorem instability_of_dispersion {n N : ℕ} (L : Fin n → ℝ)
    (hL : ∀ h, 0 < L h) (K : Space n → ℝ) (D ρ : Fin N → ℝ)
    (γ : Matrix (Fin N) (Fin N) ℝ)
    (hd : ∀ (q : Fin n → ℤ) (σ : ℂ) (w : Fin N → ℂ),
      IsLinearizedSolution L K D ρ γ (fourierMode L q σ w) ↔
        σ • w = ((∑ h, (waveVector L q h) ^ 2 : ℝ) : ℂ) •
          ((modalMatrix L K D ρ γ q).map Complex.ofReal *ᵥ w)) :
    IsLinearlyUnstable L K D ρ γ ↔ ∃ (q : Fin n → ℤ) (μ : ℂ),
      q ≠ 0 ∧ 0 < μ.re ∧ Module.End.HasEigenvalue
        (Matrix.toLin' ((modalMatrix L K D ρ γ q).map Complex.ofReal)) μ := by
  constructor
  · rintro ⟨q, σ, w, hq, hw, hs, hg⟩
    have ha := waveVector_sq_pos L hL q hq
    have han : ((∑ h, (waveVector L q h) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ha.ne'
    have he := (hd q σ w).mp hs
    refine ⟨q, σ / ((∑ h, (waveVector L q h) ^ 2 : ℝ) : ℂ), hq, ?_, ?_⟩
    · rw [Complex.div_ofReal_re]
      exact div_pos ((fourierMode_growth_iff L q σ w hw).mp hg) ha
    · apply Module.End.hasEigenvalue_of_hasEigenvector
      rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
      refine ⟨?_, hw⟩
      ext i
      have hi := congr_fun he i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.toLin'_apply] at hi ⊢
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff han).mpr
      simpa only [mul_comm] using hi.symm
  · rintro ⟨q, μ, hq, hμ, he⟩
    obtain ⟨w, hw⟩ := he.exists_hasEigenvector
    have hne := (Module.End.hasEigenvector_iff.mp hw).2
    have ha := waveVector_sq_pos L hL q hq
    refine ⟨q, ((∑ h, (waveVector L q h) ^ 2 : ℝ) : ℂ) * μ, w, hq, hne, ?_, ?_⟩
    · apply (hd _ _ _).mpr
      have hev := hw.apply_eq_smul
      simp only [Matrix.toLin'_apply] at hev
      rw [hev, smul_smul]
    · apply (fourierMode_growth_iff _ _ _ _ hne).mpr
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos ha hμ

private theorem character_integral_zero {n : ℕ} (L : Fin n → ℝ)
    (hL : ∀ h, 0 < L h) (q : Fin n → ℤ) (hq : q ≠ 0) :
    (∫ x in periodBox L, character (waveVector L q) x) = 0 := by
  have hp : (∫ x in periodBox L, character (waveVector L q) x) =
      ∏ i, ∫ y in Set.Icc 0 (L i),
        Complex.exp ((Complex.I * (waveVector L q i : ℂ)) * (y : ℂ)) := by
    rw [← (PiLp.volume_preserving_toLp (Fin n)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
    have hb : (WithLp.toLp 2) ⁻¹' periodBox L =
        Set.univ.pi (fun i => Set.Icc (0 : ℝ) (L i)) := by
      ext x
      simp [periodBox, Pi.le_def, forall_and]
    rw [hb]
    have hf (x : Fin n → ℝ) : character (waveVector L q) (WithLp.toLp 2 x) =
        ∏ i, Complex.exp ((Complex.I * (waveVector L q i : ℂ)) * (x i : ℂ)) := by
      simp [character, ← Complex.exp_sum, Finset.mul_sum, mul_assoc]
    simp_rw [hf]
    rw [volume_pi, Measure.restrict_pi_pi]
    convert integral_fintype_prod_eq_prod
      (fun i (y : ℝ) => Complex.exp ((Complex.I * (waveVector L q i : ℂ)) * (y : ℂ)))
      (μ := fun i => volume.restrict (Set.Icc 0 (L i))) using 1
  obtain ⟨i, hi⟩ : ∃ i, q i ≠ 0 := by
    by_contra h
    apply hq
    ext i
    simpa using not_exists.mp h i
  rw [hp]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have hc : Complex.I * (waveVector L q i : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
      (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
        (Int.cast_ne_zero.mpr hi)) (hL i).ne'))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hL i).le,
    integral_exp_mul_complex hc]
  have he : Complex.exp (Complex.I * (waveVector L q i : ℂ) * (L i : ℂ)) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (q i) using 1
    congr 1
    dsimp [waveVector]
    push_cast
    field_simp [(hL i).ne']
  simp [he]

private theorem fourierMode_mean_zero {n N : ℕ} (L : Fin n → ℝ)
    (hL : ∀ h, 0 < L h) (q : Fin n → ℤ) (hq : q ≠ 0)
    (σ : ℂ) (w : Fin N → ℂ) (t : ℝ) (i : Fin N) :
    (∫ x in periodBox L, fourierMode L q σ w t x i) = 0 := by
  change (∫ x in periodBox L, (w i * Complex.exp (σ * (t : ℂ))) *
    character (waveVector L q) x) = 0
  rw [integral_const_mul, character_integral_zero L hL q hq, mul_zero]

private theorem twoSpecies_eigenvalues {n N : ℕ} (L : Fin n → ℝ)
    (K : Space n → ℝ) (D ρ : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ)
    (e : Fin 2 ≃ Fin N) (q : Fin n → ℤ) (μ : ℂ) :
    Module.End.HasEigenvalue
      (Matrix.toLin' ((modalMatrix L K D ρ γ q).map Complex.ofReal)) μ ↔
      μ = twoSpeciesRoots (D ∘ e) (ρ ∘ e) (fun i j => γ (e i) (e j))
        (kernelFourierCoeff L K q).re 0 ∨
      μ = twoSpeciesRoots (D ∘ e) (ρ ∘ e) (fun i j => γ (e i) (e j))
        (kernelFourierCoeff L K q).re 1 := by
  let A := (modalMatrix L K D ρ γ q).map Complex.ofReal
  let B := (Matrix.reindex e.symm e.symm) A
  have hc : (Matrix.toLin' A).charpoly = B.charpoly := by
    change ((Matrix.toLin (Pi.basisFun ℂ (Fin N)) (Pi.basisFun ℂ (Fin N))) A).charpoly = _
    rw [Matrix.charpoly_toLin, Matrix.charpoly_reindex]
  change Module.End.HasEigenvalue (Matrix.toLin' A) μ ↔ _
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, hc, Matrix.charpoly_fin_two]
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Matrix.det_fin_two]
  have hd : Complex.sqrt
      (twoSpeciesDiscriminant (D ∘ e) (ρ ∘ e) (fun i j => γ (e i) (e j))
        (kernelFourierCoeff L K q).re : ℂ) ^ 2 =
      (twoSpeciesDiscriminant (D ∘ e) (ρ ∘ e) (fun i j => γ (e i) (e j))
        (kernelFourierCoeff L K q).re : ℂ) :=
    Complex.cpow_nat_inv_pow _ (by norm_num : (2 : ℕ) ≠ 0)
  have hf : μ ^ 2 - (B 0 0 + B 1 1) * μ + (B 0 0 * B 1 1 - B 0 1 * B 1 0) =
      (μ - twoSpeciesRoots (D ∘ e) (ρ ∘ e) (fun i j => γ (e i) (e j))
        (kernelFourierCoeff L K q).re 0) *
      (μ - twoSpeciesRoots (D ∘ e) (ρ ∘ e) (fun i j => γ (e i) (e j))
        (kernelFourierCoeff L K q).re 1) := by
    dsimp only [B, A, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
      Equiv.symm_symm, modalMatrix, twoSpeciesRoots, Function.comp_apply]
    simp only [Equiv.apply_eq_iff_eq]
    dsimp only [twoSpeciesDiscriminant, Function.comp_apply] at hd ⊢
    push_cast at hd ⊢
    linear_combination hd / 4
  rw [hf, mul_eq_zero]
  simp only [sub_eq_zero]

open ComplexOrder in
private theorem unit_twoSpeciesRoots (D : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (hD : D 0 = D 1) (hd : γ 0 0 = γ 1 1) (hc : γ 0 1 = γ 1 0) (k : ℝ) :
    twoSpeciesRoots D (fun _ => 1) γ k 0 = (-γ 0 0 * k - D 0 + |γ 0 1 * k| : ℝ) ∧
    twoSpeciesRoots D (fun _ => 1) γ k 1 = (-γ 0 0 * k - D 0 - |γ 0 1 * k| : ℝ) := by
  have hΔ : twoSpeciesDiscriminant D (fun _ => 1) γ k = (2 * (γ 0 1 * k)) ^ 2 := by
    simp only [twoSpeciesDiscriminant, ← hD, ← hd, ← hc]
    ring
  have hs : Complex.sqrt (twoSpeciesDiscriminant D (fun _ => 1) γ k : ℂ) =
      (2 * |γ 0 1 * k| : ℝ) := by
    rw [hΔ]
    let g : Fin 2 → Fin 2 → ℝ := γ
    change Complex.sqrt ((2 * (g 0 1 * k)) ^ 2 : ℝ) = (2 * |g 0 1 * k| : ℝ)
    have hn : (0 : ℂ) ≤ (((2 * (g 0 1 * k)) ^ 2 : ℝ) : ℂ) :=
      RCLike.ofReal_nonneg.mpr (sq_nonneg _)
    calc
      _ = (Real.sqrt ((2 * (g 0 1 * k)) ^ 2) : ℂ) := Complex.sqrt_of_nonneg hn
      _ = _ := by simp [Real.sqrt_sq_eq_abs, abs_mul]
  constructor <;> simp only [twoSpeciesRoots, hs, ← hD, ← hd]
  all_goals norm_num; ring

private theorem unit_instability_iff {n N : ℕ} (L : Fin n → ℝ)
    (K : Space n → ℝ) (D p : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ)
    (e : Fin 2 ≃ Fin N) (hp : ∀ i, p (e i) = 1) (hL : ∀ h, L h = 1)
    (hD : (D ∘ e) 0 = (D ∘ e) 1) (hd : γ (e 0) (e 0) = γ (e 1) (e 1))
    (hc : γ (e 0) (e 1) = γ (e 1) (e 0))
    (hi : IsLinearlyUnstable L K D (homogeneousDensity L p) γ ↔
      ∃ (q : Fin n → ℤ) (μ : ℂ), q ≠ 0 ∧ 0 < μ.re ∧
        Module.End.HasEigenvalue (Matrix.toLin'
          ((modalMatrix L K D (homogeneousDensity L p) γ q).map Complex.ofReal)) μ) :
    IsLinearlyUnstable L K D (homogeneousDensity L p) γ ↔ ∃ q : Fin n → ℤ,
      q ≠ 0 ∧ -γ (e 0) (e 0) * (kernelFourierCoeff L K q).re +
        |γ (e 0) (e 1) * (kernelFourierCoeff L K q).re| > (D ∘ e) 0 := by
  have hρ : homogeneousDensity L p ∘ e = fun _ => 1 := by
    ext i
    simp [homogeneousDensity, torusVolume, hL, hp]
  have he (q : Fin n → ℤ) (μ : ℂ) :
      Module.End.HasEigenvalue (Matrix.toLin'
        ((modalMatrix L K D (homogeneousDensity L p) γ q).map Complex.ofReal)) μ ↔
      μ = (-γ (e 0) (e 0) * (kernelFourierCoeff L K q).re - (D ∘ e) 0 +
        |γ (e 0) (e 1) * (kernelFourierCoeff L K q).re| : ℝ) ∨
      μ = (-γ (e 0) (e 0) * (kernelFourierCoeff L K q).re - (D ∘ e) 0 -
        |γ (e 0) (e 1) * (kernelFourierCoeff L K q).re| : ℝ) := by
    have hr := twoSpecies_eigenvalues L K D (homogeneousDensity L p) γ e q μ
    rw [hρ] at hr
    have hu := unit_twoSpeciesRoots (D ∘ e) (fun i j => γ (e i) (e j)) hD hd hc
      (kernelFourierCoeff L K q).re
    rwa [hu.1, hu.2] at hr
  rw [hi]
  constructor
  · rintro ⟨q, μ, hq, hμ, hspec⟩
    refine ⟨q, hq, ?_⟩
    rcases (he q μ).mp hspec with rfl | rfl <;>
      simp only [Complex.ofReal_re] at hμ
    · linarith
    · linarith [abs_nonneg (γ (e 0) (e 1) * (kernelFourierCoeff L K q).re)]
  · rintro ⟨q, hq, hgt⟩
    refine ⟨q, _, hq, ?_, (he q _).mpr (Or.inl rfl)⟩
    simp only [Complex.ofReal_re]
    linarith

private theorem nonlinear_linearization {n N : ℕ} (L : Fin n → ℝ)
    (K : Space n → ℝ) (hKnonneg : ∀ x, 0 ≤ K x)
    (hKint : IntegrableOn K (periodBox L)) (D ρ : Fin N → ℝ)
    (γ : Matrix (Fin N) (Fin N) ℝ) (v : Space n → Fin N → ℂ)
    (hv : ∀ j, ContDiff ℝ 2 (fun y => v y j)) (x : Space n) (i : Fin N) :
    HasDerivAt (fun ε : ℝ => nonlinearRHS L K D γ
      (fun y j => (ρ j : ℂ) + (ε : ℂ) * v y j) x i)
      (linearizedRHS L K D ρ γ v x i) 0 := by
  let cv (j : Fin N) := torusConvolution L K (fun y => v y j)
  have hc (j : Fin N) : ContDiff ℝ 2 (cv j) :=
    torusConvolution_contDiff L K hKnonneg hKint _ (hv j)
  have hfint (y : Space n) (j : Fin N) :
      IntegrableOn (fun z => (K z : ℂ) * v (y - z) j) (periodBox L) :=
    hKint.ofReal.mul_continuousOn
      ((hv j).continuous.comp (continuous_const.sub continuous_id)).continuousOn
      (periodBox_compact L)
  have hconv (ε : ℝ) (j : Fin N) :
      torusConvolution L K (fun y => (ρ j : ℂ) + (ε : ℂ) * v y j) =
      fun y => (∫ z in periodBox L, (K z : ℂ) * (ρ j : ℂ)) + (ε : ℂ) * cv j y := by
    ext y
    unfold torusConvolution
    simp only [mul_add]
    rw [integral_add (hKint.ofReal.mul_const _) (by
      simpa only [mul_left_comm] using (hfint y j).const_mul (ε : ℂ))]
    rw [show (fun z => (K z : ℂ) * ((ε : ℂ) * v (y - z) j)) =
      fun z => (ε : ℂ) * ((K z : ℂ) * v (y - z) j) by ext z; ring]
    rw [integral_const_mul]
    rfl
  let b (h : Fin n) (y : Space n) := ∑ j, (γ i j : ℂ) *
    fderiv ℝ (cv j) y (EuclideanSpace.single h 1)
  have hb (h : Fin n) : ContDiff ℝ 1 (b h) := by
    apply ContDiff.sum
    intro j _
    exact contDiff_const.mul (((hc j).fderiv_right (by norm_num)).clm_apply contDiff_const)
  have hg (ε : ℝ) (j : Fin N) (y : Space n) (h : Fin n) :
      fderiv ℝ (torusConvolution L K
        (fun z => (ρ j : ℂ) + (ε : ℂ) * v z j)) y (EuclideanSpace.single h 1) =
      (ε : ℂ) * fderiv ℝ (cv j) y (EuclideanSpace.single h 1) := by
    rw [hconv]
    rw [(HasFDerivAt.const_add _
      (((hc j).differentiable (by norm_num) y).hasFDerivAt.const_mul (ε : ℂ))).fderiv]
    simp
  have hs (ε : ℝ) (y : Space n) (h : Fin n) :
      (∑ j, (γ i j : ℂ) * fderiv ℝ (torusConvolution L K
        (fun z => (ρ j : ℂ) + (ε : ℂ) * v z j)) y (EuclideanSpace.single h 1)) =
      (ε : ℂ) * b h y := by
    simp_rw [hg]
    simp only [b, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hflux (ε : ℝ) (h : Fin n) :
      (fun y => ((ρ i : ℂ) + (ε : ℂ) * v y i) *
        ∑ j, (γ i j : ℂ) * fderiv ℝ (torusConvolution L K
          (fun z => (ρ j : ℂ) + (ε : ℂ) * v z j)) y (EuclideanSpace.single h 1)) =
      fun y => ((ε : ℂ) * (ρ i : ℂ)) * b h y + (ε : ℂ) ^ 2 * (v y i * b h y) := by
    ext y
    rw [hs]
    ring
  have hfluxd (ε : ℝ) (h : Fin n) :
      fderiv ℝ (fun y => ((ρ i : ℂ) + (ε : ℂ) * v y i) *
        ∑ j, (γ i j : ℂ) * fderiv ℝ (torusConvolution L K
          (fun z => (ρ j : ℂ) + (ε : ℂ) * v z j)) y (EuclideanSpace.single h 1)) x
          (EuclideanSpace.single h 1) =
      ((ε : ℂ) * (ρ i : ℂ)) * fderiv ℝ (b h) x (EuclideanSpace.single h 1) +
        (ε : ℂ) ^ 2 * fderiv ℝ (fun y => v y i * b h y) x (EuclideanSpace.single h 1) := by
    rw [hflux]
    have hbd := ((hb h).differentiable (by norm_num) x).hasFDerivAt
    have hvd := ((hv i).differentiable (by norm_num) x).hasFDerivAt
    change fderiv ℝ ((fun y => ((ε : ℂ) * (ρ i : ℂ)) * b h y) +
      fun y => (ε : ℂ) ^ 2 * ((fun y => v y i) * b h) y) x
        (EuclideanSpace.single h 1) = _
    rw [((hbd.const_mul ((ε : ℂ) * (ρ i : ℂ))).add
      ((hvd.mul hbd).const_mul ((ε : ℂ) ^ 2))).fderiv]
    have hp : fderiv ℝ (fun y => v y i * b h y) x =
        fderiv ℝ ((fun y => v y i) * b h) x := rfl
    rw [hp]
    simp [← (hvd.mul hbd).fderiv]
  have hl (ε : ℝ) : Laplacian.laplacian
      (fun y => (ρ i : ℂ) + (ε : ℂ) * v y i) x =
      (ε : ℂ) * Laplacian.laplacian (fun y => v y i) x := by
    change Laplacian.laplacian (((fun _ : Space n => (ρ i : ℂ)) +
      (ε : ℂ) • (fun y : Space n => v y i)) : Space n → ℂ) x = _
    have hcd : ContDiffAt ℝ 2 ((ε : ℂ) • (fun y => v y i)) x :=
      contDiffAt_const.mul (hv i).contDiffAt
    rw [ContDiffAt.laplacian_add (f₁ := fun _ : Space n => (ρ i : ℂ))
      (f₂ := (ε : ℂ) • (fun y : Space n => v y i)) contDiffAt_const hcd,
      InnerProductSpace.laplacian_smul _ (hv i).contDiffAt]
    simp
  have hbder (h : Fin n) : fderiv ℝ (b h) x (EuclideanSpace.single h 1) =
      ∑ j, (γ i j : ℂ) * fderiv ℝ (fderiv ℝ (cv j)) x
        (EuclideanSpace.single h 1) (EuclideanSpace.single h 1) := by
    have hd := HasFDerivAt.sum (u := Finset.univ) (fun j _ =>
      ((((hc j).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt.clm_apply
        (hasFDerivAt_const (EuclideanSpace.single h 1) x)).const_mul (γ i j : ℂ))
    have hfun : (∑ j, fun y => (γ i j : ℂ) *
        fderiv ℝ (cv j) y (EuclideanSpace.single h 1)) = b h := by
      ext y
      simp [b]
    rw [hfun] at hd
    convert congrArg (fun f : Space n →L[ℝ] ℂ => f (EuclideanSpace.single h 1)) hd.fderiv
      using 1; simp
  have hbdiv : (∑ h, fderiv ℝ (b h) x (EuclideanSpace.single h 1)) =
      ∑ j, (γ i j : ℂ) * Laplacian.laplacian (cv j) x := by
    simp_rw [hbder]
    rw [Finset.sum_comm]
    simp_rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (cv _) (EuclideanSpace.basisFun (Fin n) ℝ), iteratedFDeriv_two_apply,
      EuclideanSpace.basisFun_apply]
    simp [Finset.mul_sum]
  have hsum : (ρ i : ℂ) * (∑ j, (γ i j : ℂ) * Laplacian.laplacian (cv j) x) =
      ∑ j, (ρ i * γ i j : ℝ) * Laplacian.laplacian (cv j) x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  have hpoly (ε : ℝ) : nonlinearRHS L K D γ
      (fun y j => (ρ j : ℂ) + (ε : ℂ) * v y j) x i =
      (ε : ℂ) * linearizedRHS L K D ρ γ v x i + (ε : ℂ) ^ 2 *
        ∑ h, fderiv ℝ (fun y => v y i * b h y) x (EuclideanSpace.single h 1) := by
    simp only [nonlinearRHS, hl, hfluxd, Finset.sum_add_distrib,
      ← Finset.mul_sum, hbdiv]
    change (D i : ℂ) * ((ε : ℂ) * Laplacian.laplacian (fun y => v y i) x) +
      (((ε : ℂ) * (ρ i : ℂ)) * (∑ j, (γ i j : ℂ) * Laplacian.laplacian (cv j) x) +
        (ε : ℂ) ^ 2 * _) =
      (ε : ℂ) * ((D i : ℂ) * Laplacian.laplacian (fun y => v y i) x +
        ∑ j, (ρ i * γ i j : ℝ) * Laplacian.laplacian (cv j) x) + (ε : ℂ) ^ 2 * _
    rw [← hsum]
    ring
  simp_rw [hpoly]
  have ht : HasDerivAt (fun ε : ℝ => (ε : ℂ)) 1 0 := by
    convert (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt using 1 <;> rfl
  convert ((ht.mul_const (linearizedRHS L K D ρ γ v x i)).add
    ((ht.pow 2).mul_const (∑ h, fderiv ℝ (fun y => v y i * b h y) x
      (EuclideanSpace.single h 1)))) using 1; simp

/-- **Dispersion relation and linear instability of homogeneous nonlocal multi-species
advection–diffusion.** On a rectangular periodic torus `𝕋` with positive spatial dimension and
species count, positive side lengths $L$, species masses `pᵢ` and diffusion coefficients `Dᵢ`, real
interactions `γᵢⱼ`, and an `L`-periodic, even, nonnegative kernel `K`, integrable on one period box
with integral one, the homogeneous state has density `pᵢ / |𝕋|`, where `|𝕋|` is the volume of `𝕋`,
positive components, prescribed masses and zero nonlinear right-hand side. The nonlinear right-hand
side linearizes to `linearizedRHS` for periodic `C²` perturbations. Signed integer frequencies,
including mixed signs, give exactly the periodic plane waves' admissible wave vectors. The kernel
Fourier coefficients are real and even; nonzero frequencies have positive squared wave-vector length
and their Fourier modes have zero spatial mean. A Fourier perturbation with growth rate `σ`, species
amplitude `w` and wave vector `κ`, defined for every real time including negative times, solves the
linearized PDE precisely when `σ w = |κ|² ℒ(κ) w`, where `ℒ(κ)` is the mode matrix of its frequency.
Reversing the frequency and conjugating both the growth rate and amplitude gives the same real mode.
Linear modal instability, defined by a mode with nonzero frequency and amplitude solving the
linearized PDE whose species-vector norm at the origin tends to infinity, is equivalent to a
positive-real-part eigenvalue of some nonzero mode matrix; one representative of each sign pair
suffices. Symmetric interactions and equal homogeneous densities give symmetric matrices with real
eigenvalues. For two species the eigenvalues are the stated quadratic roots, real for symmetric
cross interactions, and in the unit-mass, unit-period case with equal diffusion rates and equal
diagonal and symmetric cross interactions, instability is equivalent to `-γ₁₁ K̂ + |γ₁₂ K̂| > D₁`
for some nonzero mode, where `K̂` is the kernel's Fourier coefficient at that mode.

The periodic-lift formulation uses ordinary Lebesgue measure, not probability Haar measure.
`C²` spatial perturbations specify the classical differential operators; all Fourier modes
have this regularity, and no differentiability of the kernel is assumed. Instability here
means growth of a solution of the linearized PDE, rather than nonlinear instability.

Source: V. Giunta, T. Hillen, M. A. Lewis and J. R. Potts, "Detecting minimum energy states and
multi-stability in nonlocal advection–diffusion models for interacting species", Journal of
Mathematical Biology (2022), equations (1) and (4)–(14), https://doi.org/10.1007/s00285-022-01824-1.
The source does not prove the clauses for mixed-sign frequencies: its Eq. (8) takes
$q_i \in \mathbb N$, which in spatial dimension $n \ge 2$ leaves out mixed-sign modes; and it states
Eq. (14) only as a sufficient condition ("admits a linear instability if"). -/
public theorem linear_instability_iff {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (L : Fin n → ℝ) (hL : ∀ h, 0 < L h)
    (D p : Fin N → ℝ) (hD : ∀ i, 0 < D i) (hp : ∀ i, 0 < p i)
    (γ : Matrix (Fin N) (Fin N) ℝ) (K : Space n → ℝ)
    (hKperiodic : IsPeriodic L K) (hKeven : ∀ x, K (-x) = K x)
    (hKnonneg : ∀ x, 0 ≤ K x) (hKint : IntegrableOn K (periodBox L))
    (hKmass : ∫ x in periodBox L, K x = 1) :
    let ρ := homogeneousDensity L p
    (∀ i, 0 < ρ i ∧ (∫ _x in periodBox L, ρ i) = p i) ∧
    (∀ x i, nonlinearRHS L K D γ (fun _ j => (ρ j : ℂ)) x i = 0) ∧
    (∀ (v : Space n → Fin N → ℂ), IsPeriodic L v →
      (∀ i, ContDiff ℝ 2 (fun x => v x i)) → ∀ x i,
      HasDerivAt (fun ε : ℝ => nonlinearRHS L K D γ
        (fun y j => (ρ j : ℂ) + (ε : ℂ) * v y j) x i)
        (linearizedRHS L K D ρ γ v x i) 0) ∧
    (∀ κ : Space n, IsPeriodic L (character κ) ↔
      ∃ q : Fin n → ℤ, κ = waveVector L q) ∧
    (∀ q : Fin n → ℤ,
      (kernelFourierCoeff L K q).im = 0 ∧
      kernelFourierCoeff L K (-q) = kernelFourierCoeff L K q ∧
      (q ≠ 0 → 0 < ∑ h, (waveVector L q h) ^ 2) ∧
      (q ≠ 0 → ∀ (σ : ℂ) (w : Fin N → ℂ) t i,
        (∫ x in periodBox L, fourierMode L q σ w t x i) = 0) ∧
      (∀ (σ : ℂ) (w : Fin N → ℂ),
        IsLinearizedSolution L K D ρ γ (fourierMode L q σ w) ↔
          σ • w = ((∑ h, (waveVector L q h) ^ 2 : ℝ) : ℂ) •
            ((modalMatrix L K D ρ γ q).map Complex.ofReal *ᵥ w)) ∧
      (∀ (σ : ℂ) (w : Fin N → ℂ) t x i,
        (fourierMode L (-q) (star σ) (fun j => star (w j)) t x i).re =
          (fourierMode L q σ w t x i).re)) ∧
    (IsLinearlyUnstable L K D ρ γ ↔ ∃ (q : Fin n → ℤ) (μ : ℂ),
      q ≠ 0 ∧ 0 < μ.re ∧
        Module.End.HasEigenvalue
          (Matrix.toLin' ((modalMatrix L K D ρ γ q).map Complex.ofReal)) μ) ∧
    (∀ R : Set (Fin n → ℤ),
      (∀ q, q ≠ 0 → (q ∈ R ↔ -q ∉ R)) →
      (IsLinearlyUnstable L K D ρ γ ↔ ∃ (q : Fin n → ℤ) (μ : ℂ),
        q ≠ 0 ∧ q ∈ R ∧ 0 < μ.re ∧
          Module.End.HasEigenvalue
            (Matrix.toLin' ((modalMatrix L K D ρ γ q).map Complex.ofReal)) μ)) ∧
    (γ.IsSymm → (∀ i j, ρ i = ρ j) → ∀ q,
      (modalMatrix L K D ρ γ q).IsSymm ∧
      ∀ μ : ℂ,
        Module.End.HasEigenvalue
          (Matrix.toLin' ((modalMatrix L K D ρ γ q).map Complex.ofReal)) μ →
          μ.im = 0) ∧
    (∀ e : Fin 2 ≃ Fin N,
      let D₂ := D ∘ e
      let ρ₂ := ρ ∘ e
      let γ₂ : Matrix (Fin 2) (Fin 2) ℝ := fun i j => γ (e i) (e j)
      (∀ (q : Fin n → ℤ) (μ : ℂ),
        Module.End.HasEigenvalue
          (Matrix.toLin' ((modalMatrix L K D ρ γ q).map Complex.ofReal)) μ ↔
          μ = twoSpeciesRoots D₂ ρ₂ γ₂ (kernelFourierCoeff L K q).re 0 ∨
          μ = twoSpeciesRoots D₂ ρ₂ γ₂ (kernelFourierCoeff L K q).re 1) ∧
      (γ₂ 0 1 = γ₂ 1 0 → ∀ q a,
        (twoSpeciesRoots D₂ ρ₂ γ₂ (kernelFourierCoeff L K q).re a).im = 0) ∧
      ((∀ i, p (e i) = 1) → (∀ h, L h = 1) → D₂ 0 = D₂ 1 →
        γ₂ 0 0 = γ₂ 1 1 → γ₂ 0 1 = γ₂ 1 0 →
        (IsLinearlyUnstable L K D ρ γ ↔ ∃ q : Fin n → ℤ, q ≠ 0 ∧
          -γ₂ 0 0 * (kernelFourierCoeff L K q).re +
            |γ₂ 0 1 * (kernelFourierCoeff L K q).re| > D₂ 0)))
    := by
  have _ := hn
  have _ := hN
  have _ := hD
  have _ := hKmass
  let ρ := homogeneousDensity L p
  have hd (q : Fin n → ℤ) (σ : ℂ) (w : Fin N → ℂ) :
      IsLinearizedSolution L K D ρ γ (fourierMode L q σ w) ↔
        σ • w = ((∑ h, (waveVector L q h) ^ 2 : ℝ) : ℂ) •
          ((modalMatrix L K D ρ γ q).map Complex.ofReal *ᵥ w) :=
    fourierMode_solution_iff L hL K D ρ γ q
      (kernelFourierCoeff_real L hL K hKperiodic hKeven q) σ w
  have hi := instability_of_dispersion L hL K D ρ γ hd
  refine ⟨homogeneous_pos_mass L hL p hp, nonlinear_const L K D ρ γ, ?_,
    character_periodic_iff L hL, ?_, hi, ?_, ?_, ?_⟩
  · intro v _ hv x i
    exact nonlinear_linearization L K hKnonneg hKint D ρ γ v hv x i
  · intro q
    exact ⟨kernelFourierCoeff_real L hL K hKperiodic hKeven q,
      kernelFourierCoeff_even L hL K hKperiodic hKeven q,
      waveVector_sq_pos L hL q, fourierMode_mean_zero L hL q, hd q,
      fun σ w t x i => by
        simpa only [Complex.star_def, Complex.conj_re] using
          congrArg Complex.re (fourierMode_conjugate L q σ w t x i)⟩
  · intro R hR
    exact instability_sign_representatives L hL K hKperiodic hKeven D ρ γ hi R hR
  · intro hγ hρ q
    exact ⟨modalMatrix_symm L K D ρ γ hγ hρ q,
      modalMatrix_eigenvalue_real L K D ρ γ hγ hρ q⟩
  · intro e
    refine ⟨twoSpecies_eigenvalues L K D ρ γ e, ?_, ?_⟩
    · intro hc q a
      exact twoSpeciesRoots_real (D ∘ e) (ρ ∘ e)
        (fun i => (homogeneous_pos_mass L hL p hp (e i)).1)
        (fun i j => γ (e i) (e j)) hc (kernelFourierCoeff L K q).re a
    · intro hp₁ hL₁ hD₂ hd₂ hc₂
      exact unit_instability_iff L K D p γ e hp₁ hL₁ hD₂ hd₂ hc₂ hi


end WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted
