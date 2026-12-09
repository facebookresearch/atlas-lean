/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Symmetric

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
and constant densities $\rho = (\rho_1, \ldots, \rho_N)$, the linear operator sending complex-valued
$v = (v_1, \ldots, v_N)$ to $D_i \Delta v_i + \rho_i \sum_j \gamma_{ij} \Delta (K * v_j)$ in each
component $i$, where $K * v_j$ is the convolution over one period box. -/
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
public theorem_wanted linear_instability_iff {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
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

end WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted
