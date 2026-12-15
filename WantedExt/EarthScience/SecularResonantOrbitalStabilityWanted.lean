/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Connected.Basic

/-!
# Secular and resonant orbital stability

Formal target statements for six stability theorems of planetary and hierarchical
systems:

1. **Gascheau–Routh**: linear stability of the triangular Lagrange points exactly when
   `27 μ (1 - μ) < 1`, and Routh's criterion `27 (m₁m₂ + m₂m₃ + m₃m₁) < (m₁ + m₂ + m₃)²`
   for the Lagrange equilateral relative equilibrium.
2. **Lagrange–Laplace**: the linear secular system has real frequencies and conserves
   the angular-momentum-deficit-like sums `∑ Λⱼ (hⱼ² + kⱼ²)` and `∑ Λⱼ (pⱼ² + qⱼ²)`.
3. **Poisson**: no pure secular terms in the semi-major axes to second order in the
   planetary masses.
4. **von Zeipel–Lidov–Kozai**: quadrupole secular oscillations, instability of circular
   orbits iff `cos² i < 3/5`, and `e_max = √(1 - (5/3) cos² i₀)`.
5. **Gladman / Marchal–Bozis**: Hill stability of two-planet systems.
6. **Nekhoroshev**: exponential stability of steep (here convex) near-integrable
   analytic Hamiltonians.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set Matrix Polynomial

namespace WantedExt.EarthScience.SecularResonantOrbitalStabilityWanted

noncomputable section

/-! ## Gascheau–Routh -/

/-- **Restricted three-body effective potential.** Rotating-frame effective potential
of the circular restricted three-body problem,
$\Omega(x, y) = (x^2 + y^2)/2 + (1 - \mu)/r_1 + \mu/r_2$, with
$r_1 = \sqrt{(x + \mu)^2 + y^2}$ and $r_2 = \sqrt{(x - 1 + \mu)^2 + y^2}$ the distances to
the primaries at $(-\mu, 0)$ and $(1 - \mu, 0)$. -/
def crtbpPotential (μ x y : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2) / 2 + (1 - μ) / Real.sqrt ((x + μ) ^ 2 + y ^ 2) +
    μ / Real.sqrt ((x - 1 + μ) ^ 2 + y ^ 2)

/-- **Potential derivative in $x$.** Partial derivative $\partial\Omega/\partial x$ of the
restricted three-body potential. -/
def crtbpOmegaX (μ x y : ℝ) : ℝ := deriv (fun u => crtbpPotential μ u y) x

/-- **Potential derivative in $y$.** Partial derivative $\partial\Omega/\partial y$ of the
restricted three-body potential. -/
def crtbpOmegaY (μ x y : ℝ) : ℝ := deriv (fun v => crtbpPotential μ x v) y

/-- **Linearization of the restricted problem.** Linearization at $(x, y)$ of
$\ddot x - 2\dot y = \partial\Omega/\partial x$, $\ddot y + 2\dot x = \partial\Omega/\partial y$
in the state $(\xi, \eta, \xi', \eta')$: the matrix with rows $(0, 0, 1, 0)$,
$(0, 0, 0, 1)$, $(\Omega_{xx}, \Omega_{xy}, 0, 2)$ and $(\Omega_{yx}, \Omega_{yy}, -2, 0)$. -/
def crtbpLinearization (μ x y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     deriv (fun u => crtbpOmegaX μ u y) x, deriv (fun v => crtbpOmegaX μ x v) y, 0, 2;
     deriv (fun u => crtbpOmegaY μ u y) x, deriv (fun v => crtbpOmegaY μ x v) y, -2, 0]

/-- **Planar Euclidean distance.** $\sqrt{(u_0 - v_0)^2 + (u_1 - v_1)^2}$ in the
plane. -/
def planarDist (u v : Fin 2 → ℝ) : ℝ :=
  Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2)

/-- **Three-body acceleration.** Newtonian acceleration ($G = 1$) of body $k$ in the
planar three-body problem, $a_k = \sum_{j \ne k} m_j(q_j - q_k)/|q_j - q_k|^3$, coordinate
$i$. -/
def threeBodyAccel (m : Fin 3 → ℝ) (q : Fin 3 → Fin 2 → ℝ) (k : Fin 3) (i : Fin 2) : ℝ :=
  ∑ j ∈ Finset.univ.erase k, m j * (q j i - q k i) / planarDist (q j) (q k) ^ 3

/-- **Rotating-frame three-body vector field.** Vector field of the planar three-body
problem ($G = 1$) in a frame rotating with angular velocity $\nu$: $\dot q_k = v_k$,
$\dot v_{k,0} = 2\nu v_{k,1} + \nu^2 q_{k,0} + a_{k,0}$,
$\dot v_{k,1} = -2\nu v_{k,0} + \nu^2 q_{k,1} + a_{k,1}$. -/
def threeBodyRotatingField (m : Fin 3 → ℝ) (ν : ℝ)
    (z : (Fin 3 → Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ)) :
    (Fin 3 → Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ) :=
  (z.2, fun k =>
    ![2 * ν * z.2 k 1 + ν ^ 2 * z.1 k 0 + threeBodyAccel m z.1 k 0,
      -2 * ν * z.2 k 0 + ν ^ 2 * z.1 k 1 + threeBodyAccel m z.1 k 1])

/-- **Gascheau–Routh stability theorem for the triangular Lagrange points.**
Let $0 < \mu \le 1/2$. The triangular points $L_4, L_5 = (1/2 - \mu, \pm\sqrt{3}/2)$ are
equilibria of the rotating restricted problem, and the characteristic polynomial of the
linearization there is $\lambda^4 + \lambda^2 + \frac{27}{4}\mu(1 - \mu)$. Consequently:
1. if $27\mu(1 - \mu) < 1$ (equivalently $\mu < \mu_R = (1 - \sqrt{23/27})/2$), the four
   eigenvalues are distinct and purely imaginary and every linearized solution stays
   bounded;
2. if $27\mu(1 - \mu) = 1$, the eigenvalues form a double imaginary pair, every
   linearized solution grows at most linearly, and some linearized solution is
   unbounded (a nontrivial Jordan block);
3. if $27\mu(1 - \mu) > 1$, some eigenvalue has positive real part.
For positive masses $m_0, m_1, m_2$ with $M = \sum_i m_i$, $G = 1$ and unit side, the
Lagrange equilateral configuration (barycenter at the origin) is an equilibrium of the
frame rotating with $\nu = \sqrt{M}$, and its linearization is spectrally stable with
every eigenvalue other than the symmetry eigenvalues $0, \pm i\sqrt{M}$ simple if and
only if $27(m_0 m_1 + m_1 m_2 + m_2 m_0) < M^2$ (Routh's criterion; $27\mu(1 - \mu) < 1$ as
$m_2 \to 0$).

Sources: E. Gascheau, Comptes Rendus de l'Académie des Sciences (1843); E. J. Routh,
*On Laplace's three particles, with a supplement on the stability of steady motion*,
Proceedings of the London Mathematical Society (1875); C. D. Murray and S. F. Dermott,
*Solar System Dynamics*, Cambridge University Press (1999). -/
public theorem_wanted gascheau_routh_triangular_lagrange_stability
    (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    crtbpOmegaX μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2) = 0 ∧
    crtbpOmegaY μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2) = 0 ∧
    (crtbpLinearization μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2)).charpoly =
      X ^ 4 + X ^ 2 + C (27 / 4 * μ * (1 - μ)) ∧
    (27 * μ * (1 - μ) < 1 ↔ μ < (1 - Real.sqrt (23 / 27)) / 2) ∧
    (27 * μ * (1 - μ) < 1 →
      ((crtbpLinearization μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2)).charpoly.map
          (algebraMap ℝ ℂ)).roots.Nodup ∧
      (∀ z ∈ ((crtbpLinearization μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2)).charpoly.map
          (algebraMap ℝ ℂ)).roots, z.re = 0) ∧
      ∀ v : ℝ → Fin 4 → ℝ,
        (∀ t, HasDerivAt v (crtbpLinearization μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2) *ᵥ v t) t) →
        ∃ B : ℝ, ∀ t, ‖v t‖ ≤ B) ∧
    (27 * μ * (1 - μ) = 1 →
      (∀ z ∈ ((crtbpLinearization μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2)).charpoly.map
          (algebraMap ℝ ℂ)).roots,
        z.re = 0 ∧
        ((crtbpLinearization μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2)).charpoly.map
          (algebraMap ℝ ℂ)).roots.count z = 2) ∧
      (∀ v : ℝ → Fin 4 → ℝ,
        (∀ t, HasDerivAt v (crtbpLinearization μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2) *ᵥ v t) t) →
        ∃ B : ℝ, ∀ t, ‖v t‖ ≤ B * (1 + |t|)) ∧
      ∃ v : ℝ → Fin 4 → ℝ,
        (∀ t, HasDerivAt v (crtbpLinearization μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2) *ᵥ v t) t) ∧
        ¬ ∃ B : ℝ, ∀ t, ‖v t‖ ≤ B) ∧
    (1 < 27 * μ * (1 - μ) →
      ∃ z ∈ ((crtbpLinearization μ (1 / 2 - μ) (σ * Real.sqrt 3 / 2)).charpoly.map
          (algebraMap ℝ ℂ)).roots, 0 < z.re) ∧
    (∀ (m : Fin 3 → ℝ), (∀ i, 0 < m i) →
      ∀ q₀ : Fin 3 → Fin 2 → ℝ,
        (∀ i j, i ≠ j → planarDist (q₀ i) (q₀ j) = 1) →
        (∀ c : Fin 2, ∑ i, m i * q₀ i c = 0) →
        threeBodyRotatingField m (Real.sqrt (∑ i, m i)) (q₀, 0) = 0 ∧
        (((∀ z ∈ ((LinearMap.charpoly
              (fderiv ℝ (threeBodyRotatingField m (Real.sqrt (∑ i, m i))) (q₀, 0) :
                ((Fin 3 → Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ)) →ₗ[ℝ]
                  ((Fin 3 → Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ)))).map
              (algebraMap ℝ ℂ)).roots, z.re = 0) ∧
          (∀ z ∈ ((LinearMap.charpoly
              (fderiv ℝ (threeBodyRotatingField m (Real.sqrt (∑ i, m i))) (q₀, 0) :
                ((Fin 3 → Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ)) →ₗ[ℝ]
                  ((Fin 3 → Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ)))).map
              (algebraMap ℝ ℂ)).roots,
            z ≠ 0 → z ≠ (Real.sqrt (∑ i, m i) : ℂ) * Complex.I →
            z ≠ -((Real.sqrt (∑ i, m i) : ℂ) * Complex.I) →
            ((LinearMap.charpoly
              (fderiv ℝ (threeBodyRotatingField m (Real.sqrt (∑ i, m i))) (q₀, 0) :
                ((Fin 3 → Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ)) →ₗ[ℝ]
                  ((Fin 3 → Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ)))).map
              (algebraMap ℝ ℂ)).roots.count z = 1)) ↔
          27 * (m 0 * m 1 + m 1 * m 2 + m 2 * m 0) < (∑ i, m i) ^ 2))

/-! ## Lagrange–Laplace -/

/-- **Laplace coefficient.**
$b_s^{(l)}(\alpha) = \frac{1}{\pi}\int_0^{2\pi}\frac{\cos(l\psi)}{\Delta^s}\,d\psi$ with
$\Delta = 1 - 2\alpha\cos\psi + \alpha^2$. -/
def laplaceCoeff (s : ℝ) (l : ℕ) (α : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
    Real.cos (l * ψ) / (1 - 2 * α * Real.cos ψ + α ^ 2) ^ s

/-- **Semi-major-axis ratio.** $\alpha_{jk} = \min(a_j, a_k)/\max(a_j, a_k)$. -/
def axisRatio {N : ℕ} (a : Fin N → ℝ) (j k : Fin N) : ℝ :=
  min (a j) (a k) / max (a j) (a k)

/-- **Exterior-perturber axis ratio.** $\bar\alpha_{jk} = \alpha_{jk}$ if $a_j < a_k$
(perturber exterior) and $\bar\alpha_{jk} = 1$ otherwise. -/
def axisRatioBar {N : ℕ} (a : Fin N → ℝ) (j k : Fin N) : ℝ :=
  if a j < a k then axisRatio a j k else 1

/-- **Secular eccentricity matrix.** With
$c_{jk} = \frac{n_j}{4}\frac{m_k}{M + m_j}\alpha_{jk}\bar\alpha_{jk}$:
$A_{jj} = \sum_{k \ne j} c_{jk} b_{3/2}^{(1)}(\alpha_{jk})$ and
$A_{jk} = -c_{jk} b_{3/2}^{(2)}(\alpha_{jk})$ for $j \ne k$. -/
def secularA {N : ℕ} (M : ℝ) (m a n : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun j k =>
    if j = k then
      n j / 4 * ∑ l ∈ Finset.univ.erase j,
        m l / (M + m j) * axisRatio a j l * axisRatioBar a j l *
          laplaceCoeff (3 / 2) 1 (axisRatio a j l)
    else
      -(n j / 4) * (m k / (M + m j)) * axisRatio a j k * axisRatioBar a j k *
        laplaceCoeff (3 / 2) 2 (axisRatio a j k)

/-- **Secular inclination matrix.** $B_{jj} = -A_{jj}$ and
$B_{jk} = c_{jk} b_{3/2}^{(1)}(\alpha_{jk})$ for $j \ne k$, with
$c_{jk} = \frac{n_j}{4}\frac{m_k}{M + m_j}\alpha_{jk}\bar\alpha_{jk}$. -/
def secularB {N : ℕ} (M : ℝ) (m a n : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun j k =>
    if j = k then -secularA M m a n j j
    else
      (n j / 4) * (m k / (M + m j)) * axisRatio a j k * axisRatioBar a j k *
        laplaceCoeff (3 / 2) 1 (axisRatio a j k)

/-- **Circular angular momenta.** $\Lambda_j = m_j n_j a_j^2$. -/
def secularLambda {N : ℕ} (m a n : Fin N → ℝ) (j : Fin N) : ℝ := m j * n j * a j ^ 2

/-- **Lagrange–Laplace secular stability theorem.**
For planets of masses $m_j > 0$ with distinct semi-major axes $a_j > 0$ and mean motions
$n_j > 0$, $n_j^2 a_j^3 = G(M + m_j)$, the Lagrange–Laplace system
$\dot h = Ak$, $\dot k = -Ah$, $\dot p = Bq$, $\dot q = -Bp$ satisfies:
1. $\Lambda A$ and $\Lambda B$ are symmetric, $A$ and $B$ have real eigenvalues $g$, $s$,
   and every solution is $h_j = \sum_k e_{jk}\sin(g_k t + \beta_k)$,
   $k_j = \sum_k e_{jk}\cos(g_k t + \beta_k)$, and likewise for $(p, q)$ with frequencies
   $s_k$;
2. $\sum_j \Lambda_j(h_j^2 + k_j^2)$ and $\sum_j \Lambda_j(p_j^2 + q_j^2)$ are conserved;
3. $e_j(t)^2 \le \Lambda_j^{-1}\sum_k \Lambda_k e_k(0)^2$ and
   $I_j(t)^2 \le \Lambda_j^{-1}\sum_k \Lambda_k I_k(0)^2$ for all $t$, where
   $e_j^2 = h_j^2 + k_j^2$ and $I_j^2 = p_j^2 + q_j^2$.

Sources: J.-L. Lagrange, Nouveaux Mémoires de l'Académie Royale des Sciences de Berlin
(1776); P.-S. Laplace, Mémoires de l'Académie Royale des Sciences de Paris (1784);
C. D. Murray and S. F. Dermott, *Solar System Dynamics* (1999); S. Tremaine, *Dynamics
of Planetary Systems*, Princeton University Press (2023). -/
public theorem_wanted lagrange_laplace_secular_stability {N : ℕ} (G M : ℝ)
    (m a n : Fin N → ℝ) (hG : 0 < G) (hM : 0 < M) (hm : ∀ j, 0 < m j) (ha : ∀ j, 0 < a j)
    (hinj : Function.Injective a) (hn : ∀ j, 0 < n j)
    (hkep : ∀ j, n j ^ 2 * a j ^ 3 = G * (M + m j)) :
    (Matrix.diagonal (secularLambda m a n) * secularA M m a n).IsSymm ∧
    (Matrix.diagonal (secularLambda m a n) * secularB M m a n).IsSymm ∧
    (∃ g : Fin N → ℝ, (secularA M m a n).charpoly = ∏ i, (X - C (g i)) ∧
      ∀ hv kv : ℝ → Fin N → ℝ,
        (∀ t, HasDerivAt hv (secularA M m a n *ᵥ kv t) t) →
        (∀ t, HasDerivAt kv (-(secularA M m a n *ᵥ hv t)) t) →
        ∃ (e : Fin N → Fin N → ℝ) (β : Fin N → ℝ), ∀ t j,
          hv t j = ∑ i, e j i * Real.sin (g i * t + β i) ∧
          kv t j = ∑ i, e j i * Real.cos (g i * t + β i)) ∧
    (∃ s : Fin N → ℝ, (secularB M m a n).charpoly = ∏ i, (X - C (s i)) ∧
      ∀ pv qv : ℝ → Fin N → ℝ,
        (∀ t, HasDerivAt pv (secularB M m a n *ᵥ qv t) t) →
        (∀ t, HasDerivAt qv (-(secularB M m a n *ᵥ pv t)) t) →
        ∃ (I : Fin N → Fin N → ℝ) (β : Fin N → ℝ), ∀ t j,
          pv t j = ∑ i, I j i * Real.sin (s i * t + β i) ∧
          qv t j = ∑ i, I j i * Real.cos (s i * t + β i)) ∧
    (∀ hv kv pv qv : ℝ → Fin N → ℝ,
      (∀ t, HasDerivAt hv (secularA M m a n *ᵥ kv t) t) →
      (∀ t, HasDerivAt kv (-(secularA M m a n *ᵥ hv t)) t) →
      (∀ t, HasDerivAt pv (secularB M m a n *ᵥ qv t) t) →
      (∀ t, HasDerivAt qv (-(secularB M m a n *ᵥ pv t)) t) →
      ∀ t,
        ∑ j, secularLambda m a n j * (hv t j ^ 2 + kv t j ^ 2) =
          ∑ j, secularLambda m a n j * (hv 0 j ^ 2 + kv 0 j ^ 2) ∧
        ∑ j, secularLambda m a n j * (pv t j ^ 2 + qv t j ^ 2) =
          ∑ j, secularLambda m a n j * (pv 0 j ^ 2 + qv 0 j ^ 2) ∧
        ∀ j,
          hv t j ^ 2 + kv t j ^ 2 ≤ (secularLambda m a n j)⁻¹ *
            ∑ i, secularLambda m a n i * (hv 0 i ^ 2 + kv 0 i ^ 2) ∧
          pv t j ^ 2 + qv t j ^ 2 ≤ (secularLambda m a n j)⁻¹ *
            ∑ i, secularLambda m a n i * (pv 0 i ^ 2 + qv 0 i ^ 2))

/-! ## Poisson -/

/-- **Coordinate partial derivative.** Partial derivative of $f\colon\mathbb{R}^N \to \mathbb{R}$
in coordinate $j$ at $x$: the derivative of
$s \mapsto f(x_1, \dots, x_{j-1}, s, x_{j+1}, \dots, x_N)$ at $s = x_j$. -/
def partialCoord {N : ℕ} (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) (j : Fin N) : ℝ :=
  deriv (fun s => f (Function.update x j s)) (x j)

/-- **Integer combination.** $k\cdot\lambda = \sum_j k_j\lambda_j$. -/
def intDot {N : ℕ} (k : Fin N → ℤ) (x : Fin N → ℝ) : ℝ := ∑ j, (k j : ℝ) * x j

/-- **Disturbing function as a Fourier series.** Finite Fourier series in the mean
longitudes $\lambda$,
$\mathcal{R} = \sum_{k \in S}(C^c_k\cos(k\cdot\lambda) + C^s_k\sin(k\cdot\lambda))$, a function of
$(\Lambda, \lambda, \xi, \eta)$ with coefficients $C^c_k$, $C^s_k$ depending on the circular
actions $\Lambda$ and the secular variables $(\xi, \eta)$. -/
def disturbingFn {N d : ℕ} (S : Finset (Fin N → ℤ))
    (Cc Cs : (Fin N → ℤ) → (Fin N → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (Λ lam : Fin N → ℝ) (ξ η : Fin d → ℝ) : ℝ :=
  ∑ k ∈ S, (Cc k Λ ξ η * Real.cos (intDot k lam) + Cs k Λ ξ η * Real.sin (intDot k lam))

/-- **Keplerian mean motion in Delaunay actions.**
$n_j(\Lambda) = G^2M^2\mu_j^3/\Lambda_j^3$, with Delaunay actions
$\Lambda_j = \mu_j\sqrt{GMa_j}$. -/
def keplerMeanMotion {N : ℕ} (G M : ℝ) (μ Λ : Fin N → ℝ) (j : Fin N) : ℝ :=
  G ^ 2 * M ^ 2 * μ j ^ 3 / Λ j ^ 3

/-- **Semi-major axis from the Delaunay action.** $a_j = \Lambda_j^2/(\mu_j^2 GM)$. -/
def semiMajorOfAction {N : ℕ} (G M : ℝ) (μ Λ : Fin N → ℝ) (j : Fin N) : ℝ :=
  Λ j ^ 2 / (μ j ^ 2 * G * M)

/-- **Canonical planetary equations.** Planetary equations of motion in canonical
Delaunay–Poincaré variables $(\Lambda, \lambda, \xi, \eta)$ for the Hamiltonian
$-\sum_j G^2M^2\mu_j^3/(2\Lambda_j^2) - \varepsilon\mathcal{R}$:
$\dot\Lambda_j = \varepsilon\,\partial\mathcal{R}/\partial\lambda_j$,
$\dot\lambda_j = n_j(\Lambda) - \varepsilon\,\partial\mathcal{R}/\partial\Lambda_j$,
$\dot\xi_i = -\varepsilon\,\partial\mathcal{R}/\partial\eta_i$,
$\dot\eta_i = \varepsilon\,\partial\mathcal{R}/\partial\xi_i$. Since
$\dot a_j = \frac{2\Lambda_j}{\mu_j^2 GM}\dot\Lambda_j$, the first equation is Lagrange's
equation $\dot a_j = \frac{2}{n_j a_j}\partial\mathcal{R}_j/\partial\lambda_j$ with
$\mathcal{R}_j = \varepsilon\mathcal{R}/\mu_j$. -/
def planetaryField {N d : ℕ} (G M : ℝ) (μ : Fin N → ℝ) (S : Finset (Fin N → ℤ))
    (Cc Cs : (Fin N → ℤ) → (Fin N → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (ε : ℝ)
    (x : (Fin N → ℝ) × (Fin N → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin N → ℝ) × (Fin N → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) :=
  (fun j => ε * partialCoord (fun l => disturbingFn S Cc Cs x.1 l x.2.2.1 x.2.2.2) x.2.1 j,
   fun j => keplerMeanMotion G M μ x.1 j -
     ε * partialCoord (fun L => disturbingFn S Cc Cs L x.2.1 x.2.2.1 x.2.2.2) x.1 j,
   fun i => -(ε * partialCoord (fun e => disturbingFn S Cc Cs x.1 x.2.1 x.2.2.1 e) x.2.2.2 i),
   fun i => ε * partialCoord (fun c => disturbingFn S Cc Cs x.1 x.2.1 c x.2.2.2) x.2.2.1 i)

/-- **Finite sum of periodic terms.** $f$ is a finite sum of purely periodic terms (a
constant allowed):
$f(t) = c_0 + \sum_{\omega \in F}(c_\omega\cos(\omega t) + d_\omega\sin(\omega t))$
with every $\omega \in F$ nonzero. -/
def IsPeriodicSum (f : ℝ → ℝ) : Prop :=
  ∃ (F : Finset ℝ) (c₀ : ℝ) (c d : ℝ → ℝ), (∀ ω ∈ F, ω ≠ 0) ∧
    ∀ t, f t = c₀ + ∑ ω ∈ F, (c ω * Real.cos (ω * t) + d ω * Real.sin (ω * t))

/-- **Zero-mean trigonometric polynomial.**
$f(t) = \sum_{\omega \in F}(c_\omega\cos(\omega t) + d_\omega\sin(\omega t))$ with every
$\omega \in F$ nonzero. -/
def IsZeroMeanTrig (f : ℝ → ℝ) : Prop :=
  ∃ (F : Finset ℝ) (c d : ℝ → ℝ), (∀ ω ∈ F, ω ≠ 0) ∧
    ∀ t, f t = ∑ ω ∈ F, (c ω * Real.cos (ω * t) + d ω * Real.sin (ω * t))

/-- **Poisson's theorem on the secular invariance of planetary semi-major axes.**
Consider $N$ planets of masses $\varepsilon\mu_j$ ($\mu_j > 0$) about a star of mass $M$, in
the canonical form of Lagrange's planetary equations, with a disturbing function that is
a finite Fourier series in the mean longitudes with $C^3$ coefficients. Let
$x_\varepsilon(t)$ be the solution family with an $\varepsilon$-independent initial state
$x_0$ (with actions $\Lambda^0$, $\Lambda^0_j > 0$), $C^3$ on an open set containing
$\{0\}\times\mathbb{R}$, and write
$a_j(t) = a_j^{(0)} + \varepsilon a_j^{(1)}(t) + \varepsilon^2 a_j^{(2)}(t) + O(\varepsilon^3)$
with $a_j^{(1)} = \partial_\varepsilon a_j|_{\varepsilon=0}$ and
$a_j^{(2)} = \frac{1}{2}\partial_\varepsilon^2 a_j|_{\varepsilon=0}$. Assume the unperturbed
mean motions $n^0 = n(\Lambda^0)$ are non-resonant on every integer vector occurring to
second order ($k$, $k + k'$, $k - k'$ for $k, k' \in S$). Then:
1. (Lagrange) $a_j^{(1)}$ is a finite sum of purely periodic terms (no secular term);
2. (Poisson) $a_j^{(2)} = P + tQ$ with $P$ purely periodic and $Q$ a zero-mean
   trigonometric polynomial: it contains no pure secular term $ct$, $c \ne 0$.

Sources: S. D. Poisson, *Mémoire sur les inégalités séculaires des moyens mouvements des
planètes*, Journal de l'École Polytechnique (1809); J.-L. Lagrange, Nouveaux Mémoires de
l'Académie Royale des Sciences de Berlin (1776); C. D. Murray and S. F. Dermott,
*Solar System Dynamics* (1999). -/
public theorem_wanted poisson_secular_invariance_semimajor_axes {N d : ℕ} (G M : ℝ)
    (μ : Fin N → ℝ) (S : Finset (Fin N → ℤ))
    (Cc Cs : (Fin N → ℤ) → (Fin N → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (hG : 0 < G) (hM : 0 < M) (hμ : ∀ j, 0 < μ j)
    (hCc : ∀ k, ContDiff ℝ 3
      (fun p : (Fin N → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) => Cc k p.1 p.2.1 p.2.2))
    (hCs : ∀ k, ContDiff ℝ 3
      (fun p : (Fin N → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) => Cs k p.1 p.2.1 p.2.2))
    (x₀ : (Fin N → ℝ) × (Fin N → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) (hΛ : ∀ j, 0 < x₀.1 j)
    (hnr : ∀ k ∈ S, ∀ k' ∈ S,
      (k ≠ 0 → intDot k (keplerMeanMotion G M μ x₀.1) ≠ 0) ∧
      (k + k' ≠ 0 → intDot (k + k') (keplerMeanMotion G M μ x₀.1) ≠ 0) ∧
      (k - k' ≠ 0 → intDot (k - k') (keplerMeanMotion G M μ x₀.1) ≠ 0))
    (sol : ℝ → ℝ → (Fin N → ℝ) × (Fin N → ℝ) × (Fin d → ℝ) × (Fin d → ℝ))
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) (hU0 : ∀ t, ((0 : ℝ), t) ∈ U)
    (hsmooth : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => sol p.1 p.2) U)
    (hode : ∀ p ∈ U,
      HasDerivAt (sol p.1) (planetaryField G M μ S Cc Cs p.1 (sol p.1 p.2)) p.2)
    (hinit : ∀ ε, (ε, (0 : ℝ)) ∈ U → sol ε 0 = x₀) :
    ∀ j : Fin N,
      IsPeriodicSum (fun t => deriv (fun ε => semiMajorOfAction G M μ (sol ε t).1 j) 0) ∧
      ∃ P Q : ℝ → ℝ, IsPeriodicSum P ∧ IsZeroMeanTrig Q ∧
        ∀ t, iteratedDeriv 2 (fun ε => semiMajorOfAction G M μ (sol ε t).1 j) 0 / 2 =
          P t + t * Q t

/-! ## von Zeipel–Lidov–Kozai -/

/-- **Quadrupole prefactor.** $C_q = Gm'a^2/(16a'^3(1 - e'^2)^{3/2})$. -/
def lkQuadCoeff (G m' a a' e' : ℝ) : ℝ :=
  G * m' * a ^ 2 / (16 * a' ^ 3 * (1 - e' ^ 2) ^ ((3 : ℝ) / 2))

/-- **Doubly averaged quadrupole potential.** In terms of $e^2$, $\cos^2 i$ and
$\omega$: $-C_q\left[(2 + 3e^2)(3\cos^2 i - 1) + 15e^2\sin^2 i\cos 2\omega\right]$. -/
def lkPotentialCore (Cq e2 c2 ω : ℝ) : ℝ :=
  -Cq * ((2 + 3 * e2) * (3 * c2 - 1) + 15 * e2 * (1 - c2) * Real.cos (2 * ω))

/-- **Secular potential.** The secular potential $\langle\Phi\rangle(e, i, \omega)$ of
the test-particle hierarchical problem. -/
def lkSecularPotential (Cq e i ω : ℝ) : ℝ :=
  lkPotentialCore Cq (e ^ 2) (Real.cos i ^ 2) ω

/-- **Secular potential in Delaunay variables.** $\langle\Phi\rangle$ in Delaunay
variables $(g = \omega, G, H)$ with $L = \sqrt{Gm_0 a}$: $e^2 = 1 - (G/L)^2$,
$\cos i = H/G$. -/
def lkDelaunayHamiltonian (Cq L g Gd Hd : ℝ) : ℝ :=
  lkPotentialCore Cq (1 - (Gd / L) ^ 2) ((Hd / Gd) ^ 2) g

/-- **Reduced quadrupole Hamiltonian.** Reduced Hamiltonian in nonsingular variables
$x = \sqrt{2P}\cos\omega$, $y = \sqrt{2P}\sin\omega$, $P = L - G$, at fixed $\Theta = H/L$:
with $j = 1 - (x^2 + y^2)/(2L) = \sqrt{1 - e^2}$, $e^2 = 1 - j^2$,
$\cos^2 i = \Theta^2/j^2$ and $e^2\cos 2\omega = (1 + j)(x^2 - y^2)/(2L)$,
$K = -C_q\left[(2 + 3e^2)(3\cos^2 i - 1) + 15(1 - \cos^2 i)(1 + j)(x^2 - y^2)/(2L)\right]$. -/
def lkReducedHamiltonian (Cq L Θ x y : ℝ) : ℝ :=
  -Cq * ((2 + 3 * (1 - (1 - (x ^ 2 + y ^ 2) / (2 * L)) ^ 2)) *
      (3 * (Θ ^ 2 / (1 - (x ^ 2 + y ^ 2) / (2 * L)) ^ 2) - 1) +
    15 * (1 - Θ ^ 2 / (1 - (x ^ 2 + y ^ 2) / (2 * L)) ^ 2) *
      (2 - (x ^ 2 + y ^ 2) / (2 * L)) * (x ^ 2 - y ^ 2) / (2 * L))

/-- **Eccentricity of a reduced state.** $e = \sqrt{1 - j^2}$ with
$j = 1 - (x^2 + y^2)/(2L)$. -/
def lkEcc (L x y : ℝ) : ℝ := Real.sqrt (1 - (1 - (x ^ 2 + y ^ 2) / (2 * L)) ^ 2)

/-- **Reduced Hamiltonian vector field.** $\dot x = \partial K/\partial y$,
$\dot y = -\partial K/\partial x$. -/
def lkReducedField (Cq L Θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (deriv (fun v => lkReducedHamiltonian Cq L Θ p.1 v) p.2,
   -deriv (fun u => lkReducedHamiltonian Cq L Θ u p.2) p.1)

/-- **Linearization at the circular orbit.** Linearization of the reduced field at the
circular orbit $x = y = 0$: the matrix with rows $(K_{xy}, K_{yy})$ and
$(-K_{xx}, -K_{yx})$, evaluated at the origin. -/
def lkCircularLinearization (Cq L Θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![deriv (fun u => deriv (fun v => lkReducedHamiltonian Cq L Θ u v) 0) 0,
     deriv (fun v => deriv (fun w => lkReducedHamiltonian Cq L Θ 0 w) v) 0;
     -deriv (fun u => deriv (fun w => lkReducedHamiltonian Cq L Θ w 0) u) 0,
     -deriv (fun v => deriv (fun u => lkReducedHamiltonian Cq L Θ u v) 0) 0]

/-- **von Zeipel–Lidov–Kozai hierarchical three-body oscillation theorem.**
With $C_q > 0$, $L > 0$ and the quadrupole doubly averaged potential $\langle\Phi\rangle$:
1. along every solution of the Delaunay equations
   $\dot g = \partial\langle\Phi\rangle/\partial G$,
   $\dot G = -\partial\langle\Phi\rangle/\partial g$,
   $\dot h = \partial\langle\Phi\rangle/\partial H$,
   $\dot H = -\partial\langle\Phi\rangle/\partial h = 0$
   (with $0 < |H| < G < L$), $\langle\Phi\rangle$ and $\Theta = \sqrt{1 - e^2}\cos i = H/L$
   are conserved ($a$ is constant by construction);
2. for $\Theta^2 < 1$ the circular orbit is an equilibrium of the reduced system, linearly
   unstable iff $\Theta^2 < 3/5$, i.e. iff $i_c < i < 180^\circ - i_c$, with
   $i_c = \arccos\sqrt{3/5}$;
3. for $0 < \Theta^2 < 3/5$ (the limit $e \to 0^+$ at $\cos i_0 = \Theta$), the trajectories
   on the level of the circular orbit have $e \le e_{\max} = \sqrt{1 - \frac{5}{3}\Theta^2}$,
   reach $e_{\max}$ only at $\omega = 90^\circ$ or $270^\circ$ ($x = 0$), and such an orbit
   leaving and returning to $e \to 0$ attains $e_{\max}$;
4. for $0 < \Theta^2 < 3/5$ there are equilibria at $\omega = 90^\circ, 270^\circ$ with
   $\cos^2 i = \frac{3}{5}(1 - e^2)$, strict local extrema of the reduced Hamiltonian,
   around which $\omega$ librates.
($\Theta = 0$ is excluded in 3–4 because there $e_{\max} = 1$, the singular radial orbit.)

Sources: H. von Zeipel, Astronomische Nachrichten (1910); M. L. Lidov, Planetary and
Space Science (1962); Y. Kozai, *Secular perturbations of asteroids with high
inclination and eccentricity*, The Astronomical Journal (1962); S. Tremaine,
*Dynamics of Planetary Systems* (2023). -/
public theorem_wanted von_zeipel_lidov_kozai_oscillation_theorem
    (G m₀ m' a a' e' : ℝ) (hG : 0 < G) (hm₀ : 0 < m₀) (hm' : 0 < m') (ha : 0 < a)
    (haa : a < a') (he' : 0 ≤ e' ∧ e' < 1) :
    (∀ e i ω : ℝ, 0 ≤ e → e < 1 →
      lkSecularPotential (lkQuadCoeff G m' a a' e') e i ω =
        lkDelaunayHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) ω
          (Real.sqrt (G * m₀ * a) * Real.sqrt (1 - e ^ 2))
          (Real.sqrt (G * m₀ * a) * Real.sqrt (1 - e ^ 2) * Real.cos i)) ∧
    (∀ g Gd h Hd : ℝ → ℝ,
      (∀ t, 0 < |Hd t| ∧ |Hd t| < Gd t ∧ Gd t < Real.sqrt (G * m₀ * a)) →
      (∀ t, HasDerivAt g (deriv (fun s => lkDelaunayHamiltonian (lkQuadCoeff G m' a a' e')
          (Real.sqrt (G * m₀ * a)) (g t) s (Hd t)) (Gd t)) t) →
      (∀ t, HasDerivAt Gd (-deriv (fun s => lkDelaunayHamiltonian (lkQuadCoeff G m' a a' e')
          (Real.sqrt (G * m₀ * a)) s (Gd t) (Hd t)) (g t)) t) →
      (∀ t, HasDerivAt h (deriv (fun s => lkDelaunayHamiltonian (lkQuadCoeff G m' a a' e')
          (Real.sqrt (G * m₀ * a)) (g t) (Gd t) s) (Hd t)) t) →
      (∀ t, HasDerivAt Hd 0 t) →
      ∀ t, lkDelaunayHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a))
          (g t) (Gd t) (Hd t) =
        lkDelaunayHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a))
          (g 0) (Gd 0) (Hd 0) ∧
        Hd t / Real.sqrt (G * m₀ * a) = Hd 0 / Real.sqrt (G * m₀ * a)) ∧
    (∀ Θ : ℝ, Θ ^ 2 < 1 →
      lkReducedField (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) Θ (0, 0) = 0 ∧
      ((∃ z ∈ ((lkCircularLinearization (lkQuadCoeff G m' a a' e')
          (Real.sqrt (G * m₀ * a)) Θ).charpoly.map (algebraMap ℝ ℂ)).roots, 0 < z.re) ↔
        Θ ^ 2 < 3 / 5)) ∧
    (∀ i : ℝ, 0 ≤ i → i ≤ Real.pi →
      (Real.cos i ^ 2 < 3 / 5 ↔
        Real.arccos (Real.sqrt (3 / 5)) < i ∧ i < Real.pi - Real.arccos (Real.sqrt (3 / 5)))) ∧
    (∀ Θ : ℝ, Θ ≠ 0 → Θ ^ 2 < 3 / 5 →
      (∀ x y : ℝ, |Θ| < 1 - (x ^ 2 + y ^ 2) / (2 * Real.sqrt (G * m₀ * a)) →
        lkReducedHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) Θ x y =
          lkReducedHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) Θ 0 0 →
        lkEcc (Real.sqrt (G * m₀ * a)) x y ≤ Real.sqrt (1 - 5 / 3 * Θ ^ 2) ∧
        (lkEcc (Real.sqrt (G * m₀ * a)) x y = Real.sqrt (1 - 5 / 3 * Θ ^ 2) → x = 0)) ∧
      (∃ p : ℝ → ℝ × ℝ,
        (∀ t, HasDerivAt p (lkReducedField (lkQuadCoeff G m' a a' e')
          (Real.sqrt (G * m₀ * a)) Θ (p t)) t) ∧
        (∀ t, |Θ| < 1 - ((p t).1 ^ 2 + (p t).2 ^ 2) / (2 * Real.sqrt (G * m₀ * a))) ∧
        (∀ t, p t ≠ 0) ∧
        (∀ t, lkReducedHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) Θ
            (p t).1 (p t).2 =
          lkReducedHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) Θ 0 0) ∧
        Tendsto (fun t => lkEcc (Real.sqrt (G * m₀ * a)) (p t).1 (p t).2) atTop (nhds 0) ∧
        Tendsto (fun t => lkEcc (Real.sqrt (G * m₀ * a)) (p t).1 (p t).2) atBot (nhds 0) ∧
        ∃ t₀, (p t₀).1 = 0 ∧
          lkEcc (Real.sqrt (G * m₀ * a)) (p t₀).1 (p t₀).2 = Real.sqrt (1 - 5 / 3 * Θ ^ 2)) ∧
      ∃ y₀ : ℝ, 0 < y₀ ∧
        |Θ| < 1 - y₀ ^ 2 / (2 * Real.sqrt (G * m₀ * a)) ∧
        Θ ^ 2 / (1 - lkEcc (Real.sqrt (G * m₀ * a)) 0 y₀ ^ 2) =
          3 / 5 * (1 - lkEcc (Real.sqrt (G * m₀ * a)) 0 y₀ ^ 2) ∧
        ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
          lkReducedField (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) Θ
            (0, σ * y₀) = 0 ∧
          ∃ δ > 0,
            (∀ x y : ℝ, (x, y) ≠ (0, σ * y₀) → |x| < δ → |y - σ * y₀| < δ →
              lkReducedHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) Θ x y <
                lkReducedHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) Θ
                  0 (σ * y₀)) ∨
            (∀ x y : ℝ, (x, y) ≠ (0, σ * y₀) → |x| < δ → |y - σ * y₀| < δ →
              lkReducedHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) Θ
                  0 (σ * y₀) <
                lkReducedHamiltonian (lkQuadCoeff G m' a a' e') (Real.sqrt (G * m₀ * a)) Θ x y))

/-! ## Gladman / Marchal–Bozis Hill stability -/

/-- **Euclidean distance in three dimensions.** $\sqrt{\sum_i(u_i - v_i)^2}$ in
$\mathbb{R}^3$. -/
def dist3 (u v : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ i, (u i - v i) ^ 2)

/-- **Barycentric moment of inertia.** $I = \frac{1}{M}\sum_{i<j} m_i m_j r_{ij}^2$, where
$M = \sum_i m_i$. -/
def hillInertia (m : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (1 / (2 * ∑ i, m i)) * ∑ i, ∑ j, m i * m j * dist3 (q i) (q j) ^ 2

/-- **Force function.** $U = G\sum_{i<j} m_i m_j/r_{ij}$. -/
def hillForceFn (G : ℝ) (m : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (G / 2) * ∑ i, ∑ j ∈ Finset.univ.erase i, m i * m j / dist3 (q i) (q j)

/-- **Barycentric energy.** $h = \sum_i m_i|v_i|^2/2 - U$. -/
def hillEnergy (G : ℝ) (m : Fin 3 → ℝ) (q v : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i, m i * (∑ c, v i c ^ 2) / 2 - hillForceFn G m q

/-- **Squared angular momentum.** Squared magnitude $c^2$ of the angular momentum
$\sum_i m_i\,q_i\times v_i$. -/
def hillAngMomSq (m : Fin 3 → ℝ) (q v : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ c, (∑ i, m i * crossProduct (q i) (v i) c) ^ 2

/-- **Newtonian acceleration.** $\sum_{j \ne i} Gm_j(q_j - q_i)/r_{ij}^3$ of body $i$. -/
def hillAccel (G : ℝ) (m : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) (i : Fin 3) : Fin 3 → ℝ :=
  fun c => ∑ j ∈ Finset.univ.erase i, G * m j * (q j c - q i c) / dist3 (q j) (q i) ^ 3

/-- **Collinear moment of inertia.**
$\frac{1}{M}(m_0 m_1 r_{01}^2 + m_0 m_2 r_{02}^2 + m_1 m_2 r_{12}^2)$ for positions
$x_0, x_1, x_2$ on a line. -/
def collinearInertia (m : Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (m 0 * m 1 * (x 1 - x 0) ^ 2 + m 0 * m 2 * (x 2 - x 0) ^ 2 + m 1 * m 2 * (x 2 - x 1) ^ 2) /
    (∑ i, m i)

/-- **Collinear force function.** $G(m_0 m_1/r_{01} + m_0 m_2/r_{02} + m_1 m_2/r_{12})$. -/
def collinearForceFn (G : ℝ) (m : Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  G * (m 0 * m 1 / |x 1 - x 0| + m 0 * m 2 / |x 2 - x 0| + m 1 * m 2 / |x 2 - x 1|)

/-- **Critical Hill-stability value.**
$(c^2h)_{\mathrm{crit}} = -\frac{1}{2}\max(IU^2_{012}, IU^2_{102})$, using the larger of the
two collinear Euler values adjacent to the $(0, 1)$ binary ($x_0 < x_1 < x_2$ and
$x_1 < x_0 < x_2$), which isolates the $(0, 1)$-binary component in shape space. -/
def hillCritical (G : ℝ) (m : Fin 3 → ℝ) : ℝ :=
  -(1 / 2) * max
    (sInf ((fun x : Fin 3 → ℝ => collinearInertia m x * collinearForceFn G m x ^ 2) ''
      {x | x 0 < x 1 ∧ x 1 < x 2}))
    (sInf ((fun x : Fin 3 → ℝ => collinearInertia m x * collinearForceFn G m x ^ 2) ''
      {x | x 1 < x 0 ∧ x 0 < x 2}))

/-- **Sundman-accessible configurations.** For $c^2h = \kappa$: barycentric
collision-free configurations with $IU^2 \ge -2\kappa$. -/
def hillAccessible (G : ℝ) (m : Fin 3 → ℝ) (κ : ℝ) : Set (Fin 3 → Fin 3 → ℝ) :=
  {q | (∀ i j, i ≠ j → q i ≠ q j) ∧ (∀ c, ∑ i, m i * q i c = 0) ∧
    -2 * κ ≤ hillInertia m q * hillForceFn G m q ^ 2}

/-- **Gladman's initial angular momentum.** Circular coplanar initial angular momentum
$c = m_1\sqrt{Gm_0 a_1} + m_2\sqrt{Gm_0 a_2}$. -/
def gladmanAngMom (G m₀ m₁ m₂ a₁ a₂ : ℝ) : ℝ :=
  m₁ * Real.sqrt (G * m₀ * a₁) + m₂ * Real.sqrt (G * m₀ * a₂)

/-- **Gladman's initial energy.** Circular coplanar initial energy
$h = -Gm_0 m_1/(2a_1) - Gm_0 m_2/(2a_2)$. -/
def gladmanEnergy (G m₀ m₁ m₂ a₁ a₂ : ℝ) : ℝ :=
  -(G * m₀ * m₁ / (2 * a₁)) - G * m₀ * m₂ / (2 * a₂)

/-- **Gladman's Hill-stability theorem for two-planet systems.**
1. (Marchal–Bozis) For every collision-free barycentric solution of the three-body
   problem (star $0$, planets $1, 2$) with $h < 0$ and $c > 0$: $c^2h$ is conserved, the
   motion stays in the Sundman region $IU^2 \ge -2c^2h$; if $c^2h < (c^2h)_{\mathrm{crit}}$
   that region is disconnected (using the larger of the two Euler values adjacent to the
   $(0, 1)$ binary), and a motion starting in the $(0, 1)$-binary component remains in
   that component forever with $r_{12}^2 \ge \kappa I$ and $r_{02}^2 \ge \kappa I$ for a
   fixed $\kappa > 0$ (no close encounter of $m_2$ with $m_0$ or $m_1$).
2. (Gladman, using Gladman's leading-order heliocentric $c$ and $h$) For circular
   coplanar orbits $a_2 = a_1 + \Delta$ with $\mu_i = m_i/m_0$,
   $\mu_1 = s\rho$, $\mu_2 = s(1 - \rho)$ at fixed ratio, there is a critical separation
   $\Delta_{\mathrm{crit}}(s)$ with
   $c^2h < (c^2h)_{\mathrm{crit}} \iff \Delta > \Delta_{\mathrm{crit}}$ and
   $\Delta_{\mathrm{crit}}/a_1 = 2\cdot 3^{1/6}s^{1/3} + O(s^{2/3})$ as $s \to 0^+$, i.e. to
   leading order $\Delta > 2\sqrt{3}R_{H,m}$ with
   $R_{H,m} = \left(\frac{m_1 + m_2}{3m_0}\right)^{1/3}\frac{a_1 + a_2}{2}$.

Sources: C. Marchal and G. Bozis, *Hill stability and distance curves for the general
three-body problem*, Celestial Mechanics (1982); B. Gladman, *Dynamics of systems of two
close planets*, Icarus (1993); S. Tremaine, *Dynamics of Planetary Systems* (2023). -/
public theorem_wanted gladman_hill_stability_two_planet_systems
    (G : ℝ) (hG : 0 < G) (m : Fin 3 → ℝ) (hm : ∀ i, 0 < m i) :
    (∀ q v : ℝ → Fin 3 → Fin 3 → ℝ,
      (∀ t i j, i ≠ j → q t i ≠ q t j) →
      (∀ t c, ∑ i, m i * q t i c = 0) → (∀ t c, ∑ i, m i * v t i c = 0) →
      (∀ t i, HasDerivAt (fun s => q s i) (v t i) t) →
      (∀ t i, HasDerivAt (fun s => v s i) (hillAccel G m (q t) i) t) →
      hillEnergy G m (q 0) (v 0) < 0 → 0 < hillAngMomSq m (q 0) (v 0) →
      (∀ t, hillAngMomSq m (q t) (v t) * hillEnergy G m (q t) (v t) =
        hillAngMomSq m (q 0) (v 0) * hillEnergy G m (q 0) (v 0)) ∧
      (∀ t, q t ∈ hillAccessible G m
        (hillAngMomSq m (q 0) (v 0) * hillEnergy G m (q 0) (v 0))) ∧
      (hillAngMomSq m (q 0) (v 0) * hillEnergy G m (q 0) (v 0) < hillCritical G m →
        ¬ IsPreconnected (hillAccessible G m
          (hillAngMomSq m (q 0) (v 0) * hillEnergy G m (q 0) (v 0))) ∧
        ((∃ ε > 0, ∀ p ∈ hillAccessible G m
            (hillAngMomSq m (q 0) (v 0) * hillEnergy G m (q 0) (v 0)),
            dist3 (p 0) (p 1) < ε * min (dist3 (p 0) (p 2)) (dist3 (p 1) (p 2)) →
            p ∈ connectedComponentIn (hillAccessible G m
              (hillAngMomSq m (q 0) (v 0) * hillEnergy G m (q 0) (v 0))) (q 0)) →
          (∀ t, q t ∈ connectedComponentIn (hillAccessible G m
            (hillAngMomSq m (q 0) (v 0) * hillEnergy G m (q 0) (v 0))) (q 0)) ∧
          ∃ κ > 0, ∀ t, κ * hillInertia m (q t) ≤ dist3 (q t 1) (q t 2) ^ 2 ∧
            κ * hillInertia m (q t) ≤ dist3 (q t 0) (q t 2) ^ 2))) ∧
    (∀ (m₀ a₁ ρ : ℝ), 0 < m₀ → 0 < a₁ → 0 < ρ → ρ < 1 →
      ∃ s₀ > 0, ∃ Δc : ℝ → ℝ,
        (∀ s ∈ Ioo 0 s₀, ∀ Δ > 0,
          gladmanAngMom G m₀ (s * ρ * m₀) (s * (1 - ρ) * m₀) a₁ (a₁ + Δ) ^ 2 *
              gladmanEnergy G m₀ (s * ρ * m₀) (s * (1 - ρ) * m₀) a₁ (a₁ + Δ) <
            hillCritical G ![m₀, s * ρ * m₀, s * (1 - ρ) * m₀] ↔ Δc s < Δ) ∧
        ∃ K : ℝ, ∀ s ∈ Ioo 0 s₀,
          |Δc s / a₁ - 2 * (3 : ℝ) ^ ((1 : ℝ) / 6) * s ^ ((1 : ℝ) / 3)| ≤
            K * s ^ ((2 : ℝ) / 3))

/-! ## Nekhoroshev -/

/-- **Real point of complex space.** The embedding $I \mapsto (I_j)_j$ of $\mathbb{R}^n$
into $\mathbb{C}^n$. -/
def toComplexVec {n : ℕ} (I : Fin n → ℝ) : Fin n → ℂ := fun j => (I j : ℂ)

/-- **Complex action neighborhood.**
$\{I \in \mathbb{C}^n : \exists I_0 \in \overline{D},\ \forall j,\ |I_j - I_{0,j}| < r\}$. -/
def actionNbhd {n : ℕ} (D : Set (Fin n → ℝ)) (r : ℝ) : Set (Fin n → ℂ) :=
  {I | ∃ I₀ ∈ closure D, ∀ j, ‖I j - (I₀ j : ℂ)‖ < r}

/-- **Complex phase-space neighborhood.** Complex neighborhood of
$\overline{D}\times\mathbb{T}^n$: actions in the complex action neighborhood of radius $r$
and angles with $|\operatorname{Im}\varphi_j| < s$. -/
def phaseNbhd {n : ℕ} (D : Set (Fin n → ℝ)) (r s : ℝ) : Set ((Fin n → ℂ) × (Fin n → ℂ)) :=
  {z | z.1 ∈ actionNbhd D r ∧ ∀ j, |(z.2 j).im| < s}

/-- **Real integrable part.** Real restriction $h(I) = \operatorname{Re} h_{\mathbb{C}}(I)$
of the integrable part. -/
def realIntegrable {n : ℕ} (hC : (Fin n → ℂ) → ℂ) (I : Fin n → ℝ) : ℝ :=
  (hC (toComplexVec I)).re

/-- **Real perturbation.** Real restriction
$f(I, \varphi) = \operatorname{Re} f_{\mathbb{C}}(I, \varphi)$ of the perturbation. -/
def realPerturbation {n : ℕ} (fC : (Fin n → ℂ) → (Fin n → ℂ) → ℂ)
    (I φ : Fin n → ℝ) : ℝ :=
  (fC (toComplexVec I) (toComplexVec φ)).re

/-- **Nekhoroshev's exponential stability theorem (convex, hence steep, case).**
Let $D \subset \mathbb{R}^n$ be open and bounded and $H = h(I) + \varepsilon f(I, \varphi)$
with $h$, $f$ real analytic and bounded on a fixed complex neighborhood of
$\overline{D}\times\mathbb{T}^n$ (holomorphic extensions $h_{\mathbb{C}}$, $f_{\mathbb{C}}$ real
on real points, $f$ of period $2\pi$ in each angle, $|f_{\mathbb{C}}| \le 1$), and $h$ with
uniformly positive definite Hessian on $D$. Then there are
$\varepsilon_0, a, b, C, T_0 > 0$ depending only on $n$, $h$ and the analyticity domain
such that for $0 < \varepsilon < \varepsilon_0$ every solution of
$\dot I = -\varepsilon\,\partial f/\partial\varphi$,
$\dot\varphi = \partial h/\partial I + \varepsilon\,\partial f/\partial I$ whose initial
action is at distance at least $C\varepsilon^b$ from the complement of $D$ satisfies
$|I(t) - I(0)| \le C\varepsilon^b$ for $|t| \le T_0\exp((\varepsilon_0/\varepsilon)^a)$. (Its
extension to the properly degenerate planetary Hamiltonian, in Poincaré variables with
$\varepsilon$ the planet-to-star mass ratio, keeps semi-major axes near their initial
values over exponentially long times.)

Sources: N. N. Nekhoroshev, *An exponential estimate of the time of stability of
nearly-integrable Hamiltonian systems*, Russian Mathematical Surveys (1977);
S. Tremaine, *Dynamics of Planetary Systems* (2023). -/
public theorem_wanted nekhoroshev_exponential_stability_planetary {n : ℕ}
    (D : Set (Fin n → ℝ)) (hDo : IsOpen D) (hDb : Bornology.IsBounded D) (r s : ℝ)
    (hr : 0 < r) (hs : 0 < s) (hC : (Fin n → ℂ) → ℂ)
    (hhol : DifferentiableOn ℂ hC (actionNbhd D r))
    (hreal : ∀ I : Fin n → ℝ, (hC (toComplexVec I)).im = 0)
    (hbdd : ∃ B, ∀ I ∈ actionNbhd D r, ‖hC I‖ ≤ B)
    (hconvex : ∃ c > 0, ∀ I ∈ D, ∀ w : Fin n → ℝ,
      c * ∑ j, w j ^ 2 ≤ ∑ i, ∑ j,
        partialCoord (fun J => partialCoord (realIntegrable hC) J i) I j * w i * w j) :
    ∃ ε₀ > 0, ∃ a > 0, ∃ b > 0, ∃ C > 0, ∃ T₀ > 0,
      ∀ fC : (Fin n → ℂ) → (Fin n → ℂ) → ℂ,
        DifferentiableOn ℂ (fun z : (Fin n → ℂ) × (Fin n → ℂ) => fC z.1 z.2)
          (phaseNbhd D r s) →
        (∀ z ∈ phaseNbhd D r s, ‖fC z.1 z.2‖ ≤ 1) →
        (∀ I φ : Fin n → ℝ, (fC (toComplexVec I) (toComplexVec φ)).im = 0) →
        (∀ (I φ : Fin n → ℂ) (j : Fin n),
          fC I (Function.update φ j (φ j + 2 * Real.pi)) = fC I φ) →
        ∀ ε ∈ Ioo 0 ε₀, ∀ I φ : ℝ → Fin n → ℝ,
          (∀ t, HasDerivAt I
            (fun j => -(ε * partialCoord (realPerturbation fC (I t)) (φ t) j)) t) →
          (∀ t, HasDerivAt φ
            (fun j => partialCoord (realIntegrable hC) (I t) j +
              ε * partialCoord (fun J => realPerturbation fC J (φ t)) (I t) j) t) →
          (∀ y : Fin n → ℝ, dist y (I 0) < C * ε ^ b → y ∈ D) →
          ∀ t : ℝ, |t| ≤ T₀ * Real.exp ((ε₀ / ε) ^ a) → ‖I t - I 0‖ ≤ C * ε ^ b

end

end WantedExt.EarthScience.SecularResonantOrbitalStabilityWanted
