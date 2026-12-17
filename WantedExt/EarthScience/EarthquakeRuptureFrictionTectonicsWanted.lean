/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Earthquake rupture, friction and tectonics

Formal target statements for the Rice–Ruina critical stiffness of
rate-and-state friction, Kostrov's self-similar shear crack and seismic strain
summation, and the Davis–Suppe–Dahlen critical Coulomb wedge.
-/

set_option autoImplicit false

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.EarthquakeRuptureFrictionTectonicsWanted

noncomputable section

/-! ## Rate-and-state friction -/

-- Rate-and-state friction. The friction coefficient
-- $\mu_f(V, \theta) = \mu_0 + a \ln(V/V_0) + b \ln(V_0 \theta / D_c)$.
private def rsFriction (μ₀ a b V₀ Dc V θ : ℝ) : ℝ :=
  μ₀ + a * Real.log (V / V₀) + b * Real.log (V₀ * θ / Dc)

-- State evolution law. The state rate given by the aging law
-- $\dot\theta = 1 - V\theta/D_c$ when the slip flag is false, and by the slip law
-- $\dot\theta = -(V\theta/D_c) \ln(V\theta/D_c)$ when it is true.
private def stateRate (slip : Bool) (Dc V θ : ℝ) : ℝ :=
  if slip then -(V * θ / Dc) * Real.log (V * θ / Dc) else 1 - V * θ / Dc

-- Inertial spring-block system. The vector field in the variables
-- $X = (\delta - V_0 t, V, \theta)$ with mass $m > 0$: $\dot X_0 = V - V_0$,
-- $m \dot V = -k X_0 - \sigma \mu_f(V, \theta)$, and $\dot\theta$ given by the state
-- evolution law.
private def blockField (slip : Bool) (m k σ μ₀ a b V₀ Dc : ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![X 1 - V₀, (-k * X 0 - σ * rsFriction μ₀ a b V₀ Dc (X 1) (X 2)) / m,
    stateRate slip Dc (X 1) (X 2)]

-- Quasi-static spring-block system. The vector field for $m = 0$ in the
-- variables $Y = (V, \theta)$, obtained by differentiating the force balance
-- $k(V_0 t - \delta) = \sigma \mu_f$:
-- $\dot V = (V/a)\left((k/\sigma)(V_0 - V) - b \dot\theta/\theta\right)$, with
-- $\dot\theta$ given by the state evolution law.
private def quasiStaticField (slip : Bool) (k σ a b V₀ Dc : ℝ) (Y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Y 0 / a * (k / σ * (V₀ - Y 0) - b * stateRate slip Dc (Y 0) (Y 1) / Y 1),
    stateRate slip Dc (Y 0) (Y 1)]

-- Eigenvalue of a real matrix. A complex number $s$ is an eigenvalue of the
-- real square matrix $J$ when $\det(J - s I) = 0$ over $\mathbb{C}$.
private def IsEigenvalue {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (s : ℂ) : Prop :=
  (J.map (algebraMap ℝ ℂ) - s • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0

-- Linear asymptotic stability. Every eigenvalue of the real square matrix
-- $J$ has negative real part.
private def LinStable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ s, IsEigenvalue J s → s.re < 0

-- Linear instability. Some eigenvalue of the real square matrix $J$ has
-- positive real part.
private def LinUnstable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ s, IsEigenvalue J s ∧ 0 < s.re

/-- **Rice–Ruina critical stiffness for rate-and-state friction.**
With $\mathcal{M} = m V_0^2/(\sigma D_c)$, linearizing at steady sliding $V = V_0$,
$\theta = D_c/V_0$ (for either the aging or the slip law):
1. if $a \ge b$, steady sliding is linearly stable for every $k > 0$;
2. if $b > a$, it is stable for $k > k_c$ and unstable for $k < k_c$, with
   $k_c = \frac{\sigma(b - a)}{D_c}\left(1 + \frac{\mathcal{M}}{a}\right)$ (and
   $k_c = \sigma(b - a)/D_c$ when $m = 0$);
3. at $k = k_c$ there are eigenvalues $\pm i\omega_c$ with
   $\omega_c = (V_0/D_c)\sqrt{(k_c D_c/\sigma)/(\mathcal{M} + a)}$ (equal to
   $(V_0/D_c)\sqrt{(b - a)/a}$ when $m = 0$), and for $m > 0$ the third
   eigenvalue is negative.

Sources:
- J. H. Dieterich, Modeling of rock friction 1. Experimental results and constitutive equations,
  *Journal of Geophysical Research* 84(B5) (1979), pp. 2161–2168,
  [DOI:10.1029/jb084ib05p02161](https://doi.org/10.1029/jb084ib05p02161), credited for the rate- and
  state-dependent friction law in the setup, as presented in C. H. Scholz, *The Mechanics of
  Earthquakes and Faulting*, 2nd ed., Cambridge University Press (2002),
  [DOI:10.1017/CBO9780511818516](https://doi.org/10.1017/CBO9780511818516), Chapter 2 (Rock
  friction), pp. 53–100 (not read; unverified).
- A. Ruina, Slip instability and state variable friction laws, *Journal of Geophysical Research*
  88(B12) (1983), pp. 10359–10370,
  [DOI:10.1029/jb088ib12p10359](https://doi.org/10.1029/jb088ib12p10359), credited for the aging and
  slip laws in the setup and for items 1 and 2 in the quasi-static case $m=0$, as presented in
  C. H. Scholz, *The Mechanics of Earthquakes and Faulting*, 2nd ed., Cambridge University Press
  (2002), [DOI:10.1017/CBO9780511818516](https://doi.org/10.1017/CBO9780511818516), Chapter 2 (Rock
  friction), pp. 53–100 (not read; unverified).
- J. R. Rice and A. L. Ruina, Stability of steady frictional slipping, *Journal of Applied
  Mechanics* 50 (1983), pp. 343–349, [DOI:10.1115/1.3167042](https://doi.org/10.1115/1.3167042),
  credited for items 1 to 3, as presented in C. H. Scholz, *The Mechanics of Earthquakes and
  Faulting*, 2nd ed., Cambridge University Press (2002),
  [DOI:10.1017/CBO9780511818516](https://doi.org/10.1017/CBO9780511818516), Chapter 2 (Rock
  friction), pp. 53–100 (not read; unverified). -/
public theorem_wanted rice_ruina_rate_and_state_critical_stiffness
    (slip : Bool) (σ μ₀ a b V₀ Dc : ℝ) (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b)
    (hV₀ : 0 < V₀) (hDc : 0 < Dc) :
    let Jm : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun m k => LinearMap.toMatrix'
      (fderiv ℝ (blockField slip m k σ μ₀ a b V₀ Dc) ![-σ * μ₀ / k, V₀, Dc / V₀]).toLinearMap
    let J0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun k => LinearMap.toMatrix'
      (fderiv ℝ (quasiStaticField slip k σ a b V₀ Dc) ![V₀, Dc / V₀]).toLinearMap
    (∀ m k : ℝ, 0 < m → 0 < k →
      blockField slip m k σ μ₀ a b V₀ Dc ![-σ * μ₀ / k, V₀, Dc / V₀] = 0) ∧
    (∀ k : ℝ, 0 < k → quasiStaticField slip k σ a b V₀ Dc ![V₀, Dc / V₀] = 0) ∧
    (b ≤ a → (∀ m k : ℝ, 0 < m → 0 < k → LinStable (Jm m k)) ∧
      ∀ k : ℝ, 0 < k → LinStable (J0 k)) ∧
    (a < b →
      (∀ m : ℝ, 0 < m →
        let kc := σ * (b - a) / Dc * (1 + m * V₀ ^ 2 / (σ * Dc) / a)
        (∀ k, kc < k → LinStable (Jm m k)) ∧ (∀ k, 0 < k → k < kc → LinUnstable (Jm m k)) ∧
        let ωc := V₀ / Dc * Real.sqrt (kc * Dc / σ / (m * V₀ ^ 2 / (σ * Dc) + a))
        IsEigenvalue (Jm m kc) (Complex.I * ωc) ∧ IsEigenvalue (Jm m kc) (-(Complex.I * ωc)) ∧
        ∀ s, IsEigenvalue (Jm m kc) s → s ≠ Complex.I * ωc → s ≠ -(Complex.I * ωc) →
          s.im = 0 ∧ s.re < 0) ∧
      let kc0 := σ * (b - a) / Dc
      (∀ k, kc0 < k → LinStable (J0 k)) ∧ (∀ k, 0 < k → k < kc0 → LinUnstable (J0 k)) ∧
      let ωc0 := V₀ / Dc * Real.sqrt ((b - a) / a)
      IsEigenvalue (J0 kc0) (Complex.I * ωc0) ∧ IsEigenvalue (J0 kc0) (-(Complex.I * ωc0)))

/-! ## Kostrov crack and strain summation -/

-- Self-similar antiplane crack field. The function $w(x, y, t)$ is a
-- self-similar antiplane crack field with stress drop $\Delta\tau$ and rupture
-- speed $v$: it vanishes for $t \le 0$, is odd in $y$, is homogeneous of degree one
-- with at most linear growth, is continuous off the crack
-- $\{y = 0, |x| \le vt\}$, is $C^2$ off the crack and the S-wave cone
-- $x^2 + y^2 = \beta^2 t^2$ and solves $w_{tt} = \beta^2 (w_{xx} + w_{yy})$ there,
-- vanishes on $y = 0$ outside the crack, and has face traction
-- $\mu \, \partial_y w(x, 0^+, t) = -\Delta\tau$ for $|x| < vt$.
private def IsKostrovCrack (μ β v Δτ : ℝ) (w : ℝ → ℝ → ℝ → ℝ) : Prop :=
  let crack : Set (ℝ × ℝ × ℝ) := {p | p.2.1 = 0 ∧ 0 < p.2.2 ∧ |p.1| ≤ v * p.2.2}
  let cone : Set (ℝ × ℝ × ℝ) := {p | p.1 ^ 2 + p.2.1 ^ 2 = β ^ 2 * p.2.2 ^ 2}
  (∀ x y t, t ≤ 0 → w x y t = 0) ∧ (∀ x y t, w x (-y) t = -w x y t) ∧
  (∀ x y t (c : ℝ), 0 < c → w (c * x) (c * y) (c * t) = c * w x y t) ∧
  (∃ B : ℝ, ∀ x y t, |w x y t| ≤ B * (|x| + |y| + |t|)) ∧
  ContinuousOn (fun p : ℝ × ℝ × ℝ => w p.1 p.2.1 p.2.2) crackᶜ ∧
  ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ => w p.1 p.2.1 p.2.2) (crack ∪ cone)ᶜ ∧
  (∀ x y t, (x, y, t) ∉ crack ∪ cone →
    deriv (fun t' => deriv (fun t'' => w x y t'') t') t =
      β ^ 2 * (deriv (fun x' => deriv (fun x'' => w x'' y t) x') x +
        deriv (fun y' => deriv (fun y'' => w x y'' t) y') y)) ∧
  (∀ x t, 0 < t → v * t < |x| → w x 0 t = 0) ∧
  (∀ x t, 0 < t → |x| < v * t →
    Tendsto (fun y => μ * deriv (fun y' => w x y' t) y) (nhdsWithin 0 (Ioi 0)) (nhds (-Δτ)))

/-- **Kostrov self-similar shear crack and seismic strain summation.**
For shear modulus $\mu > 0$ and S-wave speed $\beta > 0$:
1. For $0 < v < \beta$ the self-similar antiplane crack problem has a unique
   solution; its slip is $D = C(v/\beta)(\Delta\tau/\mu)\sqrt{v^2 t^2 - x^2}$
   with a function $C$, positive on $(0,1)$, and $C \to 2$ (static crack) as
   $v \to 0$; the slip rate is
   $C(v/\beta)(\Delta\tau/\mu) \, v \, (1 - x^2/(vt)^2)^{-1/2}$, a
   function of $x/(vt)$, and the stress ahead of the tip has an
   inverse-square-root singularity (the circular three-dimensional analogue is
   not formalized here);
2. for faults with finite surface measures $d\Sigma_n$, integrable tangential
   slip $J$ and unit normals $\nu$ ($J \cdot \nu = 0$ and $|\nu| = 1$ almost
   everywhere), with $\nu$ almost everywhere strongly measurable for $d\Sigma_n$,
   in a region of volume $|V| > 0$, with moment tensors
   $M_{ij} = \mu \int (J_i \nu_j + J_j \nu_i) \, d\Sigma$, the average inelastic
   strain $|V|^{-1} \sum \int \tfrac{1}{2}(J_i \nu_j + J_j \nu_i) \, d\Sigma$
   equals $(2\mu|V|)^{-1} \sum_n M^{(n)}$ and is trace-free; its rate over a
   time span $T > 0$ is that divided by $T$.

Sources:
- B. V. Kostrov, Selfsimilar problems of propagation of shear cracks, *Journal of Applied
  Mathematics and Mechanics* 28 (1964), pp. 1077–1087,
  [DOI:10.1016/0021-8928(64)90010-3](https://doi.org/10.1016/0021-8928(64)90010-3), credited for the
  self-similar circular shear crack solution in item 1, as presented in K. Aki and P. G. Richards,
  *Quantitative Seismology*, 2nd ed., University Science Books (2002), §11.1, pp. 539–565
  (not read; unverified).
- B. V. Kostrov, Seismic moment and energy of earthquakes, and seismic flow of rock, *Izvestiya,
  Academy of Sciences, USSR, Physics of the Solid Earth* 1 (1974), pp. 13–21, credited for the
  volume-averaged seismic strain summation formula in item 2, as presented in C. H. Scholz, *The
  Mechanics of Earthquakes and Faulting*, 2nd ed., Cambridge University Press (2002),
  [DOI:10.1017/CBO9780511818516](https://doi.org/10.1017/CBO9780511818516), Chapter 6
  (Seismotectonics), pp. 300–350 (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002),
  §11.1, pp. 539–565, for item 1 (not read; unverified). -/
public theorem_wanted kostrov_self_similar_crack_and_seismic_strain
    (μ β : ℝ) (hμ : 0 < μ) (hβ : 0 < β) :
    (∃ C : ℝ → ℝ, (∀ r ∈ Ioo (0 : ℝ) 1, 0 < C r) ∧
      Tendsto C (nhdsWithin 0 (Ioi 0)) (nhds 2) ∧
      ∀ v Δτ : ℝ, 0 < v → v < β → 0 < Δτ →
        (∃! w : ℝ → ℝ → ℝ → ℝ, IsKostrovCrack μ β v Δτ w) ∧
        ∀ w, IsKostrovCrack μ β v Δτ w → ∀ x t : ℝ, 0 < t → |x| < v * t →
          Tendsto (fun y => w x y t - w x (-y) t) (nhdsWithin 0 (Ioi 0))
            (nhds (C (v / β) * (Δτ / μ) * Real.sqrt (v ^ 2 * t ^ 2 - x ^ 2))) ∧
          HasDerivAt (fun t' => C (v / β) * (Δτ / μ) * Real.sqrt (v ^ 2 * t' ^ 2 - x ^ 2))
            (C (v / β) * (Δτ / μ) * v / Real.sqrt (1 - x ^ 2 / (v * t) ^ 2)) t ∧
          ∃ Kt : ℝ, 0 < Kt ∧ Tendsto
            (fun x' => Real.sqrt (x' - v * t) * |μ * deriv (fun y => w x' y t) 0|)
            (nhdsWithin (v * t) (Ioi (v * t))) (nhds Kt)) ∧
    (∀ (N : ℕ) (dS : Fin N → Measure (Fin 3 → ℝ)) (J ν : Fin N → (Fin 3 → ℝ) → Fin 3 → ℝ)
      (Vol T : ℝ), 0 < Vol → 0 < T →
      (∀ n, IsFiniteMeasure (dS n)) →
      (∀ n i, Integrable (fun ξ => J n ξ i) (dS n)) →
      (∀ n, AEStronglyMeasurable (ν n) (dS n)) →
      (∀ n, ∀ᵐ ξ ∂(dS n), ∑ i, J n ξ i * ν n ξ i = 0 ∧ ∑ i, ν n ξ i ^ 2 = 1) →
      let M : Fin N → Fin 3 → Fin 3 → ℝ := fun n i j =>
        μ * ∫ ξ, J n ξ i * ν n ξ j + J n ξ j * ν n ξ i ∂(dS n)
      let ε : Fin 3 → Fin 3 → ℝ := fun i j =>
        (1 / Vol) * ∑ n, ∫ ξ, (J n ξ i * ν n ξ j + J n ξ j * ν n ξ i) / 2 ∂(dS n)
      (∀ i j, ε i j = 1 / (2 * μ * Vol) * ∑ n, M n i j) ∧ (∑ i, ε i i = 0) ∧
      ∀ i j, ε i j / T = 1 / (2 * μ * Vol * T) * ∑ n, M n i j)

/-! ## Critical Coulomb wedge -/

-- Dahlen angle. The angle
-- $\psi(x) = \tfrac{1}{2} \arcsin(\sin x / \sin\phi) - x/2$.
private def dahlenPsi (φ x : ℝ) : ℝ := Real.arcsin (Real.sin x / Real.sin φ) / 2 - x / 2

-- Wedge domain. The wedge $\{x > 0, \ -x \tan\alpha < z < x \tan\beta\}$,
-- with $x$ pointing landward and $z$ pointing down.
private def wedge (α β : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ -q.1 * Real.tan α < q.2 ∧ q.2 < q.1 * Real.tan β}

-- Critical Coulomb wedge stress field. The field
-- $S = (\sigma_{xx}, \sigma_{zz}, \sigma_{xz})$ (compression positive) is a
-- critical stress field of the noncohesive Coulomb wedge: it is $C^1$ near the
-- closed wedge; it is in equilibrium under gravity,
-- $\partial_x \sigma_{xx} + \partial_z \sigma_{xz} = 0$ and
-- $\partial_x \sigma_{xz} + \partial_z \sigma_{zz} = \rho g$; it is traction-free
-- on the surface $z = -x \tan\alpha$; it is at compressive Coulomb failure
-- everywhere for the effective stress with pore pressure $p = \lambda \rho g d$,
-- where $d = z + x \tan\alpha$ is the depth below the surface:
-- $\sqrt{\tfrac{1}{4}(\sigma'_{xx} - \sigma'_{zz})^2 + \sigma_{xz}^2}
-- = \tfrac{1}{2}(\sigma'_{xx} + \sigma'_{zz}) \sin\phi$ with
-- $\sigma'_{xx} \ge \sigma'_{zz}$; and it is on the verge of basal sliding,
-- $|\tau_b| = \mu_b (\sigma_n - \lambda_b \rho g d)$ on $z = x \tan\beta$.
private def IsCriticalWedge (ρg φ lam lamb μb α β : ℝ) (S : ℝ × ℝ → Fin 3 → ℝ) : Prop :=
  let d : ℝ × ℝ → ℝ := fun q => q.2 + q.1 * Real.tan α
  (∃ U, IsOpen U ∧ closure (wedge α β) \ {0} ⊆ U ∧ ContDiffOn ℝ 1 S U) ∧
  (∀ q ∈ wedge α β,
    deriv (fun x => S (x, q.2) 0) q.1 + deriv (fun z => S (q.1, z) 2) q.2 = 0 ∧
    deriv (fun x => S (x, q.2) 2) q.1 + deriv (fun z => S (q.1, z) 1) q.2 = ρg) ∧
  (∀ x : ℝ, 0 < x →
    let q : ℝ × ℝ := (x, -x * Real.tan α)
    Real.sin α * S q 0 + Real.cos α * S q 2 = 0 ∧
      Real.sin α * S q 2 + Real.cos α * S q 1 = 0) ∧
  (∀ q ∈ wedge α β,
    let sx := S q 0 - lam * ρg * d q
    let sz := S q 1 - lam * ρg * d q
    Real.sqrt (((sx - sz) / 2) ^ 2 + S q 2 ^ 2) = (sx + sz) / 2 * Real.sin φ ∧ sz ≤ sx) ∧
  (∀ x : ℝ, 0 < x →
    let q : ℝ × ℝ := (x, x * Real.tan β)
    let nx := -Real.sin β
    let nz := Real.cos β
    let tx := S q 0 * nx + S q 2 * nz
    let tz := S q 2 * nx + S q 1 * nz
    let σn := tx * nx + tz * nz
    |tx * nz - tz * nx| = μb * (σn - lamb * ρg * d q))

/-- **Davis–Suppe–Dahlen critical Coulomb wedge.**
For $\rho g > 0$, $0 < \phi < \pi/2$ and $0 \le \lambda < 1$, let
$\psi(x) = \tfrac{1}{2} \arcsin(\sin x / \sin\phi) - x/2$,
$\alpha' = \arctan(\tan\alpha/(1 - \lambda))$,
$\phi_b' = \arctan(\mu_b(1 - \lambda_b)/(1 - \lambda))$, $\psi_0 = \psi(\alpha')$
and $\psi_b = \psi(\phi_b')$. A critical stress field is a $C^1$ stress field in
gravitational equilibrium in the wedge, traction-free on its surface, at
Coulomb failure throughout for pore pressure $\lambda \rho g$ times depth, and on
the verge of basal sliding with friction $\mu_b$ and pore-pressure ratio
$\lambda_b$. Assuming $0 < \mu_b$, $0 \le \lambda_b < 1$,
$\mu_b(1 - \lambda_b) < (1 - \lambda)\tan\phi$, $|\tan\alpha| \le (1 - \lambda)\tan\phi$
and $\alpha, \beta \in (-\pi/2, \pi/2)$, and, for item 1, $0 < \alpha + \beta$:
1. the wedge admits a critical stress field iff $\alpha + \beta = \psi_b - \psi_0$,
   and every critical field is depth times a constant tensor;
2. (small angles)
   $\alpha + \beta = \frac{\beta + \mu_b(1 - \lambda_b)}{1 + (1 - \lambda)K} + o(|\beta| + \mu_b)$
   with $K = 2\sin\phi/(1 - \sin\phi)$, and $1 + K = (1 + \sin\phi)/(1 - \sin\phi)$;
3. raising $\lambda_b$ strictly lowers the critical taper $\psi_b - \psi_0$.

Sources:
- D. Davis, J. Suppe and F. A. Dahlen, Mechanics of fold-and-thrust belts and accretionary wedges,
  *Journal of Geophysical Research* 88(B2) (1983), pp. 1153–1172,
  [DOI:10.1029/jb088ib02p01153](https://doi.org/10.1029/jb088ib02p01153), section "Theoretical
  Estimation of Critical Taper", eqs. (17)–(18), p. 1159 (subaerial case $\rho_w=0$ for item 2), and
  Abstract, p. 1153 (for item 3).
- F. A. Dahlen, Noncohesive critical Coulomb wedges: an exact solution, *Journal of Geophysical
  Research* 89(B12) (1984), pp. 10125–10133,
  [DOI:10.1029/jb089ib12p10125](https://doi.org/10.1029/jb089ib12p10125), credited for item 1, as
  presented in F. A. Dahlen, Critical taper model of fold-and-thrust belts and accretionary wedges,
  *Annual Review of Earth and Planetary Sciences* 18 (1990), pp. 55–99,
  [DOI:10.1146/annurev.ea.18.050190.000415](https://doi.org/10.1146/annurev.ea.18.050190.000415),
  eqs. (68)–(78), pp. 76–78 (Dahlen 1984 not read; Dahlen 1990 eqs. (68)–(78), pp. 76–78 read
  first-hand on 2026-12-16). -/
public theorem_wanted davis_suppe_dahlen_critical_taper_wedge
    (ρg φ lam : ℝ) (hρg : 0 < ρg) (hφ : 0 < φ) (hφ2 : φ < Real.pi / 2)
    (hlam : 0 ≤ lam) (hlam1 : lam < 1) :
    let αp : ℝ → ℝ := fun α => Real.arctan (Real.tan α / (1 - lam))
    let φbp : ℝ → ℝ → ℝ := fun μb lamb => Real.arctan (μb * (1 - lamb) / (1 - lam))
    let K := 2 * Real.sin φ / (1 - Real.sin φ)
    (∀ μb lamb α β : ℝ, 0 < μb → 0 ≤ lamb → lamb < 1 →
      μb * (1 - lamb) < (1 - lam) * Real.tan φ →
      |Real.tan α| ≤ (1 - lam) * Real.tan φ →
      -(Real.pi / 2) < α → α < Real.pi / 2 → -(Real.pi / 2) < β → β < Real.pi / 2 →
      0 < α + β →
      ((∃ S, IsCriticalWedge ρg φ lam lamb μb α β S) ↔
        α + β = dahlenPsi φ (φbp μb lamb) - dahlenPsi φ (αp α)) ∧
      ∀ S, IsCriticalWedge ρg φ lam lamb μb α β S → ∃ T : Fin 3 → ℝ,
        ∀ q ∈ wedge α β, S q = (q.2 + q.1 * Real.tan α) • T) ∧
    (∀ lamb : ℝ, 0 ≤ lamb → lamb < 1 → ∀ ε > 0, ∃ δ > 0, ∀ α β μb : ℝ,
      |α| < δ → |β| < δ → 0 < μb → μb < δ →
      α + β = dahlenPsi φ (φbp μb lamb) - dahlenPsi φ (αp α) →
      |α + β - (β + μb * (1 - lamb)) / (1 + (1 - lam) * K)| ≤ ε * (|β| + μb)) ∧
    1 + K = (1 + Real.sin φ) / (1 - Real.sin φ) ∧
    (∀ μb : ℝ, 0 < μb →
      StrictAntiOn (fun lamb => dahlenPsi φ (φbp μb lamb))
        {lamb | 0 ≤ lamb ∧ lamb < 1 ∧ μb * (1 - lamb) < (1 - lam) * Real.tan φ})

end

end WantedExt.EarthScience.EarthquakeRuptureFrictionTectonicsWanted
