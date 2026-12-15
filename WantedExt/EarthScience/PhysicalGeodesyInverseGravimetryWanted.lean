/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Fin.VecNotation

/-!
# Physical geodesy and inverse gravimetry

Formal target statements for five results on the external gravity field of a
planet:

1. MacCullagh's quadrupole formula with an explicit remainder bound.
2. Stokes's uniqueness theorem and Stokes's integral formula for the geoid.
3. Novikov's uniqueness theorem for star-shaped bodies of constant density.
4. The Runge–Krarup approximation theorem by exterior solid harmonics.
5. Molodensky's free-boundary problem and Hörmander's local existence and
   uniqueness theorem.

Space is modelled as coordinate vectors `Fin 3 → ℝ` with the Euclidean norm
written out explicitly; surface integrals over the unit sphere use spherical
coordinates.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set

namespace WantedExt.EarthScience.PhysicalGeodesyInverseGravimetryWanted

noncomputable section

/-- **Points of space.** Points $x = (x_0, x_1, x_2)$ of three-dimensional space. -/
abbrev Point3 : Type := Fin 3 → ℝ

/-- **Euclidean norm.** The norm $|x| = \sqrt{x_0^2 + x_1^2 + x_2^2}$. -/
def euclidNorm (x : Point3) : ℝ := Real.sqrt (∑ i : Fin 3, x i ^ 2)

/-- **Dot product.** $x \cdot y = \sum_i x_i y_i$. -/
def dot3 (x y : Point3) : ℝ := ∑ i : Fin 3, x i * y i

/-- **Unit sphere.** $S^2 = \{\xi : |\xi| = 1\}$. -/
def unitSphere : Set Point3 := {ξ | euclidNorm ξ = 1}

/-- **Partial derivative.** $\partial_i f(x) = \frac{d}{dt} f(x + t e_i)$ at $t = 0$. -/
def pd (i : Fin 3) (f : Point3 → ℝ) (x : Point3) : ℝ :=
  deriv (fun t : ℝ => f (x + t • Pi.single i (1 : ℝ))) 0

/-- **Laplacian.** $\Delta f = \sum_i \partial_i \partial_i f$. -/
def laplacian3 (f : Point3 → ℝ) (x : Point3) : ℝ := ∑ i : Fin 3, pd i (pd i f) x

/-- **Harmonic function.** $f$ is harmonic on $U$: it is $C^2$ near every point of $U$ with
$\Delta f = 0$ there. -/
def IsHarmonicOn (f : Point3 → ℝ) (U : Set Point3) : Prop :=
  ∀ x ∈ U, ContDiffAt ℝ 2 f x ∧ laplacian3 f x = 0

/-- **Solid harmonic.** $P$ is a solid harmonic of degree $n$: a $C^2$ harmonic function on all of
space, positively homogeneous of degree $n$ (hence a harmonic homogeneous polynomial; its
restriction to $S^2$ is a spherical harmonic of degree $n$). -/
def IsSolidHarmonic (n : ℕ) (P : Point3 → ℝ) : Prop :=
  ContDiff ℝ 2 P ∧ (∀ x, laplacian3 P x = 0) ∧ ∀ (t : ℝ) (x : Point3), 0 < t →
    P (t • x) = t ^ n * P x

/-- **Spherical coordinates.** The point with spherical coordinates $(r, \theta, \varphi)$:
$(r \sin\theta \cos\varphi, r \sin\theta \sin\varphi, r \cos\theta)$. -/
def sphPoint (r θ φ : ℝ) : Point3 :=
  ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

/-- **Surface integral over the unit sphere.**
$\int_{S^2} f \, d\sigma = \int_0^\pi \int_0^{2\pi} f(\xi) \sin\theta \, d\varphi \, d\theta$,
where $\xi(\theta, \varphi) = (\sin\theta \cos\varphi, \sin\theta \sin\varphi, \cos\theta)$. -/
def sphereIntegral (f : Point3 → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f (sphPoint 1 θ φ) * Real.sin θ

/-- **Legendre polynomials.** $P_0 = 1$, $P_1(t) = t$, and
$(n + 2) P_{n+2}(t) = (2n + 3) t P_{n+1}(t) - (n + 1) P_n(t)$. -/
def legendreP : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t
  | n + 2, t =>
      ((2 * (n : ℝ) + 3) * t * legendreP (n + 1) t - ((n : ℝ) + 1) * legendreP n t) /
        ((n : ℝ) + 2)

/-- **Newtonian potential.** $V(x) = G \int \rho(y)/|x - y| \, dy$. -/
def newtonPotential (G : ℝ) (ρ : Point3 → ℝ) (x : Point3) : ℝ :=
  G * ∫ y, ρ y / euclidNorm (x - y)

/-- **Inertia tensor.** $I_{ij} = \int \rho(y) (|y|^2 \delta_{ij} - y_i y_j) \, dy$. -/
def inertiaTensor (ρ : Point3 → ℝ) (i j : Fin 3) : ℝ :=
  ∫ y, ρ y * ((if i = j then euclidNorm y ^ 2 else 0) - y i * y j)

/-- **Rotation about the polar axis.** Rotation by angle $\alpha$ about the $x_2$-axis. -/
def rotZ (α : ℝ) (x : Point3) : Point3 :=
  ![Real.cos α * x 0 - Real.sin α * x 1, Real.sin α * x 0 + Real.cos α * x 1, x 2]

/-- **MacCullagh's gravitational quadrupole theorem.**
Let $\rho \ge 0$ be bounded and measurable, vanishing outside $|y| \le a$, with mass
$M = \int \rho > 0$ and centre of mass at the origin. For $|x| = r > a$, $\hat{x} = x/r$,
$I_{\hat{x}} = \hat{x} \cdot I \hat{x}$:
$V(x) = GM/r + G(\operatorname{tr} I - 3 I_{\hat{x}})/(2r^3) + E$ with
$|E| \le GMa^3/(r^3(r - a))$. If $\rho$ is invariant under rotations about $x_2$ (so $A = B$),
then $V = (GM/r)[1 - J_2 (a/r)^2 P_2(\cos\theta)] + E$ with $J_2 = (C - A)/(Ma^2)$,
$A = I_{00}$, $C = I_{22}$, $\cos\theta = x_2/r$.

Sources: J. MacCullagh, *Collected Works* (1880); W. A. Heiskanen and H. Moritz,
*Physical Geodesy* (1967); H. Jeffreys, *The Earth*, 6th ed. (1976). -/
public theorem_wanted maccullagh_gravitational_quadrupole_theorem
    (G a : ℝ) (ρ : Point3 → ℝ) (hG : 0 < G) (ha : 0 < a)
    (hmeas : Measurable ρ) (hbdd : ∃ B : ℝ, ∀ y, |ρ y| ≤ B) (hnn : ∀ y, 0 ≤ ρ y)
    (hsupp : ∀ y, a < euclidNorm y → ρ y = 0) (hM : 0 < ∫ y, ρ y)
    (hcom : ∀ i : Fin 3, ∫ y, ρ y * y i = 0) :
    let M := ∫ y, ρ y
    let trI := ∑ i : Fin 3, inertiaTensor ρ i i
    (∀ x : Point3, a < euclidNorm x →
      let r := euclidNorm x
      let Ix := ∑ i : Fin 3, ∑ j : Fin 3, (x i / r) * inertiaTensor ρ i j * (x j / r)
      |newtonPotential G ρ x - G * M / r - G * (trI - 3 * Ix) / (2 * r ^ 3)| ≤
        G * M * a ^ 3 / (r ^ 3 * (r - a))) ∧
    ((∀ α : ℝ, ∀ y, ρ (rotZ α y) = ρ y) →
      inertiaTensor ρ 0 0 = inertiaTensor ρ 1 1 ∧
      ∀ x : Point3, a < euclidNorm x →
        let r := euclidNorm x
        let J₂ := (inertiaTensor ρ 2 2 - inertiaTensor ρ 0 0) / (M * a ^ 2)
        |newtonPotential G ρ x -
            G * M / r * (1 - J₂ * (a / r) ^ 2 * legendreP 2 (x 2 / r))| ≤
          G * M * a ^ 3 / (r ^ 3 * (r - a)))

/-- **Lipschitz domain.** Local Lipschitz-graph boundary: near every $p \in \partial K$, after an
orthogonal change of coordinates $L$ (with $|Lx| = |x|$), $K$ is the strict subgraph
$\{(Lx)_2 < g((Lx)_0, (Lx)_1)\}$ of a Lipschitz function $g$. -/
def IsLipschitzDomain (K : Set Point3) : Prop :=
  ∀ p ∈ frontier K, ∃ (L : Point3 →ₗ[ℝ] Point3) (g : ℝ → ℝ → ℝ) (Lc δ : ℝ),
    (∀ x, euclidNorm (L x) = euclidNorm x) ∧ 0 < δ ∧
    (∀ u v u' v' : ℝ, |g u v - g u' v'| ≤ Lc * (|u - u'| + |v - v'|)) ∧
    ∀ x, euclidNorm (x - p) < δ →
      (x ∈ K ↔ L (x - p) 2 < g (L (x - p) 0) (L (x - p) 1))

/-- **Admissible exterior potential.** $V$ is an admissible exterior potential for the bounded
region $K$ of mass $M$ rotating at $\omega$: continuous on the closure of
$\Omega_e = (\overline{K})^c$, harmonic in $\Omega_e$, $V = GM/|x| + O(|x|^{-2})$, and
$\partial K$ a level surface of $W = V + \omega^2 (x_0^2 + x_1^2)/2$. -/
def IsStokesExteriorPotential (G M ω : ℝ) (K : Set Point3) (V : Point3 → ℝ) : Prop :=
  ContinuousOn V (closure (closure K)ᶜ) ∧ IsHarmonicOn V (closure K)ᶜ ∧
  (∃ C R₀ : ℝ, ∀ x, R₀ ≤ euclidNorm x →
    |V x - G * M / euclidNorm x| ≤ C / euclidNorm x ^ 2) ∧
  ∃ W₀ : ℝ, ∀ x ∈ frontier K,
    V x + (1 / 2 : ℝ) * ω ^ 2 * (x 0 ^ 2 + x 1 ^ 2) = W₀

/-- **Stokes function.**
$S(\psi) = 1/\sin(\psi/2) - 6 \sin(\psi/2) + 1 - 5 \cos\psi - 3 \cos\psi \ln(s + s^2)$
with $s = \sin(\psi/2)$. -/
def stokesFn (ψ : ℝ) : ℝ :=
  1 / Real.sin (ψ / 2) - 6 * Real.sin (ψ / 2) + 1 - 5 * Real.cos ψ -
    3 * Real.cos ψ * Real.log (Real.sin (ψ / 2) + Real.sin (ψ / 2) ^ 2)

/-- **Outer radial derivative.** $\partial T/\partial r(x) = \frac{1}{|x|} \frac{d}{dt} T(tx)$ at
$t = 1$, taken from $t \ge 1$ (outside), so it is meaningful on the boundary sphere. -/
def radialDeriv (T : Point3 → ℝ) (x : Point3) : ℝ :=
  derivWithin (fun t : ℝ => T (t • x)) (Ici 1) 1 / euclidNorm x

/-- **Solution of Stokes's problem.** $T$ solves Stokes's problem on $|x| \ge R$ for the gravity
anomaly $\Delta g$: harmonic in $|x| > R$, $T$ and $\partial T/\partial r$ continuous on
$|x| \ge R$, $T = O(|x|^{-3})$, and the fundamental boundary condition
$-\partial T/\partial r - (2/R) T = \Delta g$ on $r = R$. -/
def IsStokesSolution (R : ℝ) (dg T : Point3 → ℝ) : Prop :=
  IsHarmonicOn T {x | R < euclidNorm x} ∧ ContinuousOn T {x | R ≤ euclidNorm x} ∧
  ContinuousOn (radialDeriv T) {x | R ≤ euclidNorm x} ∧
  (∃ C R₁ : ℝ, ∀ x, R₁ ≤ euclidNorm x → |T x| ≤ C / euclidNorm x ^ 3) ∧
  ∀ ξ ∈ unitSphere, -radialDeriv T (R • ξ) - 2 / R * T (R • ξ) = dg ξ

/-- **Stokes's theorem of physical geodesy and Stokes's integral formula.**
1. For a bounded open region $K$ with Lipschitz boundary and connected exterior, any two
   admissible exterior potentials (harmonic outside, $GM/|x| + O(|x|^{-2})$, $\partial K$ a
   level surface of $W = V + \omega^2 (x_0^2 + x_1^2)/2$) agree outside $K$.
2. For $R > 0$ and continuous $\Delta g$ on $S^2$ without degree-0 and degree-1 parts, Stokes's
   problem has a solution, it is unique on $|x| \ge R$, and on $r = R$ it satisfies
   $T(R\xi) = \frac{R}{4\pi} \int S(\psi) \Delta g(\eta) \, d\sigma(\eta)$,
   $\cos\psi = \xi \cdot \eta$; the geoid undulation (Bruns) is $N = T/\gamma$,
   $\gamma = GM/R^2$; and $S(\psi) = \sum_{n \ge 2} \frac{2n+1}{n-1} P_n(\cos\psi)$ for
   $0 < \psi < \pi$.

Sources: G. G. Stokes, Trans. Camb. Phil. Soc. 8 (1849); W. A. Heiskanen and
H. Moritz, *Physical Geodesy* (1967); B. Hofmann-Wellenhof and H. Moritz,
*Physical Geodesy*, 2nd ed. (2006). -/
public theorem_wanted stokes_theorem_and_geoid_integral_formula
    (G M : ℝ) (hG : 0 < G) (hM : 0 < M) :
    (∀ (ω : ℝ) (K : Set Point3), IsOpen K → Bornology.IsBounded K → K.Nonempty →
      IsLipschitzDomain K → IsConnected (closure K)ᶜ →
      ∀ V₁ V₂ : Point3 → ℝ, IsStokesExteriorPotential G M ω K V₁ →
        IsStokesExteriorPotential G M ω K V₂ → ∀ x ∈ (closure K)ᶜ, V₁ x = V₂ x) ∧
    (∀ (R : ℝ) (dg : Point3 → ℝ), 0 < R → ContinuousOn dg unitSphere →
      sphereIntegral dg = 0 → (∀ i : Fin 3, sphereIntegral (fun η => η i * dg η) = 0) →
      let γ := G * M / R ^ 2
      (∃ T, IsStokesSolution R dg T) ∧
      (∀ T₁ T₂, IsStokesSolution R dg T₁ → IsStokesSolution R dg T₂ →
        ∀ x, R ≤ euclidNorm x → T₁ x = T₂ x) ∧
      ∀ T, IsStokesSolution R dg T → ∀ ξ ∈ unitSphere,
        T (R • ξ) = R / (4 * Real.pi) *
          sphereIntegral (fun η => stokesFn (Real.arccos (dot3 ξ η)) * dg η) ∧
        T (R • ξ) / γ = R / (4 * Real.pi * γ) *
          sphereIntegral (fun η => stokesFn (Real.arccos (dot3 ξ η)) * dg η)) ∧
    ∀ ψ ∈ Ioo 0 Real.pi,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 2 N,
          (2 * (n : ℝ) + 1) / ((n : ℝ) - 1) * legendreP n (Real.cos ψ))
        atTop (nhds (stokesFn ψ))

/-- **Star-shaped body.** The body $\{x_0 + t\sigma : \sigma \in S^2,\ 0 \le t < R(\sigma)\}$. -/
def starBody (x₀ : Point3) (Rf : Point3 → ℝ) : Set Point3 :=
  {x | ∃ σ ∈ unitSphere, ∃ t : ℝ, 0 ≤ t ∧ t < Rf σ ∧ x = x₀ + t • σ}

/-- **Novikov's inverse gravimetry uniqueness theorem.**
Two bodies of the same constant density $\rho > 0$, star-shaped about a common point $x_0$ with
continuous positive radial functions $R_1, R_2$ on $S^2$, whose potentials
$u_j(x) = G\rho \int_{D_j} dy/|x - y|$ agree outside a ball containing
$\overline{D_1} \cup \overline{D_2}$, coincide: $R_1 = R_2$. (Equal constant density is needed:
concentric balls with $\rho_1 r_1^3 = \rho_2 r_2^3$ have equal exterior potentials.)

Sources: P. S. Novikov, C. R. (Doklady) Acad. Sci. URSS 18 (1938);
V. Isakov, *Inverse Source Problems* (1990). -/
public theorem_wanted novikov_star_shaped_inverse_gravimetry
    (G ρ : ℝ) (x₀ : Point3) (R₁ R₂ : Point3 → ℝ) (hG : 0 < G) (hρ : 0 < ρ)
    (hR₁ : ContinuousOn R₁ unitSphere) (hR₂ : ContinuousOn R₂ unitSphere)
    (hR₁p : ∀ σ ∈ unitSphere, 0 < R₁ σ) (hR₂p : ∀ σ ∈ unitSphere, 0 < R₂ σ)
    (c : Point3) (r : ℝ)
    (hball : ∀ x ∈ closure (starBody x₀ R₁) ∪ closure (starBody x₀ R₂),
      euclidNorm (x - c) < r)
    (hpot : ∀ x, r < euclidNorm (x - c) →
      G * ρ * ∫ y in starBody x₀ R₁, 1 / euclidNorm (x - y) =
        G * ρ * ∫ y in starBody x₀ R₂, 1 / euclidNorm (x - y)) :
    ∀ σ ∈ unitSphere, R₁ σ = R₂ σ

/-- **Runge–Krarup harmonic approximation theorem.**
Let $K$ be compact and $\Sigma$ a closed set disjoint from $K$ whose complement is the disjoint
union of a bounded connected open $U \supseteq K$ and an unbounded connected open $E$; let
$F = \overline{E}$ and $c \in U$. If $V$ is harmonic on $\mathbb{R}^3 \setminus K$ with
$V = O(|x|^{-1})$, then for every $\varepsilon > 0$ there are $N$ and solid harmonics $P_n$ of
degree $n$ with $|V(x) - \sum_{n \le N} P_n(x - c)/|x - c|^{2n+1}| < \varepsilon$ on $F$ (the
terms are $Y_n((x - c)/|x - c|)/|x - c|^{n+1}$ for spherical harmonics $Y_n$).

Sources: T. Krarup, *A Contribution to the Mathematical Foundation of Physical
Geodesy* (1969); C. Runge, Acta Math. 6 (1885); J. L. Walsh, Bull. Amer. Math.
Soc. 35 (1929); H. Moritz, *Advanced Physical Geodesy* (1980). -/
public theorem_wanted runge_krarup_harmonic_approximation_geodesy
    (K Sg U E : Set Point3) (c : Point3) (V : Point3 → ℝ)
    (hK : IsCompact K) (hU : IsOpen U) (hE : IsOpen E)
    (hUc : IsConnected U) (hEc : IsConnected E) (hUb : Bornology.IsBounded U)
    (hEb : ¬ Bornology.IsBounded E) (hUE : Disjoint U E) (hSg : Sgᶜ = U ∪ E)
    (hKU : K ⊆ U) (hc : c ∈ U)
    (hV : IsHarmonicOn V Kᶜ)
    (hVinf : ∃ C R₀ : ℝ, ∀ x, R₀ ≤ euclidNorm x → |V x| ≤ C / euclidNorm x) :
    ∀ ε > 0, ∃ (N : ℕ) (P : ℕ → Point3 → ℝ), (∀ n, IsSolidHarmonic n (P n)) ∧
      ∀ x ∈ closure E,
        |V x - ∑ n ∈ Finset.range (N + 1),
            P n (x - c) / euclidNorm (x - c) ^ (2 * n + 1)| < ε

/-- **Parameter shell.** The open shell $1/2 < |x| < 2$ around the parameter sphere. -/
def shell : Set Point3 := {x | 1 / 2 < euclidNorm x ∧ euclidNorm x < 2}

/-- **Hölder closeness.** $f$ and $g$ are $\delta$-close in $C^{k,\alpha}$ on the shell: $f - g$ is
$C^k$ there, $\|D^j (f - g)\| < \delta$ for $j \le k$, and $D^k (f - g)$ is $\alpha$-Hölder with
constant $\delta$. -/
def HolderClose {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (α δ : ℝ) (f g : Point3 → F) : Prop :=
  ContDiffOn ℝ k (f - g) shell ∧
  (∀ j ≤ k, ∀ x ∈ shell, ‖iteratedFDeriv ℝ j (f - g) x‖ < δ) ∧
  ∀ x ∈ shell, ∀ y ∈ shell,
    ‖iteratedFDeriv ℝ k (f - g) x - iteratedFDeriv ℝ k (f - g) y‖ ≤
      δ * euclidNorm (x - y) ^ α

/-- **Solution of Molodensky's problem.** $(X, V)$ solves Molodensky's problem for data $(w, g)$ on
$S^2$ at angular velocity $\omega$: $X$ embeds $S^2$ as a surface star-shaped about the origin
(radial projection bijective), $V$ is $C^1$ near the closed exterior $\{tX(\sigma) : t \ge 1\}$,
harmonic in the open exterior $\{tX(\sigma) : t > 1\}$, $O(|x|^{-1})$ at infinity, and on the
surface $W = V + \omega^2 (x_0^2 + x_1^2)/2$ and $\nabla W$ equal $w(\sigma)$ and $g(\sigma)$. -/
def IsMolodenskySolution (ω : ℝ) (w : Point3 → ℝ) (g : Point3 → Point3)
    (X : Point3 → Point3) (V : Point3 → ℝ) : Prop :=
  let ext : Set Point3 := {x | ∃ σ ∈ unitSphere, ∃ t : ℝ, 1 < t ∧ x = t • X σ}
  let W : Point3 → ℝ := fun x => V x + (1 / 2 : ℝ) * ω ^ 2 * (x 0 ^ 2 + x 1 ^ 2)
  ContinuousOn X unitSphere ∧ (∀ σ ∈ unitSphere, X σ ≠ 0) ∧
  BijOn (fun σ => (1 / euclidNorm (X σ)) • X σ) unitSphere unitSphere ∧
  (∃ O : Set Point3, IsOpen O ∧ closure ext ⊆ O ∧ ContDiffOn ℝ 1 V O) ∧
  IsHarmonicOn V ext ∧
  (∃ C R₀ : ℝ, ∀ x, R₀ ≤ euclidNorm x → |V x| ≤ C / euclidNorm x) ∧
  ∀ σ ∈ unitSphere, W (X σ) = w σ ∧ ∀ i : Fin 3, pd i W (X σ) = g σ i

/-- **Molodensky's free-boundary problem and Hörmander's theorem.**
Let $(X_0, V_0)$ be a smooth star-shaped reference solution for data $(w_0, g_0)$ whose gravity
vector makes an angle less than $\pi/2$ with the inward radial direction
($\nabla W_0 \cdot X_0 < 0$). Then there are $k$, $\alpha \in (0, 1)$, $\delta > 0$, a weaker
class $C^{k',\alpha'}$ ($k' < k$) and $\eta > 0$ such that data $(w, g)$ that are $\delta$-close
to the reference in $C^{k,\alpha}$ admit a unique degree-one potential adjustment
$b \in \mathbb{R}^3$ and centered solution $(X, V)$ ($\int_{S^2} (X - X_0) \, d\sigma = 0$, with
$X$ $\eta$-close to $X_0$ in $C^{k',\alpha'}$) for $(w + b \cdot \sigma, g)$. (Page not yet
ready; exact Hörmander 1976 compatibility space and Nash–Moser linearization
$r \, \partial T/\partial r + 2T = -r \Delta g$ to be refined.)

Sources: M. S. Molodensky, Trudy TsNIIGAiK 42 (1945); M. S. Molodensky,
V. F. Eremeev and M. I. Yurkina (1962); L. Hörmander, Arch. Ration. Mech. Anal. 62
(1976); H. Moritz, *Advanced Physical Geodesy* (1980). -/
public theorem_wanted molodensky_hormander_free_boundary_geodesy
    (ω : ℝ) (w₀ : Point3 → ℝ) (g₀ : Point3 → Point3) (X₀ : Point3 → Point3)
    (V₀ : Point3 → ℝ) (href : IsMolodenskySolution ω w₀ g₀ X₀ V₀)
    (hX₀ : ∀ n : ℕ, ContDiffOn ℝ n X₀ shell)
    (hw₀ : ∀ n : ℕ, ContDiffOn ℝ n w₀ shell) (hg₀ : ∀ n : ℕ, ContDiffOn ℝ n g₀ shell)
    (hangle : ∀ σ ∈ unitSphere, dot3 (g₀ σ) (X₀ σ) < 0) :
    ∃ (k k' : ℕ) (α α' δ η : ℝ), k' < k ∧ 0 < α ∧ α < 1 ∧ 0 < α' ∧ α' < 1 ∧
      0 < δ ∧ 0 < η ∧
      let Ctr : (Point3 → Point3) → Prop := fun X =>
        ∀ i : Fin 3, sphereIntegral (fun σ => X σ i - X₀ σ i) = 0
      ∀ (w : Point3 → ℝ) (g : Point3 → Point3),
        HolderClose k α δ w w₀ → HolderClose k α δ g g₀ →
        (∃ b : Point3, ∃ X V,
          IsMolodenskySolution ω (fun σ => w σ + dot3 b σ) g X V ∧
          HolderClose k' α' η X X₀ ∧ Ctr X) ∧
        ∀ b₁ X₁ V₁ b₂ X₂ V₂,
          IsMolodenskySolution ω (fun σ => w σ + dot3 b₁ σ) g X₁ V₁ →
          HolderClose k' α' η X₁ X₀ → Ctr X₁ →
          IsMolodenskySolution ω (fun σ => w σ + dot3 b₂ σ) g X₂ V₂ →
          HolderClose k' α' η X₂ X₀ → Ctr X₂ →
          b₁ = b₂ ∧ (∀ σ ∈ unitSphere, X₁ σ = X₂ σ) ∧
          ∀ σ ∈ unitSphere, ∀ t : ℝ, 1 < t → V₁ (t • X₁ σ) = V₂ (t • X₁ σ)

end

end WantedExt.EarthScience.PhysicalGeodesyInverseGravimetryWanted
