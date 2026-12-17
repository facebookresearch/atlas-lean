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

Formal target statements for four results on the external gravity field of a
planet:

1. MacCullagh's quadrupole formula with an explicit remainder bound.
2. Stokes's uniqueness theorem and Stokes's integral formula for the geoid.
3. Novikov's uniqueness theorem for star-shaped bodies of constant density.
4. The Runge–Krarup approximation theorem by exterior solid harmonics.

Space is modelled as coordinate vectors `Fin 3 → ℝ` with the Euclidean norm
written out explicitly; surface integrals over the unit sphere use spherical
coordinates. The helper definitions are private to this module.
-/

set_option autoImplicit false

open Filter Set

namespace WantedExt.EarthScience.PhysicalGeodesyInverseGravimetryWanted

noncomputable section

-- Points x = (x_0, x_1, x_2) of three-dimensional space.
private abbrev Point3 : Type := Fin 3 → ℝ

-- Euclidean norm |x| = sqrt(x_0^2 + x_1^2 + x_2^2).
private def euclidNorm (x : Point3) : ℝ := Real.sqrt (∑ i : Fin 3, x i ^ 2)

-- Dot product x · y = sum of x_i y_i.
private def dot3 (x y : Point3) : ℝ := ∑ i : Fin 3, x i * y i

-- Unit sphere S^2 = {ξ : |ξ| = 1}.
private def unitSphere : Set Point3 := {ξ | euclidNorm ξ = 1}

-- Partial derivative: d/dt f(x + t e_i) at t = 0.
private def pd (i : Fin 3) (f : Point3 → ℝ) (x : Point3) : ℝ :=
  deriv (fun t : ℝ => f (x + t • Pi.single i (1 : ℝ))) 0

-- Laplacian: sum of the second partial derivatives ∂_i ∂_i f.
private def laplacian3 (f : Point3 → ℝ) (x : Point3) : ℝ := ∑ i : Fin 3, pd i (pd i f) x

-- f is harmonic on U: C^2 near every point of U with zero Laplacian there.
private def IsHarmonicOn (f : Point3 → ℝ) (U : Set Point3) : Prop :=
  ∀ x ∈ U, ContDiffAt ℝ 2 f x ∧ laplacian3 f x = 0

-- Solid harmonic of degree n: C^2, harmonic on all of space, positively homogeneous of
-- degree n.
private def IsSolidHarmonic (n : ℕ) (P : Point3 → ℝ) : Prop :=
  ContDiff ℝ 2 P ∧ (∀ x, laplacian3 P x = 0) ∧ ∀ (t : ℝ) (x : Point3), 0 < t →
    P (t • x) = t ^ n * P x

-- Point with spherical coordinates (r, θ, φ).
private def sphPoint (r θ φ : ℝ) : Point3 :=
  ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

-- Surface integral over the unit sphere in spherical coordinates.
private def sphereIntegral (f : Point3 → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f (sphPoint 1 θ φ) * Real.sin θ

-- Legendre polynomials by Bonnet's recurrence.
private def legendreP : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t
  | n + 2, t =>
      ((2 * (n : ℝ) + 3) * t * legendreP (n + 1) t - ((n : ℝ) + 1) * legendreP n t) /
        ((n : ℝ) + 2)

-- Newtonian potential V(x) = G ∫ ρ(y)/|x - y| dy.
private def newtonPotential (G : ℝ) (ρ : Point3 → ℝ) (x : Point3) : ℝ :=
  G * ∫ y, ρ y / euclidNorm (x - y)

-- Inertia tensor I_ij = ∫ ρ(y) (|y|^2 δ_ij - y_i y_j) dy.
private def inertiaTensor (ρ : Point3 → ℝ) (i j : Fin 3) : ℝ :=
  ∫ y, ρ y * ((if i = j then euclidNorm y ^ 2 else 0) - y i * y j)

-- Rotation by angle α about the x_2-axis.
private def rotZ (α : ℝ) (x : Point3) : Point3 :=
  ![Real.cos α * x 0 - Real.sin α * x 1, Real.sin α * x 0 + Real.cos α * x 1, x 2]

/-- **MacCullagh's gravitational quadrupole theorem.**
Let $G, a > 0$ and let $\rho \ge 0$ be bounded and measurable on $\mathbb{R}^3$, vanishing for
$|y| > a$, with mass $M = \int \rho > 0$ and centre of mass at the origin
($\int \rho(y) y_i \, dy = 0$ for each $i$). Let $V(x) = G \int \rho(y)/|x - y| \, dy$ and
$I_{ij} = \int \rho(y)(|y|^2 \delta_{ij} - y_i y_j) \, dy$. For $|x| = r > a$, $\hat{x} = x/r$ and
$I_{\hat{x}} = \hat{x} \cdot I \hat{x}$:
$V(x) = GM/r + G(\operatorname{tr} I - 3 I_{\hat{x}})/(2r^3) + E$ with
$|E| \le GMa^3/(r^3(r - a))$. If moreover $\rho$ is invariant under rotations about the
$x_2$-axis, then $A = I_{00}$ equals $B = I_{11}$, and for $r > a$,
$V = (GM/r)[1 - J_2 (a/r)^2 P_2(\cos\theta)] + E$ with the same bound on $|E|$, where
$J_2 = (C - A)/(Ma^2)$, $C = I_{22}$, $\cos\theta = x_2/r$ and $P_2(t) = (3t^2 - 1)/2$.

Sources:
- J. MacCullagh, *The Collected Works of James MacCullagh*, edited by J. H. Jellett and S.
  Haughton, Hodges, Figgis, Dublin, 1880,
  [DOI:10.5962/bhl.title.33025](https://doi.org/10.5962/bhl.title.33025), credited through W. A.
  Heiskanen and H. Moritz, *Physical Geodesy*, W. H. Freeman, San Francisco, 1967, Sec. 2-6,
  eqs. (2-47) to (2-49), pp. 61-63 (not read; unverified).
- H. Moritz, *The Figure of the Earth: Theoretical Geodesy and the Earth's Interior*, Wichmann,
  Karlsruhe, 1990, Sec. 2.7, eq. (2-151), p. 51 (not read; unverified). -/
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

-- Local Lipschitz-graph boundary: near every boundary point, after an orthogonal change of
-- coordinates L, K is the strict subgraph of a Lipschitz function g.
private def IsLipschitzDomain (K : Set Point3) : Prop :=
  ∀ p ∈ frontier K, ∃ (L : Point3 →ₗ[ℝ] Point3) (g : ℝ → ℝ → ℝ) (Lc δ : ℝ),
    (∀ x, euclidNorm (L x) = euclidNorm x) ∧ 0 < δ ∧
    (∀ u v u' v' : ℝ, |g u v - g u' v'| ≤ Lc * (|u - u'| + |v - v'|)) ∧
    ∀ x, euclidNorm (x - p) < δ →
      (x ∈ K ↔ L (x - p) 2 < g (L (x - p) 0) (L (x - p) 1))

-- Admissible exterior potential for K of mass M rotating at ω (see the statement below).
private def IsStokesExteriorPotential (G M ω : ℝ) (K : Set Point3) (V : Point3 → ℝ) :
    Prop :=
  ContinuousOn V (closure (closure K)ᶜ) ∧ IsHarmonicOn V (closure K)ᶜ ∧
  (∃ C R₀ : ℝ, ∀ x, R₀ ≤ euclidNorm x →
    |V x - G * M / euclidNorm x| ≤ C / euclidNorm x ^ 2) ∧
  ∃ W₀ : ℝ, ∀ x ∈ frontier K,
    V x + (1 / 2 : ℝ) * ω ^ 2 * (x 0 ^ 2 + x 1 ^ 2) = W₀

-- Stokes's function S(ψ).
private def stokesFn (ψ : ℝ) : ℝ :=
  1 / Real.sin (ψ / 2) - 6 * Real.sin (ψ / 2) + 1 - 5 * Real.cos ψ -
    3 * Real.cos ψ * Real.log (Real.sin (ψ / 2) + Real.sin (ψ / 2) ^ 2)

-- Outer radial derivative (1/|x|) d/dt T(t x) at t = 1, taken within t ≥ 1.
private def radialDeriv (T : Point3 → ℝ) (x : Point3) : ℝ :=
  derivWithin (fun t : ℝ => T (t • x)) (Ici 1) 1 / euclidNorm x

-- Solution of Stokes's problem on |x| ≥ R for the anomaly dg (see the statement below).
private def IsStokesSolution (R : ℝ) (dg T : Point3 → ℝ) : Prop :=
  IsHarmonicOn T {x | R < euclidNorm x} ∧ ContinuousOn T {x | R ≤ euclidNorm x} ∧
  ContinuousOn (radialDeriv T) {x | R ≤ euclidNorm x} ∧
  (∃ C R₁ : ℝ, ∀ x, R₁ ≤ euclidNorm x → |T x| ≤ C / euclidNorm x ^ 3) ∧
  ∀ ξ ∈ unitSphere, -radialDeriv T (R • ξ) - 2 / R * T (R • ξ) = dg ξ

/-- **Stokes's theorem of physical geodesy and Stokes's integral formula.**
Let $G, M > 0$.
1. Let $K$ be a nonempty bounded open set with Lipschitz boundary (near each boundary point,
   after an orthogonal change of coordinates, $K$ is the region strictly below the graph of a
   Lipschitz function) whose exterior $\Omega_e = \mathbb{R}^3 \setminus \overline{K}$ is
   connected, and let $\omega$ be real. Call $V$ an admissible exterior potential if $V$ is
   continuous on $\overline{\Omega_e}$, harmonic ($C^2$ with zero Laplacian) in $\Omega_e$,
   satisfies $|V(x) - GM/|x|| \le C/|x|^2$ for all large $|x|$ (for some $C$), and
   $\partial K$ is a level surface of $W = V + \omega^2 (x_0^2 + x_1^2)/2$. Then any two
   admissible exterior potentials agree on $\Omega_e$.
2. Let $R > 0$ and let $\Delta g$ be continuous on the unit sphere $S^2$ with
   $\int_{S^2} \Delta g \, d\sigma = 0$ and $\int_{S^2} \eta_i \Delta g(\eta) \, d\sigma(\eta) = 0$
   for $i = 0, 1, 2$. Call $T$ a solution of Stokes's problem if $T$ is harmonic in $|x| > R$,
   $T$ and its outer radial derivative $\partial T/\partial r$ are continuous on $|x| \ge R$,
   $|T(x)| \le C/|x|^3$ for all large $|x|$ (for some $C$), and
   $-\partial T/\partial r - (2/R) T = \Delta g(\xi)$ at $R\xi$ for every $\xi \in S^2$. Then a
   solution exists, any two solutions agree on $|x| \ge R$, and every solution satisfies
   $T(R\xi) = \frac{R}{4\pi} \int_{S^2} S(\psi) \Delta g(\eta) \, d\sigma(\eta)$ for
   $\xi \in S^2$, where $\psi = \arccos(\xi \cdot \eta)$; hence the geoid undulation (Bruns)
   $N = T/\gamma$, $\gamma = GM/R^2$, is
   $N(R\xi) = \frac{R}{4\pi\gamma} \int_{S^2} S(\psi) \Delta g(\eta) \, d\sigma(\eta)$.
3. Stokes's function
   $S(\psi) = 1/\sin(\psi/2) - 6\sin(\psi/2) + 1 - 5\cos\psi - 3\cos\psi \ln(t + t^2)$,
   $t = \sin(\psi/2)$, satisfies $S(\psi) = \sum_{n \ge 2} \frac{2n+1}{n-1} P_n(\cos\psi)$ for
   $0 < \psi < \pi$, where $P_n$ is the Legendre polynomial of degree $n$.

Sources:
- G. G. Stokes, On the variation of gravity at the surface of the Earth, *Transactions of the
  Cambridge Philosophical Society* 8 (1849), credited through W. A. Heiskanen and H. Moritz,
  *Physical Geodesy*, W. H. Freeman, San Francisco, 1967, Sec. 2-16 ("Stokes' Formula"), eqs.
  (2-163a), (2-163b) and (2-164), pp. 92-94 (not read; unverified).
- W. A. Heiskanen and H. Moritz, *Physical Geodesy*, W. H. Freeman, San Francisco, 1967, Sec.
  1-7, p. 17, and Sec. 2-7, p. 64 (Stokes's theorem), Sec. 2-13, eqs. (2-144) and (2-148), pp.
  84-86 (Bruns's formula and the fundamental equation of physical geodesy), and Sec. 2-17, from
  p. 95 (expansion of Stokes's function) (not read; unverified). -/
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

-- Body {x_0 + t σ : σ ∈ S^2, 0 ≤ t < R(σ)} star-shaped about x_0.
private def starBody (x₀ : Point3) (Rf : Point3 → ℝ) : Set Point3 :=
  {x | ∃ σ ∈ unitSphere, ∃ t : ℝ, 0 ≤ t ∧ t < Rf σ ∧ x = x₀ + t • σ}

/-- **Novikov's inverse gravimetry uniqueness theorem.**
Let $G, \rho > 0$ and $x_0 \in \mathbb{R}^3$, and for $j = 1, 2$ let $R_j$ be continuous and
positive on the unit sphere $S^2$ and let
$D_j = \{x_0 + t\sigma : \sigma \in S^2,\ 0 \le t < R_j(\sigma)\}$ be the body star-shaped about
$x_0$ with radial function $R_j$. Suppose that the open ball $|x - c| < r$ contains
$\overline{D_1} \cup \overline{D_2}$ and that the potentials
$u_j(x) = G\rho \int_{D_j} dy/|x - y|$ agree for $|x - c| > r$. Then $R_1 = R_2$ on $S^2$.
(The common constant density matters: concentric balls with $\rho_1 r_1^3 = \rho_2 r_2^3$ have
equal exterior potentials.)

Sources:
- P. S. Novikov, Sur le problème inverse du potentiel, *Comptes Rendus (Doklady) de l'Académie
  des Sciences de l'URSS* 18 (1938), pp. 165-168 (not read; unverified). -/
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
Let $K$ be compact, and let $\Sigma$ be a set whose complement is the union of two disjoint
connected open sets: a bounded one, $U$, with $K \subseteq U$, and an unbounded one, $E$. Let
$c \in U$. If $V$ is harmonic ($C^2$ with zero Laplacian) on $\mathbb{R}^3 \setminus K$ and
$|V(x)| \le C/|x|$ for all large $|x|$ (for some $C$), then for every $\varepsilon > 0$ there
are $N$ and solid harmonics $P_n$ of degree $n$ ($C^2$, harmonic on $\mathbb{R}^3$ and
positively homogeneous of degree $n$) with
$|V(x) - \sum_{n \le N} P_n(x - c)/|x - c|^{2n+1}| < \varepsilon$ for every $x \in \overline{E}$
(the terms are $Y_n((x - c)/|x - c|)/|x - c|^{n+1}$ for spherical harmonics $Y_n$).

Sources:
- H. Moritz, *Advanced Physical Geodesy*, Wichmann, Karlsruhe, 1980, Sec. 7 ("Convergence of
  Spherical Harmonics II"), pp. 63-66, and Sec. 8 ("Runge's Theorem"), from p. 67 (not read;
  unverified).
- C. Runge, Zur Theorie der eindeutigen analytischen Functionen, *Acta Mathematica* 6 (1885),
  pp. 229-244, [DOI:10.1007/bf02400416](https://doi.org/10.1007/bf02400416), credited through H.
  Moritz, *Advanced Physical Geodesy*, Wichmann, Karlsruhe, 1980, Sec. 8 ("Runge's Theorem"),
  from p. 67 (not read; unverified).
- T. Krarup, *A Contribution to the Mathematical Foundation of Physical Geodesy*, Meddelelse No.
  44, Danish Geodetic Institute, Copenhagen, 1969, p. 54, as cited in H. Moritz, *Advanced
  Physical Geodesy*, Wichmann, Karlsruhe, 1980, Sec. 7, p. 65 (not read; unverified). -/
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

end

end WantedExt.EarthScience.PhysicalGeodesyInverseGravimetryWanted
