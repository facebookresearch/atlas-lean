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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Rock physics, poroelasticity and homogenization

Formal target statements for Backus long-wavelength homogenization of finely
layered media, Gassmann fluid substitution, Biot's two compressional waves and
the slow P-wave, and Eshelby's ellipsoidal inclusion theorem.
-/

set_option autoImplicit false

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.RockPhysicsPoroelasticityHomogenizationWanted

noncomputable section

-- Partial derivative. The partial derivative $\partial_j f(x)$ of a real
-- function $f$ on $\mathbb{R}^3$ with respect to the $j$-th coordinate.
private def pd (f : (Fin 3 → ℝ) → ℝ) (j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun s => f (Function.update x j s)) (x j)

-- Euclidean norm. The norm $|x| = \sqrt{\sum_i x_i^2}$ on $\mathbb{R}^3$.
private def eucNorm (x : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

-- Kronecker delta. The symbol $\delta_{ij}$, equal to $1$ if $i = j$ and $0$
-- otherwise.
private def kd (i j : Fin 3) : ℝ := if i = j then 1 else 0

-- Isotropic stiffness tensor. The tensor
-- $C_{ijkl} = \lambda \delta_{ij} \delta_{kl}
-- + \mu (\delta_{ik} \delta_{jl} + \delta_{il} \delta_{jk})$.
private def isoC (lam μ : ℝ) (i j k l : Fin 3) : ℝ :=
  lam * kd i j * kd k l + μ * (kd i k * kd j l + kd i l * kd j k)

/-! ## Backus averaging -/

-- Thickness average. The average $\langle g \rangle = \int_0^1 g(\zeta) \, d\zeta$
-- over one period.
private def avg (g : ℝ → ℝ) : ℝ := ∫ ζ in (0 : ℝ)..1, g ζ

-- Backus constants. The effective constants
-- $(C_{11}, C_{12}, C_{13}, C_{33}, C_{44}, C_{66})$ of a stack of isotropic layers:
-- $C_{33} = \langle 1/(\lambda + 2\mu) \rangle^{-1}$,
-- $C_{13} = \langle \lambda/(\lambda + 2\mu) \rangle C_{33}$,
-- $C_{44} = \langle 1/\mu \rangle^{-1}$, $C_{66} = \langle \mu \rangle$,
-- $C_{11} = \langle 4\mu(\lambda + \mu)/(\lambda + 2\mu) \rangle
-- + \langle \lambda/(\lambda + 2\mu) \rangle^2 C_{33}$ and $C_{12} = C_{11} - 2C_{66}$.
private def backusConstants (lam μ : ℝ → ℝ) : Fin 6 → ℝ :=
  let C33 := 1 / avg (fun ζ => 1 / (lam ζ + 2 * μ ζ))
  let r := avg (fun ζ => lam ζ / (lam ζ + 2 * μ ζ))
  let C66 := avg μ
  let C11 := avg (fun ζ => 4 * μ ζ * (lam ζ + μ ζ) / (lam ζ + 2 * μ ζ)) + r ^ 2 * C33
  ![C11, C11 - 2 * C66, r * C33, C33, 1 / avg (fun ζ => 1 / μ ζ), C66]

-- Voigt index. The map from symmetric index pairs to Voigt indices:
-- $11 \mapsto 0$, $22 \mapsto 1$, $33 \mapsto 2$, $23 \mapsto 3$, $13 \mapsto 4$,
-- $12 \mapsto 5$.
private def voigtIdx (i j : Fin 3) : Fin 6 :=
  if h : i = j then ⟨i.val, by have := i.isLt; omega⟩
  else ⟨6 - i.val - j.val, by
    have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
    have := i.isLt
    have := j.isLt
    omega⟩

-- Transversely isotropic Voigt matrix. The $6 \times 6$ Voigt matrix of a
-- transversely isotropic medium with symmetry axis $x_3$, built from
-- $k = (C_{11}, C_{12}, C_{13}, C_{33}, C_{44}, C_{66})$.
private def tiVoigt (k : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![k 0, k 1, k 2, 0, 0, 0;
     k 1, k 0, k 2, 0, 0, 0;
     k 2, k 2, k 3, 0, 0, 0;
     0, 0, 0, k 4, 0, 0;
     0, 0, 0, 0, k 4, 0;
     0, 0, 0, 0, 0, k 5]

-- Stiffness tensor of a Voigt matrix. The tensor $C_{ijkl} = V_{IJ}$, where
-- $I$ and $J$ are the Voigt indices of the pairs $(i, j)$ and $(k, l)$.
private def ofVoigt (V : Matrix (Fin 6) (Fin 6) ℝ) (i j k l : Fin 3) : ℝ :=
  V (voigtIdx i j) (voigtIdx k l)

-- Weak elastodynamic solution. The triple $(u, Du, u_t)$ is a weak solution
-- of $\rho u_{tt} - \partial_j(C_{ijkl} \partial_l u_k) = f$ on $\Omega \times (0, T)$
-- with clamped boundary and zero initial data: $u$, $Du$ and $u_t$ vanish outside
-- $\Omega$ and are square integrable; $Du$ and $u_t$ are the weak gradient and time
-- derivative of the zero extension (test functions need not vanish at $t = 0$,
-- which encodes $u(0) = 0$); and
-- $\iint (-\rho u_t \cdot \partial_t \varphi + C \partial u : \partial \varphi
-- - f \cdot \varphi) = 0$
-- for $C^1$ test functions compactly supported in $(-\infty, T) \times \Omega$ (which
-- encodes $u_t(0) = 0$).
private def IsWeakElastoSolution (Ω : Set (Fin 3 → ℝ)) (T : ℝ) (ρ : (Fin 3 → ℝ) → ℝ)
    (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ) (f : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (Du : ℝ → (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ut : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  (∀ t x, x ∉ Ω → u t x = 0 ∧ Du t x = 0 ∧ ut t x = 0) ∧
  (∀ k, MemLp (fun p : ℝ × (Fin 3 → ℝ) => u p.1 p.2 k) 2
      ((volume.restrict (Ioc 0 T)).prod volume) ∧
    MemLp (fun p : ℝ × (Fin 3 → ℝ) => ut p.1 p.2 k) 2
      ((volume.restrict (Ioc 0 T)).prod volume)) ∧
  (∀ k l, MemLp (fun p : ℝ × (Fin 3 → ℝ) => Du p.1 p.2 k l) 2
      ((volume.restrict (Ioc 0 T)).prod volume)) ∧
  ∀ φ : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ,
    (∀ k, ContDiff ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) => φ p.1 p.2 k)) →
    (∀ k, HasCompactSupport (fun p : ℝ × (Fin 3 → ℝ) => φ p.1 p.2 k)) →
    (∀ k l, (∫ t in (0 : ℝ)..T, ∫ x, u t x k * pd (fun y => φ t y k) l x) =
      -∫ t in (0 : ℝ)..T, ∫ x, Du t x k l * φ t x k) ∧
    ((∀ t x k, T ≤ t → φ t x k = 0) →
      (∀ k, (∫ t in (0 : ℝ)..T, ∫ x, u t x k * deriv (fun s => φ s x k) t) =
        -∫ t in (0 : ℝ)..T, ∫ x, ut t x k * φ t x k)) ∧
    ((∀ t x k, T ≤ t → φ t x k = 0) → (∀ t x k, x ∉ Ω → φ t x k = 0) →
      (∫ t in (0 : ℝ)..T, ∫ x, ∑ i,
        (-ρ x * ut t x i * deriv (fun s => φ s x i) t +
          (∑ j, ∑ k, ∑ l, C i j k l x * Du t x k l * pd (fun y => φ t y i) j x) -
          f t x i * φ t x i)) = 0)

/-- **Backus long-wavelength elastic homogenization.**
Let $\lambda, \mu, \rho$ be $1$-periodic bounded measurable functions on $\mathbb{R}$ with $\mu \ge
\mu_{\ast}$, $\lambda + 2\mu/3 \ge \kappa_{\ast}$ and $\rho \ge \rho_{\ast}$ for constants
$\mu_{\ast}, \kappa_{\ast}, \rho_{\ast} > 0$, and write $\langle g \rangle = \int_0^1 g(\zeta) \,
d\zeta$. The Backus constants are $C_{33} = \langle 1/(\lambda + 2\mu) \rangle^{-1}$, $C_{13} =
\langle \lambda/(\lambda + 2\mu) \rangle C_{33}$, $C_{44} = \langle 1/\mu \rangle^{-1}$, $C_{66} =
\langle \mu \rangle$, $C_{11} = \langle 4\mu(\lambda + \mu)/(\lambda + 2\mu) \rangle + \langle
\lambda/(\lambda + 2\mu) \rangle^2 C_{33}$ and $C_{12} = C_{11} - 2C_{66}$. Their transversely
isotropic Voigt matrix (symmetry axis $x_3$) is the symmetric $6 \times 6$ matrix $V$ with
upper-left $3 \times 3$ block having rows $(C_{11}, C_{12}, C_{13})$, $(C_{12}, C_{11}, C_{13})$ and
$(C_{13}, C_{13}, C_{33})$, lower-right block $\operatorname{diag}(C_{44}, C_{44}, C_{66})$ and zero
off-diagonal blocks. The effective stiffness is $C^{\mathrm{eff}}_{ijkl} = V_{IJ}$, where $I$ and
$J$ are the Voigt indices of $(i, j)$ and $(k, l)$, numbering $11, 22, 33, 23, 13, 12$ (and their
transposes) as $1, \dots, 6$. The isotropic stiffness with Lamé constants $\lambda, \mu$ is
$\lambda\delta_{ij}\delta_{kl} + \mu(\delta_{ik}\delta_{jl} + \delta_{il}\delta_{jk})$. Given a
bounded open $\Omega \subseteq \mathbb{R}^3$, $T > 0$, a density $\rho(x)$, a stiffness
$C_{ijkl}(x)$ and a body force $f(t, x)$, a weak solution of the clamped, zero-data problem $\rho
u_{tt} - \partial_j(C_{ijkl} \partial_l u_k) = f_i$ on $\Omega \times (0, T)$ is a triple $(u, Du,
u_t)$ of fields on $\mathbb{R} \times \mathbb{R}^3$ (vector, matrix and vector valued) that vanish
for $x \notin \Omega$, have components in $L^2((0, T) \times \mathbb{R}^3)$, and satisfy, for every
vector field $\varphi(t, x)$ with compactly supported $C^1$ components: $\int_0^T \int u_k \,
\partial_l \varphi_k = -\int_0^T \int Du_{kl} \, \varphi_k$ for all $k, l$; if $\varphi = 0$ for $t
\ge T$, then $\int_0^T \int u_k \, \partial_t \varphi_k = -\int_0^T \int (u_t)_k \, \varphi_k$ for
all $k$ (this encodes $u(0) = 0$); and if moreover $\varphi = 0$ for $x \notin \Omega$, then
$\int_0^T \int \sum_i \bigl(-\rho (u_t)_i \, \partial_t \varphi_i + \sum_{j,k,l} C_{ijkl} Du_{kl} \,
\partial_j \varphi_i - f_i \varphi_i\bigr) = 0$ (this encodes $u_t(0) = 0$). Then:
1. the Voigt matrix $V$ of the Backus constants is positive definite;
2. for every bounded open $\Omega$, $T > 0$ and body force $f$ with components in $L^2((0, T) \times
   \mathbb{R}^3)$, if for each $\varepsilon > 0$ the triple $(u^\varepsilon, Du^\varepsilon,
   u^\varepsilon_t)$ is a weak solution with density $\rho(x_3/\varepsilon)$ and the isotropic
   stiffness with Lamé constants $\lambda(x_3/\varepsilon)$, $\mu(x_3/\varepsilon)$, and $(u^0,
   Du^0, u^0_t)$ is a weak solution with constant density $\langle\rho\rangle$ and constant
   stiffness $C^{\mathrm{eff}}$, both with the same $f$, then $\int_0^T \int |u^\varepsilon - u^0|^2
   \to 0$ as $\varepsilon \to 0^+$, and $\int_0^T \int Du^\varepsilon_{il} \, g \to \int_0^T \int
   Du^0_{il} \, g$ for all $i, l$ and every continuous compactly supported $g(t, x)$;
3. normal-incidence long waves have $\langle\rho\rangle v^2 \in \{C_{33}, C_{44}\}$: the acoustic
   tensor $(C^{\mathrm{eff}}_{i3m3})_{i,m}$ for direction $x_3$ is
   $\operatorname{diag}(C_{44}, C_{44}, C_{33})$; and $C_{66} \ge C_{44}$, with equality iff $\mu$
   is almost everywhere constant on $[0, 1]$.

Sources:
- G. E. Backus, Long-wave elastic anisotropy produced by horizontal layering, *Journal of
  Geophysical Research* 67 (1962), pp. 4427–4440,
  [DOI:10.1029/jz067i011p04427](https://doi.org/10.1029/jz067i011p04427), credited for the effective
  VTI constants (item 1) and long-wave speeds and $C_{66}\ge C_{44}$ (item 3), as presented in
  G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University
  Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753),
  §4.13, pp. 210–215 (not read; unverified).
- A. Bensoussan, J.-L. Lions and G. Papanicolaou, *Asymptotic Analysis for Periodic Structures*,
  North-Holland (1978), reprinted by AMS Chelsea Publishing (2011),
  [DOI:10.1090/chel/374](https://doi.org/10.1090/chel/374), Chapter 1 (homogenized coefficients) and
  Chapter 2 (evolution problems), for the limit $\epsilon\to 0$ in item 2 (not read; unverified).
- G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University
  Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753),
  §4.13, pp. 210–215, for items 1 and 3 (not read; unverified). -/
public theorem_wanted backus_long_wavelength_elastic_homogenization
    (lam μ ρ : ℝ → ℝ) (μs κs ρs : ℝ) (hμs : 0 < μs) (hκs : 0 < κs) (hρs : 0 < ρs)
    (hmeas : Measurable lam ∧ Measurable μ ∧ Measurable ρ)
    (hbdd : ∃ B : ℝ, ∀ ζ, |lam ζ| ≤ B ∧ |μ ζ| ≤ B ∧ |ρ ζ| ≤ B)
    (hper : ∀ ζ, lam (ζ + 1) = lam ζ ∧ μ (ζ + 1) = μ ζ ∧ ρ (ζ + 1) = ρ ζ)
    (hlow : ∀ ζ, μs ≤ μ ζ ∧ κs ≤ lam ζ + 2 / 3 * μ ζ ∧ ρs ≤ ρ ζ) :
    let k := backusConstants lam μ
    let Ceff := ofVoigt (tiVoigt k)
    (tiVoigt k).PosDef ∧
    (∀ (Ω : Set (Fin 3 → ℝ)) (T : ℝ) (f : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ),
      IsOpen Ω → Bornology.IsBounded Ω → 0 < T →
      (∀ i, MemLp (fun p : ℝ × (Fin 3 → ℝ) => f p.1 p.2 i) 2
        ((volume.restrict (Ioc 0 T)).prod volume)) →
      ∀ (u : ℝ → ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
        (Du : ℝ → ℝ → (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) (ut : ℝ → ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ),
      (∀ ε > 0, IsWeakElastoSolution Ω T (fun x => ρ (x 2 / ε))
        (fun i j k' l x => isoC (lam (x 2 / ε)) (μ (x 2 / ε)) i j k' l) f
        (u ε) (Du ε) (ut ε)) →
      ∀ (u0 : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (Du0 : ℝ → (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
        (ut0 : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ),
      IsWeakElastoSolution Ω T (fun _ => avg ρ) (fun i j k' l _ => Ceff i j k' l) f u0 Du0 ut0 →
      Tendsto (fun ε => ∫ t in (0 : ℝ)..T, ∫ x, ∑ i, (u ε t x i - u0 t x i) ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      ∀ (g : ℝ → (Fin 3 → ℝ) → ℝ) (i l : Fin 3), Continuous (fun p : ℝ × (Fin 3 → ℝ) => g p.1 p.2) →
        HasCompactSupport (fun p : ℝ × (Fin 3 → ℝ) => g p.1 p.2) →
        Tendsto (fun ε => ∫ t in (0 : ℝ)..T, ∫ x, Du ε t x i l * g t x)
          (nhdsWithin 0 (Ioi 0)) (nhds (∫ t in (0 : ℝ)..T, ∫ x, Du0 t x i l * g t x))) ∧
    (∀ i m, Ceff i 2 m 2 = if i = m then (if i = 2 then k 3 else k 4) else 0) ∧
    k 4 ≤ k 5 ∧
    (k 4 = k 5 ↔ ∃ μ₀ : ℝ, ∀ᵐ ζ ∂(volume.restrict (Icc (0 : ℝ) 1)), μ ζ = μ₀)

/-! ## Gassmann and Biot -/

-- Biot–Willis coefficient. $\alpha = 1 - K_{\mathrm{dry}}/K_0$.
private def biotWillis (Kdry K0 : ℝ) : ℝ := 1 - Kdry / K0

-- Biot modulus. The modulus $M$ with
-- $1/M = \phi/K_{\mathrm{fl}} + (\alpha - \phi)/K_0$.
private def biotModulus (Kdry K0 Kfl φ : ℝ) : ℝ :=
  1 / (φ / Kfl + (biotWillis Kdry K0 - φ) / K0)

-- Gassmann saturated bulk modulus.
-- $K_{\mathrm{sat}} = K_{\mathrm{dry}} + \alpha^2 M$.
private def gassmannKsat (Kdry K0 Kfl φ : ℝ) : ℝ :=
  Kdry + biotWillis Kdry K0 ^ 2 * biotModulus Kdry K0 Kfl φ

/-- **Gassmann's poroelastic fluid-substitution theorem.**
For $0 < K_{\mathrm{dry}} < K_0$, $0 < K_{\mathrm{fl}} \le K_0$, $\phi \in (0, 1)$,
$\mu_{\mathrm{dry}} > 0$ and densities $\rho_0, \rho_{\mathrm{fl}} > 0$, let $\alpha = 1 -
K_{\mathrm{dry}}/K_0$, $1/M = \phi/K_{\mathrm{fl}} + (\alpha - \phi)/K_0$ and $\rho_{\mathrm{sat}} =
(1 - \phi)\rho_0 + \phi\rho_{\mathrm{fl}}$: in the linear poroelastic (Biot–Willis) constitutive law
$\sigma = K_{\mathrm{dry}} \varepsilon - \alpha p$, $\zeta = \alpha \varepsilon + p/M$, undrained
loading ($\zeta = 0$) gives the bulk modulus $K_{\mathrm{sat}} = K_{\mathrm{dry}} + \alpha^2 M =
K_{\mathrm{dry}} + (1 - K_{\mathrm{dry}}/K_0)^2/\Delta$ with $\Delta = \phi/K_{\mathrm{fl}} + (1 -
\phi)/K_0 - K_{\mathrm{dry}}/K_0^2$; the equivalent form $K_{\mathrm{sat}}/(K_0 - K_{\mathrm{sat}})
= K_{\mathrm{dry}}/(K_0 - K_{\mathrm{dry}}) + K_{\mathrm{fl}}/(\phi(K_0 - K_{\mathrm{fl}}))$ holds
when $K_{\mathrm{fl}} \ne K_0$; $K_{\mathrm{dry}} \le K_{\mathrm{sat}} \le K_0$ and $M > 0$; and the
low-frequency speeds $V_P = \sqrt{(K_{\mathrm{sat}} + 4\mu_{\mathrm{dry}}/3)/\rho_{\mathrm{sat}}}$
and $V_S = \sqrt{\mu_{\mathrm{dry}}/\rho_{\mathrm{sat}}}$ are positive, with $\rho_{\mathrm{sat}}
V_P^2 = K_{\mathrm{sat}} + 4\mu_{\mathrm{dry}}/3$.

Sources:
- F. Gassmann, Über die Elastizität poröser Medien, *Vierteljahrsschrift der Naturforschenden
  Gesellschaft in Zürich* 96 (1951), pp. 1–23, credited for the formula for $K_{\mathrm{sat}}$, as
  presented in G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge
  University Press (2009),
  [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §6.3, pp. 273–282
  (not read; unverified).
- G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University
  Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753),
  §6.3, pp. 273–282, for the formula for $K_{\mathrm{sat}}$, the bounds on
  $K_{\mathrm{sat}}$ and the wave speeds (not read; unverified). -/
public theorem_wanted gassmann_poroelastic_fluid_substitution
    (Kdry K0 Kfl φ μdry ρ0 ρfl : ℝ) (hKdry : 0 < Kdry) (hK0 : Kdry < K0)
    (hKfl : 0 < Kfl) (hKflK0 : Kfl ≤ K0) (hφ : 0 < φ) (hφ1 : φ < 1) (hμ : 0 < μdry)
    (hρ0 : 0 < ρ0) (hρfl : 0 < ρfl) :
    let α := biotWillis Kdry K0
    let M := biotModulus Kdry K0 Kfl φ
    let Ksat := gassmannKsat Kdry K0 Kfl φ
    let ρsat := (1 - φ) * ρ0 + φ * ρfl
    (∀ ε p σ : ℝ, α * ε + p / M = 0 → σ = Kdry * ε - α * p → σ = Ksat * ε) ∧
    Ksat = Kdry + (1 - Kdry / K0) ^ 2 / (φ / Kfl + (1 - φ) / K0 - Kdry / K0 ^ 2) ∧
    (Kfl ≠ K0 → Ksat / (K0 - Ksat) = Kdry / (K0 - Kdry) + Kfl / (φ * (K0 - Kfl))) ∧
    Kdry ≤ Ksat ∧ Ksat ≤ K0 ∧ 0 < M ∧
    0 < Real.sqrt ((Ksat + 4 / 3 * μdry) / ρsat) ∧ 0 < Real.sqrt (μdry / ρsat) ∧
    Real.sqrt ((Ksat + 4 / 3 * μdry) / ρsat) ^ 2 * ρsat = Ksat + 4 / 3 * μdry

-- Biot dispersion determinant. For a compressional plane wave
-- $e^{i(kx - \omega t)}$ with $b = \eta/\kappa$, the determinant
-- $(Hk^2 - \rho\omega^2)(Mk^2 - m\omega^2 - i\omega b) - (Ck^2 - \rho_f \omega^2)^2$,
-- viewed as a function of $k^2$.
private def biotDet (H C M ρ ρf m b ω : ℝ) (k2 : ℂ) : ℂ :=
  ((H : ℂ) * k2 - (ρ * ω ^ 2 : ℝ)) * ((M : ℂ) * k2 - (m * ω ^ 2 : ℝ) - Complex.I * (ω * b : ℝ)) -
    ((C : ℂ) * k2 - (ρf * ω ^ 2 : ℝ)) ^ 2

/-- **Biot poroelastic waves and the slow P-wave.**
Let $\phi \in (0, 1)$ be the porosity, $\rho_s, \rho_f > 0$ the solid and fluid densities,
$T \ge 1$ the tortuosity, $\eta \ge 0$ the fluid viscosity, $\kappa > 0$ the permeability,
$\mu > 0$ the shear modulus, and $K_{\mathrm{dry}}, \alpha, M \in \mathbb{R}$. Let
$\rho = (1 - \phi)\rho_s + \phi\rho_f$, $m = T\rho_f/\phi$,
$H = K_{\mathrm{dry}} + \alpha^2 M + 4\mu/3$ and $C = \alpha M$. Let $A$ be the symmetric matrix
with rows $(H, C)$ and $(C, M)$, and $B$ the one with rows $(\rho, \rho_f)$ and $(\rho_f, m)$, and
assume that both are positive definite. A plane wave has real wavenumber $k \ne 0$, real frequency
$\omega \ne 0$ and amplitude vector $U = (U_0, U_1) \ne 0$ (solid displacement, and fluid
displacement relative to the solid).
1. ($\eta = 0$) A shear plane wave, that is, a solution of
   $\mu k^2 U_0 = \omega^2(\rho U_0 + \rho_f U_1)$ and $0 = \omega^2(\rho_f U_0 + m U_1)$, exists
   iff $(\omega/k)^2 = \mu/(\rho - \rho_f^2/m)$; a compressional one, that is, a solution of
   $k^2 A U = \omega^2 B U$, exists iff $v = \omega/k$ solves
   $(\rho m - \rho_f^2) v^4 - (Hm + M\rho - 2C\rho_f) v^2 + (HM - C^2) = 0$; there are
   $v_{\mathrm{fast}} \ge v_{\mathrm{slow}} > 0$ such that the roots $x$ of
   $(\rho m - \rho_f^2) x^2 - (Hm + M\rho - 2C\rho_f) x + (HM - C^2) = 0$ are exactly
   $v_{\mathrm{fast}}^2$ and $v_{\mathrm{slow}}^2$, and $v_{\mathrm{fast}} = v_{\mathrm{slow}}$ iff
   $A = cB$ for a scalar $c$;
2. ($\eta > 0$) let $b = \eta/\kappa$; for a compressional plane wave $e^{i(kx - \omega t)}$ the
   dispersion relation is
   $(Hk^2 - \rho\omega^2)(Mk^2 - m\omega^2 - i\omega b) - (Ck^2 - \rho_f\omega^2)^2 = 0$, viewed as
   an equation for $k^2 \in \mathbb{C}$. There are $k^2_{\mathrm{fast}}(\omega)$ and
   $k^2_{\mathrm{slow}}(\omega)$ such that for every $\omega > 0$ the roots are exactly these two;
   as $\omega \to 0^+$, $\omega^2/k^2_{\mathrm{fast}} \to H/\rho$ and
   $k^2_{\mathrm{slow}}/(i\omega) \to 1/D$ with $D = (\kappa/\eta)(HM - C^2)/H > 0$ (diffusion).

Sources:
- M. A. Biot, Theory of propagation of elastic waves in a fluid-saturated porous solid.
  I. Low-frequency range, *Journal of the Acoustical Society of America* 28 (1956), pp. 168–178,
  [DOI:10.1121/1.1908239](https://doi.org/10.1121/1.1908239), credited for Biot's equations and
  items 1 and 2, as presented in G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*,
  2nd ed., Cambridge University Press (2009),
  [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §6.1, pp. 266–272
  (not read; unverified).
- M. A. Biot, Theory of propagation of elastic waves in a fluid-saturated porous solid. II. Higher
  frequency range, *Journal of the Acoustical Society of America* 28 (1956), pp. 179–191,
  [DOI:10.1121/1.1908241](https://doi.org/10.1121/1.1908241), credited for the high-frequency
  propagating fast and slow P waves in item 1, as presented in G. Mavko, T. Mukerji and J. Dvorkin,
  *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009),
  [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §6.1, pp. 266–272
  (not read; unverified).
- G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University
  Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753),
  §6.1, pp. 266–272, for items 1 and 2 (not read; unverified). -/
public theorem_wanted biot_poroelastic_slow_p_wave_theorem
    (φ ρs ρf T η κ μ Kdry α M : ℝ) (hφ : 0 < φ) (hφ1 : φ < 1) (hρs : 0 < ρs)
    (hρf : 0 < ρf) (hT : 1 ≤ T) (hη : 0 ≤ η) (hκ : 0 < κ) (hμ : 0 < μ) :
    let ρ := (1 - φ) * ρs + φ * ρf
    let m := T * ρf / φ
    let H := Kdry + α ^ 2 * M + 4 / 3 * μ
    let C := α * M
    (!![H, C; C, M] : Matrix (Fin 2) (Fin 2) ℝ).PosDef →
    (!![ρ, ρf; ρf, m] : Matrix (Fin 2) (Fin 2) ℝ).PosDef →
    (η = 0 →
      (∀ k ω : ℝ, k ≠ 0 → ω ≠ 0 →
        ((∃ U : Fin 2 → ℝ, U ≠ 0 ∧ μ * k ^ 2 * U 0 = ω ^ 2 * (ρ * U 0 + ρf * U 1) ∧
            0 = ω ^ 2 * (ρf * U 0 + m * U 1)) ↔ (ω / k) ^ 2 = μ / (ρ - ρf ^ 2 / m)) ∧
        ((∃ U : Fin 2 → ℝ, U ≠ 0 ∧
            k ^ 2 * (H * U 0 + C * U 1) = ω ^ 2 * (ρ * U 0 + ρf * U 1) ∧
            k ^ 2 * (C * U 0 + M * U 1) = ω ^ 2 * (ρf * U 0 + m * U 1)) ↔
          (ρ * m - ρf ^ 2) * (ω / k) ^ 4 - (H * m + M * ρ - 2 * C * ρf) * (ω / k) ^ 2 +
            (H * M - C ^ 2) = 0)) ∧
      ∃ vf vs : ℝ, 0 < vs ∧ vs ≤ vf ∧
        (∀ x : ℝ, (ρ * m - ρf ^ 2) * x ^ 2 - (H * m + M * ρ - 2 * C * ρf) * x +
          (H * M - C ^ 2) = 0 ↔ x = vf ^ 2 ∨ x = vs ^ 2) ∧
        (vs = vf ↔ ∃ c : ℝ, !![H, C; C, M] = c • (!![ρ, ρf; ρf, m] : Matrix (Fin 2) (Fin 2) ℝ))) ∧
    (0 < η →
      let D := κ / η * (H * M - C ^ 2) / H
      0 < D ∧
      ∃ kf2 ks2 : ℝ → ℂ,
        (∀ ω : ℝ, 0 < ω → ∀ k2 : ℂ,
          biotDet H C M ρ ρf m (η / κ) ω k2 = 0 ↔ k2 = kf2 ω ∨ k2 = ks2 ω) ∧
        Tendsto (fun ω : ℝ => ((ω ^ 2 : ℝ) : ℂ) / kf2 ω) (nhdsWithin 0 (Ioi 0))
          (nhds ((H / ρ : ℝ) : ℂ)) ∧
        Tendsto (fun ω : ℝ => ks2 ω / (Complex.I * ω)) (nhdsWithin 0 (Ioi 0))
          (nhds ((1 / D : ℝ) : ℂ)))

/-! ## Eshelby -/

-- Isotropic compliance. The action of the inverse isotropic stiffness,
-- $C^{-1} : \sigma = \sigma/(2\mu) - \lambda \operatorname{tr}(\sigma) I/(2\mu(3\lambda + 2\mu))$.
private def isoCompliance (lam μ : ℝ) (σ : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  σ i j / (2 * μ) - lam * (∑ k, σ k k) * kd i j / (2 * μ * (3 * lam + 2 * μ))

-- Tensor action. $(A : e)_{ij} = \sum_{k,l} A_{ijkl} e_{kl}$.
private def tact (A : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (e : Fin 3 → Fin 3 → ℝ)
    (i j : Fin 3) : ℝ :=
  ∑ k, ∑ l, A i j k l * e k l

-- Ellipsoid. The open solid ellipsoid $\{x : \sum_i x_i^2/a_i^2 < 1\}$.
private def ellipsoid (a : Fin 3 → ℝ) : Set (Fin 3 → ℝ) := {x | ∑ i, x i ^ 2 / a i ^ 2 < 1}

-- Weak inclusion solution. The displacement $u$ solves
-- $\partial_j(C_{ijkl}(\partial_l u_k - e_{kl})) = 0$ weakly on $\mathbb{R}^3$, where
-- the stiffness is $C^{\mathrm{in}}$ on $\Omega$ and $C^{\mathrm{out}}$ outside, and
-- $e$ is the eigenstrain field; $u$ is Lipschitz, so $\partial u$ exists almost
-- everywhere.
private def IsWeakInclusionSolution (Ω : Set (Fin 3 → ℝ))
    (Cin Cout : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (e : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) (u : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  (∃ L : NNReal, LipschitzWith L u) ∧
  ∀ φ : (Fin 3 → ℝ) → Fin 3 → ℝ, (∀ i, ContDiff ℝ 1 (fun x => φ x i)) →
    (∀ i, HasCompactSupport (fun x => φ x i)) →
    open Classical in
    ∫ x, ∑ i, ∑ j, ∑ k, ∑ l, (if x ∈ Ω then Cin i j k l else Cout i j k l) *
      (pd (fun y => u y k) l x - e x k l) * pd (fun y => φ y i) j x = 0

-- Decaying gradient. The displacement gradient $\partial u$ tends to $0$ at
-- infinity (where it is defined).
private def GradDecays (u : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∀ ε > 0, ∃ R, ∀ x, R < eucNorm x → ∀ k l, |pd (fun y => u y k) l x| < ε

/-- **Eshelby's ellipsoidal inclusion theorem.**
For Lamé constants $\lambda, \mu$ let $C_{ijkl} = \lambda\delta_{ij}\delta_{kl} +
\mu(\delta_{ik}\delta_{jl} + \delta_{il}\delta_{jk})$ be the isotropic stiffness, write $(A :
e)_{ij} = \sum_{k,l} A_{ijkl} e_{kl}$, and let $C^{-1} : \sigma = \sigma/(2\mu) - \lambda
\operatorname{tr}(\sigma) I/(2\mu(3\lambda + 2\mu))$ be the isotropic compliance. For semi-axes $a =
(a_1, a_2, a_3)$ with $a_i > 0$, let $\Omega = \{x \in \mathbb{R}^3 : \sum_i x_i^2/a_i^2 < 1\}$ be
the open ellipsoid. Given constant stiffness tensors $C^{\mathrm{in}}, C^{\mathrm{out}}$ and an
eigenstrain field $e(x)$, a weak inclusion solution is a Lipschitz map $u : \mathbb{R}^3 \to
\mathbb{R}^3$ (so $\partial u$ exists almost everywhere) with $\int_{\mathbb{R}^3} \sum_{i,j,k,l}
C_{ijkl}(x)(\partial_l u_k - e_{kl}(x)) \, \partial_j \varphi_i \, dx = 0$ for every vector field
$\varphi$ with compactly supported $C^1$ components, where $C(x) = C^{\mathrm{in}}$ for $x \in
\Omega$ and $C(x) = C^{\mathrm{out}}$ otherwise. The gradient of $u$ decays when $\sup_{|x| > R}
\max_{k,l} |\partial_l u_k(x)| \to 0$ as $R \to \infty$, and the strain of $u$ is
$\varepsilon_{ij}(u) = (\partial_j u_i + \partial_i u_j)/2$. There is a function $S(\nu, a)$ with
values in 4-index tensors, unchanged when $a$ is replaced by $t a$ for any $t > 0$, such that for
every isotropic solid ($\mu > 0$, $3\lambda + 2\mu > 0$, $\nu = \lambda/(2(\lambda + \mu))$) and all
semi-axes $a_i > 0$, with $S = S(\nu, a)$:
1. every weak inclusion solution $u$ with $C^{\mathrm{in}} = C^{\mathrm{out}} = C$, eigenstrain
   $e = \varepsilon^{\ast} \chi_\Omega$ for a symmetric matrix $\varepsilon^{\ast}$, and decaying
   gradient has, at every $x \in \Omega$ where $u$ is differentiable, strain
   $\varepsilon(u)(x) = S : \varepsilon^{\ast}$ and stress
   $C : (\varepsilon(u)(x) - \varepsilon^{\ast}) = C : (S - I) : \varepsilon^{\ast}$, with $I$ the
   identity tensor;
2. for a sphere ($a_1 = a_2 = a_3$)
   $S_{ijkl} = \frac{5\nu - 1}{15(1 - \nu)} \delta_{ij} \delta_{kl} +
   \frac{4 - 5\nu}{15(1 - \nu)} (\delta_{ik} \delta_{jl} + \delta_{il} \delta_{jk})$;
3. for an isotropic inhomogeneity $C^\ast$ with Lamé constants $\lambda^\ast, \mu^\ast$ satisfying
   $\mu^\ast > 0$ and $3\lambda^\ast + 2\mu^\ast > 0$, and a symmetric remote strain
   $\varepsilon^\infty$: if the map $\varepsilon \mapsto \varepsilon + S : C^{-1} : (C^\ast - C) :
   \varepsilon$ is injective on symmetric matrices, $x \mapsto u(x) + \varepsilon^\infty x$ is a
   weak inclusion solution with $C^{\mathrm{in}} = C^\ast$, $C^{\mathrm{out}} = C$ and $e = 0$, and
   $u$ has decaying gradient, then there is a matrix $\varepsilon$ with $\varepsilon + S : C^{-1} :
   (C^\ast - C) : \varepsilon = \varepsilon^\infty$ such that the interior strain
   $\varepsilon^\infty + \varepsilon(u)(x)$ equals $\varepsilon$ at every $x \in \Omega$ where $u$
   is differentiable.

Sources:
- J. D. Eshelby, The determination of the elastic field of an ellipsoidal inclusion, and related
  problems, *Proceedings of the Royal Society of London A* 241 (1957), pp. 376–396,
  [DOI:10.1098/rspa.1957.0133](https://doi.org/10.1098/rspa.1957.0133), credited for items 1 and 2
  as presented in G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed.,
  Cambridge University Press (2009),
  [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §2.9, pp. 56–68, and
  credited for the ellipsoidal inhomogeneity equivalent-inclusion equation in item 3 as presented in
  T. Mura, *Micromechanics of Defects in Solids*, 2nd ed., Martinus Nijhoff / Springer Netherlands
  (1987), [DOI:10.1007/978-94-009-3489-4](https://doi.org/10.1007/978-94-009-3489-4), Chapter 4
  (Ellipsoidal inhomogeneities), pp. 177–239 (not read; unverified).
- G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University
  Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753),
  §2.9, pp. 56–68, for items 1 and 2 (not read; unverified).
- T. Mura, *Micromechanics of Defects in Solids*, 2nd ed., Martinus Nijhoff / Springer Netherlands
  (1987), [DOI:10.1007/978-94-009-3489-4](https://doi.org/10.1007/978-94-009-3489-4), Chapter 4
  (Ellipsoidal inhomogeneities), pp. 177–239, for item 3 (not read; unverified). -/
public theorem_wanted eshelby_ellipsoidal_inclusion_theorem :
    ∃ Sf : ℝ → (Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
      (∀ ν (a : Fin 3 → ℝ) (t : ℝ), 0 < t → Sf ν (t • a) = Sf ν a) ∧
      ∀ (lam μ : ℝ) (a : Fin 3 → ℝ), 0 < μ → 0 < 3 * lam + 2 * μ → (∀ i, 0 < a i) →
        let ν := lam / (2 * (lam + μ))
        let S := Sf ν a
        let C := isoC lam μ
        (∀ (es : Fin 3 → Fin 3 → ℝ) (u : (Fin 3 → ℝ) → Fin 3 → ℝ),
          (∀ k l, es k l = es l k) →
          IsWeakInclusionSolution (ellipsoid a) C C
            (fun x k l => open Classical in if x ∈ ellipsoid a then es k l else 0) u →
          GradDecays u →
          ∀ x ∈ ellipsoid a, DifferentiableAt ℝ u x →
            (∀ i j, (pd (fun y => u y i) j x + pd (fun y => u y j) i x) / 2 = tact S es i j) ∧
            ∀ i j, ∑ k, ∑ l, C i j k l * ((pd (fun y => u y k) l x +
              pd (fun y => u y l) k x) / 2 - es k l) =
                tact C (fun k l => tact S es k l - es k l) i j) ∧
        ((∀ i, a i = a 0) → ∀ i j k l,
          S i j k l = (5 * ν - 1) / (15 * (1 - ν)) * kd i j * kd k l +
            (4 - 5 * ν) / (15 * (1 - ν)) * (kd i k * kd j l + kd i l * kd j k)) ∧
        (∀ (lam' μ' : ℝ) (einf : Fin 3 → Fin 3 → ℝ) (u : (Fin 3 → ℝ) → Fin 3 → ℝ),
          0 < μ' → 0 < 3 * lam' + 2 * μ' →
          (∀ k l, einf k l = einf l k) →
          let L : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ := fun e i j =>
            e i j + tact S (isoCompliance lam μ (fun k l => tact (isoC lam' μ') e k l -
              tact C e k l)) i j
          (∀ e e', (∀ k l, e k l = e l k) → (∀ k l, e' k l = e' l k) → L e = L e' → e = e') →
          IsWeakInclusionSolution (ellipsoid a) (isoC lam' μ') C (fun _ _ _ => 0)
            (fun x i => u x i + ∑ j, einf i j * x j) →
          GradDecays u →
          ∃ e : Fin 3 → Fin 3 → ℝ, L e = einf ∧ ∀ x ∈ ellipsoid a, DifferentiableAt ℝ u x →
            ∀ i j, einf i j + (pd (fun y => u y i) j x + pd (fun y => u y j) i x) / 2 = e i j)

end

end WantedExt.EarthScience.RockPhysicsPoroelasticityHomogenizationWanted
