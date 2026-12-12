/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.TwoDimensionalPatlakKellerSegel
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.Support

/-!
# Morphogenesis and chemotactic collapse

Formal target statements for five theorems of biological pattern formation:

1. **Herrero–Velázquez chemotactic collapse (1996, 1997):** the two-dimensional
   parabolic–elliptic Patlak–Keller–Segel system has radial solutions that blow up in finite time
   `T`, concentrating the quantized mass `8π` at the origin on top of an integrable background, with
   core profile the stationary soliton `U(y) = 8 / (1 + ‖y‖²)²` at the logarithmically corrected
   collapse scale `C √(T - t) exp(-√(|ln (T - t)| / 2))`.
2. **Atela–Golé–Hotton / Douady–Couder Fibonacci phyllotaxis (1996, 2002):** along the Fibonacci
   branch of the van Iterson diagram, helical lattices are rhombic with opposed parastichy pair
   `(F_k, F_{k+1})`, are fixed points of Hofmeister's max–min placement rule, switch to
   `(F_{k+1}, F_{k+2})` at hexagonal lattices as the rise decreases, and have divergence converging
   to `1 / φ²` turns (the golden angle `2π / φ²`).
3. **Ben Amar–Goriely morphoelastic surface instability (2005):** for an incompressible
   neo-Hookean half-space growing laterally under lateral constraint, `F = A G` produces a
   compressive residual stress, and the incremental equilibrium problem has a nontrivial
   surface mode exactly at the critical growth factor `γc`, the positive root of
   `γ⁶ - 3γ⁴ - γ² - 1 = 0` (Biot's condition in growth form).
4. **Wei–Winter / Ward–Wei Gierer–Meinhardt spikes:** the explicit homoclinic ground state
   `w(y) = (3/2) sech²(y/2)` of `w'' - w + w² = 0` and Wei's nonlocal eigenvalue theorem, the
   spectral criterion behind the competition and Hopf thresholds of spike patterns.
5. **Oster–Murray–Harris mechanochemical morphogenesis (1983):** the dispersion relation of the
   one-dimensional linearized mechanical model and the critical traction `τc` above which a finite
   band of wavenumbers is unstable.

Sources:
- M. A. Herrero and J. J. L. Velázquez, *Singularity patterns in a chemotaxis model*,
  Math. Ann. 306 (1996), 583–623.
- M. A. Herrero and J. J. L. Velázquez, *A blow-up mechanism for a chemotaxis model*,
  Ann. Sc. Norm. Super. Pisa Cl. Sci. (4) 24 (1997), 633–683.
- P. Raphaël and R. Schweyer, *On the stability of critical chemotactic aggregation*,
  Math. Ann. 359 (2014), 267–377.
- C. Collot, T. Ghoul, N. Masmoudi and V. T. Nguyen, *Refined description and stability for
  singular solutions of the 2D Keller–Segel system*, Comm. Pure Appl. Math. 75 (2022).
- P. Atela, C. Golé and S. Hotton, *A dynamical system for plant pattern formation: a rigorous
  analysis*, J. Nonlinear Sci. 12 (2002), 641–676.
- S. Douady and Y. Couder, *Phyllotaxis as a dynamical self organizing process I–III*,
  J. Theor. Biol. 178 (1996), 255–312.
- M. A. Biot, *Surface instability of rubber in compression*, Appl. Sci. Res. A 12 (1963),
  168–182.
- M. Ben Amar and A. Goriely, *Growth and instability in elastic tissues*, J. Mech. Phys. Solids
  53 (2005), 2284–2319.
- A. Goriely, *The Mathematics and Mechanics of Biological Growth*, Springer, 2017.
- J. Wei, *On single interior spike solutions of the Gierer–Meinhardt system: uniqueness and
  spectrum estimates*, European J. Appl. Math. 10 (1999), 353–378.
- J. Wei and M. Winter, *Spikes for the two-dimensional Gierer–Meinhardt system: the weak coupling
  case*, J. Nonlinear Sci. 11 (2001), 415–458.
- M. J. Ward and J. Wei, *Hopf bifurcations and oscillatory instabilities of spike solutions for
  the one-dimensional Gierer–Meinhardt model*, J. Nonlinear Sci. 13 (2003), 209–264.
- G. F. Oster, J. D. Murray and A. K. Harris, *Mechanical aspects of mesenchymal morphogenesis*,
  J. Embryol. Exp. Morphol. 78 (1983), 83–125.
- J. D. Murray, *Mathematical Biology II: Spatial Models and Biomedical Applications*, 3rd ed.,
  Springer, 2003, Chapter 6.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped ContDiff Matrix

namespace WantedExt.Biology.MorphogenesisChemotacticCollapseWanted

open WantedExt.Biology.TwoDimensionalPatlakKellerSegelWanted

/-! ## Herrero–Velázquez chemotactic collapse -/

/-- The stationary Keller–Segel soliton `U(y) = 8 / (1 + ‖y‖ ^ 2) ^ 2` on the plane. With
`V(y) = -2 log (1 + ‖y‖ ^ 2)` it solves `-ΔV = U` and `∇U - U ∇V = 0`, and its mass is `8π`. -/
noncomputable def kellerSegelSoliton (y : Plane) : ℝ :=
  8 / (1 + ‖y‖ ^ 2) ^ 2

/-- The Herrero–Velázquez collapse scale `C * √(T - t) * exp (-√(|log (T - t)| / 2))` at time
`t < T` with prefactor `C`. -/
noncomputable def collapseScale (C T t : ℝ) : ℝ :=
  C * Real.sqrt (T - t) * Real.exp (-Real.sqrt (|Real.log (T - t)| / 2))

/-- **Herrero–Velázquez chemotactic collapse with quantized `8π` concentration** (Herrero and
Velázquez 1996, 1997; on the whole plane Raphaël and Schweyer 2014 and Collot, Ghoul, Masmoudi and
Nguyen 2022). The soliton `kellerSegelSoliton` has mass `∫ U = 8π`, and there are `T > 0`,
initial data `u₀` and a classical solution `(u, v)` with:

1. `u₀` smooth, nonnegative, integrable, radial (`u₀ x = u₀ y` when `‖x‖ = ‖y‖`), with
   supercritical mass `8π < mass u₀`;
2. `IsPKSSolution 1 u₀ T u v`: a classical solution on `ℝ² × (0, T)` of the whole-plane
   parabolic–elliptic Patlak–Keller–Segel system `∂ₜu = Δu - ∇ · (u ∇v)`, `-Δv = u`, with
   `v` the Newtonian potential of `u`;
3. every time slice `u(·, t)`, `0 < t < T`, radial;
4. (quantized concentration) an integrable `f ≥ 0` such that `u(·, t) → 8π δ₀ + f` as `t → T⁻`
   against every continuous compactly supported test function `φ`:
   `∫ φ u(·, t) → 8π φ 0 + ∫ φ f`;
5. (collapse profile) a prefactor `C > 0` such that with `R(t) = collapseScale C T t`, for every
   `y`, `R(t) ^ 2 * u (R(t) • y) t → U y` as `t → T⁻`. -/
theorem_wanted chemotactic_collapse_blowup_profile :
    (∫ y, kellerSegelSoliton y) = 8 * Real.pi ∧
    ∃ T : ℝ, 0 < T ∧ ∃ u₀ : Plane → ℝ, ∃ u v : Plane → ℝ → ℝ,
      ContDiff ℝ ∞ u₀ ∧ (∀ x, 0 ≤ u₀ x) ∧ Integrable u₀ ∧
      (∀ x y : Plane, ‖x‖ = ‖y‖ → u₀ x = u₀ y) ∧
      8 * Real.pi < mass u₀ ∧
      IsPKSSolution 1 u₀ T u v ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ x y : Plane, ‖x‖ = ‖y‖ → u x t = u y t) ∧
      (∃ f : Plane → ℝ, Integrable f ∧ (∀ x, 0 ≤ f x) ∧
        ∀ φ : Plane → ℝ, Continuous φ → HasCompactSupport φ →
          Tendsto (fun t => ∫ x, φ x * u x t) (𝓝[<] T)
            (𝓝 (8 * Real.pi * φ 0 + ∫ x, φ x * f x))) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ y : Plane,
        Tendsto (fun t => collapseScale C T t ^ 2 * u (collapseScale C T t • y) t) (𝓝[<] T)
          (𝓝 (kellerSegelSoliton y))

/-! ## Fibonacci phyllotaxis -/

/-- The signed angular offset `θ - round θ ∈ [-1/2, 1/2)` of an angle `θ` measured in turns, so
that `|angularOffset θ|` is the distance from `θ` to `0` on a circle of circumference `1`. -/
noncomputable def angularOffset (θ : ℝ) : ℝ :=
  θ - round θ

/-- Squared cylindrical distance between a new primordium at angle `θ` (in turns) on the rim and
the `j`-th previous primordium of the helical lattice with divergence `d` and rise `h`, which
sits at angle `j * d` and height `j * h`: `angularOffset (θ - j * d) ^ 2 + (j * h) ^ 2`. -/
noncomputable def primordiumSqDist (d h θ : ℝ) (j : ℕ) : ℝ :=
  angularOffset (θ - (j : ℝ) * d) ^ 2 + ((j : ℝ) * h) ^ 2

/-- The helical lattice with divergence `d` and rise `h` is rhombic with opposed parastichy pair
`(m, n)`: `1 ≤ m < n`, the primordia `m` and `n` are equally far from the rim point `0` and at
least as close as every previous primordium `j ≥ 1`, and they lie on opposite sides of `0`
(their angular offsets have opposite signs). -/
def IsOpposedRhombic (d h : ℝ) (m n : ℕ) : Prop :=
  1 ≤ m ∧ m < n ∧ primordiumSqDist d h 0 m = primordiumSqDist d h 0 n ∧
    (∀ j : ℕ, 1 ≤ j → primordiumSqDist d h 0 m ≤ primordiumSqDist d h 0 j) ∧
    angularOffset ((m : ℝ) * d) * angularOffset ((n : ℝ) * d) < 0

/-- **Fibonacci branch of phyllotactic fixed points** (Douady and Couder 1996; Atela, Golé and
Hotton 2002). There are transition rises `hk : ℕ → ℝ` and a divergence function `D` such that:

1. `hk 3 = √3 / 14` and `D (hk 3) = 5 / 14` (the hexagonal lattice with parastichies `(1, 2, 3)`);
2. `0 < hk (k + 1) < hk k` for every `k ≥ 3`, and `hk k → 0`;
3. `D` is continuous on `(0, hk 3]`;
4. for every `k ≥ 3` and every rise `η ∈ [hk (k + 1), hk k]`, the helical lattice with divergence
   `D η` and rise `η` is rhombic with opposed parastichy pair `(Nat.fib k, Nat.fib (k + 1))`, and
   it is a fixed point of Hofmeister's rule with a unique new site: every rim angle `θ` with
   `angularOffset θ ≠ 0` has some previous primordium `j ≥ 1` strictly closer than the nearest
   distance `primordiumSqDist (D η) η 0 (Nat.fib k)` from the lattice site `0`;
5. `D η → Real.goldenRatio⁻¹ ^ 2` turns as `η → 0⁺` (the golden angle `2π / φ²`).

Consecutive intervals share the endpoint `hk (k + 1)`, where the lattice is rhombic for both
`(F_k, F_{k+1})` and `(F_{k+1}, F_{k+2})`; this is the hexagonal transition
`(F_k, F_{k+1}) ↦ (F_{k+1}, F_{k+2})`. The statement concerns the fixed points of Hofmeister's
rule; their stability under the placement dynamics is not asserted. -/
theorem_wanted fibonacci_phyllotaxis_branch :
    ∃ hk : ℕ → ℝ, ∃ D : ℝ → ℝ,
      hk 3 = Real.sqrt 3 / 14 ∧ D (hk 3) = 5 / 14 ∧
      (∀ k : ℕ, 3 ≤ k → 0 < hk (k + 1) ∧ hk (k + 1) < hk k) ∧
      Tendsto hk atTop (𝓝 0) ∧
      ContinuousOn D (Set.Ioc 0 (hk 3)) ∧
      (∀ k : ℕ, 3 ≤ k → ∀ η ∈ Set.Icc (hk (k + 1)) (hk k),
        IsOpposedRhombic (D η) η (Nat.fib k) (Nat.fib (k + 1)) ∧
        ∀ θ : ℝ, angularOffset θ ≠ 0 → ∃ j : ℕ, 1 ≤ j ∧
          primordiumSqDist (D η) η θ j < primordiumSqDist (D η) η 0 (Nat.fib k)) ∧
      Tendsto D (𝓝[>] 0) (𝓝 (Real.goldenRatio⁻¹ ^ 2))

/-! ## Morphoelastic surface instability -/

/-- The lateral growth tensor `G = diag(γ, 1)` of a half-space growing by the factor `γ` along
its surface, in plane strain. -/
def growthTensor (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![γ, 0; 0, 1]

/-- The total deformation gradient `F = diag(1, γ)` of the laterally constrained grown half-space:
no lateral displacement, thickening by `γ` normal to the surface. -/
def grownDeformation (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, γ]

/-- The elastic accommodation tensor `A = diag(γ⁻¹, γ)` of the laterally constrained grown
half-space. -/
noncomputable def elasticTensor (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![γ⁻¹, 0; 0, γ]

/-- The Cauchy stress `σ = μ A Aᵀ - p I` of an incompressible neo-Hookean material with shear
modulus `μ`, elastic deformation `A` and Lagrange-multiplier pressure `p`. -/
noncomputable def neoHookeanCauchyStress (μ p : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  μ • (A * Aᵀ) - p • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Plane-strain incremental surface mode with wavenumber `k` of an incompressible neo-Hookean
half-space `x₂ < 0` with shear modulus `μ`, prestretched by `diag(l₁, l₂)` and held traction-free
on `x₂ = 0` by the base pressure `μ * l₂ ^ 2`. The incremental displacement
`(U₁ x₂ sin (k x₁), U₂ x₂ cos (k x₁))` and incremental pressure `P x₂ cos (k x₁)` satisfy:
smoothness (`U₁, U₂` are `C²`, `P` is `C¹`); for `x₂ < 0` the incremental equilibrium equations
`μ (l₂² U₁'' - l₁² k² U₁) = -k P` and `μ (l₂² U₂'' - l₁² k² U₂) = P'` and incompressibility
`k U₁ + U₂' = 0`; at `x₂ = 0` the incremental traction-free conditions `U₁' - k U₂ = 0` (shear)
and `2 μ l₂² U₂' - P = 0` (normal); and decay of `U₁`, `U₂`, `P` as `x₂ → -∞`. -/
def IsIncrementalSurfaceMode (μ l₁ l₂ k : ℝ) (U₁ U₂ P : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U₁ ∧ ContDiff ℝ 2 U₂ ∧ ContDiff ℝ 1 P ∧
    (∀ y : ℝ, y < 0 →
      μ * (l₂ ^ 2 * deriv (deriv U₁) y - l₁ ^ 2 * k ^ 2 * U₁ y) = -(k * P y) ∧
      μ * (l₂ ^ 2 * deriv (deriv U₂) y - l₁ ^ 2 * k ^ 2 * U₂ y) = deriv P y ∧
      k * U₁ y + deriv U₂ y = 0) ∧
    deriv U₁ 0 - k * U₂ 0 = 0 ∧
    2 * μ * l₂ ^ 2 * deriv U₂ 0 - P 0 = 0 ∧
    Tendsto U₁ atBot (𝓝 0) ∧ Tendsto U₂ atBot (𝓝 0) ∧ Tendsto P atBot (𝓝 0)

/-- **Growth-induced surface instability of a constrained growing half-space** (Biot 1963; Ben
Amar and Goriely 2005; Goriely 2017). Let `μ > 0` be the shear modulus. For every growth factor
`γ > 0`:

1. (multiplicative decomposition) `A G = F` with `A = elasticTensor γ`, `G = growthTensor γ`,
   `F = grownDeformation γ`, and `det A = 1`;
2. (residually stressed base state) with base pressure `p = μ γ²`, the Cauchy stress
   `σ = neoHookeanCauchyStress μ (μ * γ ^ 2) A` has `σ₂₂ = 0` and `σ₁₂ = 0` (traction-free
   surface) and lateral stress `σ₁₁ = μ (γ⁻² - γ²)`;
3. (bifurcation condition) for every wavenumber `k > 0`, the incremental problem
   `IsIncrementalSurfaceMode μ γ⁻¹ γ k` has a solution with `U₁` or `U₂` nonzero somewhere on
   `x₂ ≤ 0` if and only if `γ ^ 6 - 3 * γ ^ 4 - γ ^ 2 - 1 = 0`.

Moreover the polynomial has a unique positive root `γc`; it satisfies Biot's condition
`ξ ^ 3 + ξ ^ 2 + 3 * ξ - 1 = 0` for the stretch ratio `ξ = γc⁻¹ ^ 2`, and
`1.839 < γc < 1.8393`. The spherical- and cylindrical-shell thresholds `γc(n)` that the 2005
paper computes numerically are not asserted. -/
theorem_wanted growing_half_space_surface_instability (μ : ℝ) (hμ : 0 < μ) :
    (∀ γ : ℝ, 0 < γ →
      elasticTensor γ * growthTensor γ = grownDeformation γ ∧ (elasticTensor γ).det = 1 ∧
      neoHookeanCauchyStress μ (μ * γ ^ 2) (elasticTensor γ) 1 1 = 0 ∧
      neoHookeanCauchyStress μ (μ * γ ^ 2) (elasticTensor γ) 0 1 = 0 ∧
      neoHookeanCauchyStress μ (μ * γ ^ 2) (elasticTensor γ) 0 0 = μ * (γ⁻¹ ^ 2 - γ ^ 2) ∧
      ∀ k : ℝ, 0 < k →
        ((∃ U₁ U₂ P : ℝ → ℝ, IsIncrementalSurfaceMode μ γ⁻¹ γ k U₁ U₂ P ∧
            ∃ y : ℝ, y ≤ 0 ∧ (U₁ y ≠ 0 ∨ U₂ y ≠ 0)) ↔
          γ ^ 6 - 3 * γ ^ 4 - γ ^ 2 - 1 = 0)) ∧
    (∃! γc : ℝ, 0 < γc ∧ γc ^ 6 - 3 * γc ^ 4 - γc ^ 2 - 1 = 0) ∧
    ∀ γc : ℝ, 0 < γc → γc ^ 6 - 3 * γc ^ 4 - γc ^ 2 - 1 = 0 →
      (γc⁻¹ ^ 2) ^ 3 + (γc⁻¹ ^ 2) ^ 2 + 3 * γc⁻¹ ^ 2 - 1 = 0 ∧
      1.839 < γc ∧ γc < 1.8393

/-! ## Gierer–Meinhardt spikes -/

/-- The Gierer–Meinhardt activator ground state `w(y) = (3 / 2) * sech (y / 2) ^ 2` for the
exponent `p = 2`. -/
noncomputable def gmGroundState (y : ℝ) : ℝ :=
  3 / 2 * (Real.cosh (y / 2))⁻¹ ^ 2

/-- The derivative `w'(y) = -(3 / 2) * tanh (y / 2) * sech (y / 2) ^ 2` of `gmGroundState`. -/
noncomputable def gmGroundStateDeriv (y : ℝ) : ℝ :=
  -(3 / 2) * Real.tanh (y / 2) * (Real.cosh (y / 2))⁻¹ ^ 2

/-- **Homoclinic ground state of the Gierer–Meinhardt spike** (Wei 1999; Wei and Winter 2001).
With `w = gmGroundState` and `w' = gmGroundStateDeriv`:

1. for every `y`, `w` has derivative `w' y` at `y` and `w'` has derivative `w y - w y ^ 2`, so
   `w'' - w + w ^ 2 = 0`;
2. `w` is positive and even, and `w y → 0` as `y → ±∞`;
3. `∫ w = 6` and `∫ w ^ 2 = 6`;
4. (uniqueness) every `C²` function `v` with `v'' = v - v ^ 2`, `v > 0` and `v y → 0` as
   `y → ±∞` is a translate `v y = w (y - c)`. -/
theorem_wanted gierer_meinhardt_ground_state :
    (∀ y : ℝ, HasDerivAt gmGroundState (gmGroundStateDeriv y) y ∧
      HasDerivAt gmGroundStateDeriv (gmGroundState y - gmGroundState y ^ 2) y) ∧
    (∀ y : ℝ, 0 < gmGroundState y) ∧ (∀ y : ℝ, gmGroundState (-y) = gmGroundState y) ∧
    Tendsto gmGroundState atTop (𝓝 0) ∧ Tendsto gmGroundState atBot (𝓝 0) ∧
    (∫ y, gmGroundState y) = 6 ∧ (∫ y, gmGroundState y ^ 2) = 6 ∧
    ∀ v : ℝ → ℝ, ContDiff ℝ 2 v → (∀ y, deriv (deriv v) y = v y - v y ^ 2) →
      (∀ y, 0 < v y) → Tendsto v atTop (𝓝 0) → Tendsto v atBot (𝓝 0) →
      ∃ c : ℝ, ∀ y, v y = gmGroundState (y - c)

/-- The Gierer–Meinhardt nonlocal eigenvalue operator with coupling `γ` for the exponents
`p = r = 2`:
`L φ = φ'' - φ + 2 w φ - γ * ((∫ w φ) / (∫ w ^ 2)) * w ^ 2`, with `w = gmGroundState`. -/
noncomputable def gmNonlocalOperator (γ : ℝ) (φ : ℝ → ℂ) (y : ℝ) : ℂ :=
  deriv (deriv φ) y - φ y + 2 * (gmGroundState y : ℂ) * φ y -
    (γ : ℂ) * ((∫ z, (gmGroundState z : ℂ) * φ z) / ((∫ z, gmGroundState z ^ 2 : ℝ) : ℂ)) *
      ((gmGroundState y ^ 2 : ℝ) : ℂ)

/-- **Wei's nonlocal eigenvalue theorem for Gierer–Meinhardt spikes** (Wei 1999; Ward and Wei
2003). Consider eigenpairs `L φ = ν φ` of `L = gmNonlocalOperator γ` with `ν ∈ ℂ` and `φ : ℝ → ℂ`
nonzero, `C²`, and with `φ`, `φ'`, `φ''` in `L²`.

1. (stability) If `γ > 1`, every such eigenvalue has `Re ν < 0`, or `ν = 0` with `φ` a complex
   multiple of the translation mode `gmGroundStateDeriv`.
2. (instability) If `γ < 1`, there is an eigenpair with a real eigenvalue `ν > 0`.

Multi-spike steady-state construction, explicit competition (`D_K`) and Hopf (`τ_H`) thresholds,
and Gray–Scott pulse-splitting thresholds are not asserted here. -/
theorem_wanted gierer_meinhardt_nonlocal_eigenvalue (γ : ℝ) :
    (1 < γ → ∀ (ν : ℂ) (φ : ℝ → ℂ), ContDiff ℝ 2 φ → MemLp φ 2 → MemLp (deriv φ) 2 →
      MemLp (deriv (deriv φ)) 2 → (∃ y, φ y ≠ 0) →
      (∀ y, gmNonlocalOperator γ φ y = ν * φ y) →
      ν.re < 0 ∨ (ν = 0 ∧ ∃ c : ℂ, ∀ y, φ y = c * (gmGroundStateDeriv y : ℂ))) ∧
    (γ < 1 → ∃ ν : ℝ, 0 < ν ∧ ∃ φ : ℝ → ℂ, ContDiff ℝ 2 φ ∧ MemLp φ 2 ∧
      MemLp (deriv φ) 2 ∧ MemLp (deriv (deriv φ)) 2 ∧ (∃ y, φ y ≠ 0) ∧
      ∀ y, gmNonlocalOperator γ φ y = (ν : ℂ) * φ y)

/-! ## Oster–Murray–Harris mechanochemical morphogenesis -/

/-- The cell traction stress `τ n ρ / (1 + lam n ^ 2)` exerted by cells of density `n` on
extracellular matrix of density `ρ`, with traction strength `τ` and saturation `lam`. -/
noncomputable def cellTraction (τ lam n ρ : ℝ) : ℝ :=
  τ * n * ρ / (1 + lam * n ^ 2)

/-- Time derivative `∂ₜf (t, x)`. -/
noncomputable def timeD (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => f s x) t

/-- Space derivative `∂ₓf (t, x)`. -/
noncomputable def spaceD (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun z => f t z) x

/-- The one-dimensional Oster–Murray–Harris model linearized at the uniform state
`(n₀, ρ₀, 0)`, for perturbations `n, ρ, u` of cell density, matrix density and displacement, with
cell diffusivity `D`, haptotaxis `α`, viscosity `μ`, elastic modulus `E`, long-range elasticity
`β`, tethering `s` and traction derivatives `Tn = ∂T/∂n`, `Tρ = ∂T/∂ρ` at the uniform state:
`∂ₜn = D ∂ₓ²n - α n₀ ∂ₓ²ρ - n₀ ∂ₓ∂ₜu` (diffusion, haptotaxis, advection by the matrix),
`∂ₜρ + ρ₀ ∂ₓ∂ₜu = 0` (matrix conservation) and
`∂ₓ(μ ∂ₓ∂ₜu + E ∂ₓu - E β ∂ₓ³u + Tn n + Tρ ρ) = s ρ₀ u` (Kelvin–Voigt force balance with
traction and tethering). -/
def IsLinearizedOMHSolution (D α μ E β s n₀ ρ₀ Tn Tρ : ℝ) (n ρ u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x : ℝ,
    timeD n t x = D * spaceD (spaceD n) t x - α * n₀ * spaceD (spaceD ρ) t x -
      n₀ * spaceD (timeD u) t x ∧
    timeD ρ t x + ρ₀ * spaceD (timeD u) t x = 0 ∧
    spaceD (fun t' x' => μ * spaceD (timeD u) t' x' + E * spaceD u t' x' -
        E * β * spaceD (spaceD (spaceD u)) t' x' + Tn * n t' x' + Tρ * ρ t' x') t x =
      s * ρ₀ * u t x

/-- The Oster–Murray–Harris dispersion function at wavenumber `k` and growth rate `σ`:
`(μ k² σ + E k² + E β k⁴ + s ρ₀ - ρ₀ Tρ k²) (σ + D k²) - n₀ Tn k² (σ + α ρ₀ k²)`. -/
def omhDispersion (D α μ E β s n₀ ρ₀ Tn Tρ k σ : ℝ) : ℝ :=
  (μ * k ^ 2 * σ + E * k ^ 2 + E * β * k ^ 4 + s * ρ₀ - ρ₀ * Tρ * k ^ 2) * (σ + D * k ^ 2) -
    n₀ * Tn * k ^ 2 * (σ + α * ρ₀ * k ^ 2)

/-- **Oster–Murray–Harris dispersion relation** (Oster, Murray and Harris 1983; Murray 2003,
Ch. 6). For every wavenumber `k > 0` and growth rate `σ ≠ 0` with `σ + D k² ≠ 0`, the linearized
model `IsLinearizedOMHSolution` has a normal-mode solution
`n = N e^{σt} cos (k x)`, `ρ = R e^{σt} cos (k x)`, `u = U e^{σt} sin (k x)` with
`(N, R, U) ≠ 0` if and only if `omhDispersion D α μ E β s n₀ ρ₀ Tn Tρ k σ = 0`. -/
theorem_wanted omh_dispersion_relation (D α μ E β s n₀ ρ₀ Tn Tρ k σ : ℝ) (hk : 0 < k)
    (hσ : σ ≠ 0) (hσD : σ + D * k ^ 2 ≠ 0) :
    (∃ N R U : ℝ, (N ≠ 0 ∨ R ≠ 0 ∨ U ≠ 0) ∧
      IsLinearizedOMHSolution D α μ E β s n₀ ρ₀ Tn Tρ
        (fun t x => N * Real.exp (σ * t) * Real.cos (k * x))
        (fun t x => R * Real.exp (σ * t) * Real.cos (k * x))
        (fun t x => U * Real.exp (σ * t) * Real.sin (k * x))) ↔
      omhDispersion D α μ E β s n₀ ρ₀ Tn Tρ k σ = 0

/-- The critical traction
`τc = (1 + lam n₀²)² (E + 2 √(E β s ρ₀)) / (2 n₀ ρ₀)` of the mechanical Oster–Murray–Harris
model. -/
noncomputable def omhCriticalTraction (lam E β s n₀ ρ₀ : ℝ) : ℝ :=
  (1 + lam * n₀ ^ 2) ^ 2 * (E + 2 * Real.sqrt (E * β * s * ρ₀)) / (2 * n₀ * ρ₀)

/-- **Oster–Murray–Harris mechanical aggregation threshold** (Oster, Murray and Harris 1983;
Murray 2003, Ch. 6). Let `μ, E, β, s, n₀, ρ₀ > 0`, `lam ≥ 0` and traction strength `τ`, and use
the traction derivatives `Tn = τ ρ₀ (1 - lam n₀²) / (1 + lam n₀²)²` and
`Tρ = τ n₀ / (1 + lam n₀²)` of `cellTraction τ lam` at `(n₀, ρ₀)`. Then:

1. `Tn` and `Tρ` are the partial derivatives (`HasDerivAt`) of `cellTraction τ lam` in `n` and in
   `ρ` at `(n₀, ρ₀)`, and `n₀ Tn + ρ₀ Tρ = 2 τ n₀ ρ₀ / (1 + lam n₀²)²`;
2. without cell motility and haptotaxis (`D = α = 0`), some wavenumber `k > 0` has a growth rate
   `σ > 0` solving `omhDispersion 0 0 μ E β s n₀ ρ₀ Tn Tρ k σ = 0` if and only if
   `τ > τc = omhCriticalTraction lam E β s n₀ ρ₀`;
3. if `τ > τc`, writing `τ' = n₀ Tn + ρ₀ Tρ` and `Δ = (τ' - E)² - 4 E β s ρ₀ > 0`, the
   wavenumbers `k > 0` with such a `σ > 0` are exactly those with `k₋ < k < k₊`, where
   `k±² = ((τ' - E) ± √Δ) / (2 E β)` and `0 < k₋ < k₊`. -/
theorem_wanted omh_mechanical_traction_threshold (μ E β s n₀ ρ₀ lam τ : ℝ) (hμ : 0 < μ)
    (hE : 0 < E) (hβ : 0 < β) (hs : 0 < s) (hn₀ : 0 < n₀) (hρ₀ : 0 < ρ₀) (hlam : 0 ≤ lam) :
    let Tn := τ * ρ₀ * (1 - lam * n₀ ^ 2) / (1 + lam * n₀ ^ 2) ^ 2
    let Tρ := τ * n₀ / (1 + lam * n₀ ^ 2)
    let τc := omhCriticalTraction lam E β s n₀ ρ₀
    HasDerivAt (fun n => cellTraction τ lam n ρ₀) Tn n₀ ∧
    HasDerivAt (fun ρ => cellTraction τ lam n₀ ρ) Tρ ρ₀ ∧
    n₀ * Tn + ρ₀ * Tρ = 2 * τ * n₀ * ρ₀ / (1 + lam * n₀ ^ 2) ^ 2 ∧
    ((∃ k : ℝ, 0 < k ∧ ∃ σ : ℝ, 0 < σ ∧ omhDispersion 0 0 μ E β s n₀ ρ₀ Tn Tρ k σ = 0) ↔
      τc < τ) ∧
    (τc < τ →
      let τ' := n₀ * Tn + ρ₀ * Tρ
      let Δ := (τ' - E) ^ 2 - 4 * E * β * s * ρ₀
      let kMinus := Real.sqrt (((τ' - E) - Real.sqrt Δ) / (2 * E * β))
      let kPlus := Real.sqrt (((τ' - E) + Real.sqrt Δ) / (2 * E * β))
      0 < Δ ∧ 0 < kMinus ∧ kMinus < kPlus ∧
      ∀ k : ℝ, 0 < k →
        ((∃ σ : ℝ, 0 < σ ∧ omhDispersion 0 0 μ E β s n₀ ρ₀ Tn Tρ k σ = 0) ↔
          kMinus < k ∧ k < kPlus))

end WantedExt.Biology.MorphogenesisChemotacticCollapseWanted
