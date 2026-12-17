/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Domains.Biology.Dynamics.TuringPatterns
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Domains.Biology.Dynamics.PlanarStability
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.Analysis.ODE.RectangularInvariant
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Order.IntermediateValue

/-!
# Predator–prey model with fear, prey refuge and additional food

Saha, Pal and Melnik's model: prey `u` and predator `v` biomasses satisfy

  `u' = r u / (1 + ω v) - d u - p u² - a (1 - m) u v / (s + (1 - m) u + l v)`,
  `v' = c a ((1 - m) u + η A) v / (s + (1 - m) u + l v) - μ₁ v - μ₂ v²`,

with `s = b + α η A`. The standing assumptions, `Params.Admissible`, are those of the source's
Section 2: every parameter is positive, `d < r`, `c < 1`, and `m ≤ 1` since `m` is a fraction.
In the source's reading, fear of predators divides the prey birth rate by `1 + ω v`, a fraction `m`
of the prey hides in a refuge, and predators also eat an additional food of biomass `A`
(quality `α`, encounter rate `η`) through a Beddington–DeAngelis response with interference `l`,
and compete at rate `μ₂`.

In space both species also diffuse, with coefficients `d₁` and `d₂`
(`Params.IsSpatialSolution`, the source's system (5)). In the nonlocal version the fear term of the
prey at `x` sees the predator density `(φ ∗ v)(x) = ∫ φ(x - y) v(y) dy` averaged by a kernel `φ`
(`Params.IsNonlocalSolution`, the source's system (6)), for which the source takes a kernel of
nonlocal fear (`IsFearKernel`).

## Main results

Except for `turing_instability`, which needs only positive diffusion coefficients, and
`homogeneous_steadyState_iff`, which needs no sign condition, the results assume
`Params.Admissible`.

* `wellPosed`: forward solutions start from every state of the closed quadrant; one that starts
  there stays in it and is bounded, and `limsup u ≤ ū = (r - d) / p` and
  `limsup v ≤ c a ((1 - m) ū + η A) / (s μ₂)`.
* `not_isLyapunovStable_e₀`: the extinction state `E₀ = (0, 0)` is unstable.
* `e₁_stability`: the predator-free state `E₁ = ((r - d) / p, 0)` is locally exponentially stable
  if `(c a - μ₁) (1 - m) ū < μ₁ s - c a η A` and unstable under the reverse strict inequality;
  in terms of the predation coefficient these are `a < a_TC₁` and `a > a_TC₁`, and at
  `a = a_TC₁` the Jacobian at `E₁` is singular.
* `preyFree`, `e₂_stability`: a prey-free state `(0, v)` with `v > 0` exists exactly
  when `μ₁ s < c a η A`, and then it is `E₂ = (0, ṽ)`; `E₂` is locally exponentially stable if
  `ω (d l + a (1 - m)) ṽ² + (d s ω + a (1 - m) - (r - d) l) ṽ - (r - d) s > 0`, unstable if this
  expression is negative, and its Jacobian is singular where it vanishes.
* `turing_instability`: for the local reaction–diffusion model with diffusion
  coefficients `d₁, d₂ > 0`, every Fourier mode whose squared wavenumber lies strictly between
  the roots of `d₁ d₂ k⁴ - (d₂ a₁₁ + d₁ a₂₂) k² + det J` is unstable, where `J = (aᵢⱼ)` is the
  Jacobian of the kinetics at any state; the homogeneous mode is stable when `tr J < 0 < det J`.
* `homogeneous_steadyState_iff`: for a kernel with integral `1`, a constant pair of densities
  solves the spatial model, and solves the nonlocal model, exactly when it is an equilibrium of the
  kinetics.

## Implementation notes

The field is defined by the formulas above on all of `ℝ²`, with a quotient by zero read as `0`;
on the closed quadrant the two denominators are at least `1` and `s`. Stability is
`IsLocallyExponentiallyStable`, which implies local asymptotic stability, and instability is the
failure of `IsLyapunovStable`; both refer to forward solutions, which exist from every state of
the closed quadrant. The instability proofs follow a prey or predator coordinate that grows at a
positive per-capita rate near the equilibrium (`not_isLyapunovStable_of_growth`).

Of the source's transcritical-bifurcation claims (Theorem 3.3), only the stability switches are
proved, with a singular Jacobian at the threshold. A transcritical bifurcation also needs
Sotomayor's nondegeneracy conditions; they are neither proved nor assumed here, and at `E₁` one of
them fails for some admissible parameters.
The Hopf bifurcation at the coexistence state is the wanted statement
`WantedExt.Biology.Ecology.FearRefugeAdditionalFoodWanted.hopf_bifurcation`. Of the spatial and
nonlocal models only the definitions and their spatially homogeneous steady states are formalized;
the source's Turing analysis of the nonlocal model (its Appendix B) and its simulated patterns are
not treated. Both models are written on the whole space, with the source's periodic boundary
conditions as periodicity in each coordinate, and with Lean's conventions: a quotient by zero is
`0`, and so is the integral of a function that is not integrable.

## References

* [S. Saha, S. Pal and R. Melnik, *Analysis of the impact of fear in the presence of additional
  food and prey refuge with nonlocal predator-prey models* (Section 2, Eqs. (4)–(6), Theorems
  3.1–3.3 and 3.5, Eqs. (8)–(12), and Appendix A)][saha2025fear], published in Ecological
  Modelling 505 (2025), 111103; the numbering is that of arXiv:2310.01392v3.
-/

@[expose] public section

open Set Filter Topology
open MathlibExt.Analysis.ODE
open MathlibExt.Biology.Dynamics.TuringPatterns

namespace Domains.Biology.Ecology.FearRefugeAdditionalFood

/-- **Parameters of the predator–prey model with fear, prey refuge and additional food.** No sign
constraints are built in; `Params.Admissible` collects the standing ones and the biological meaning
of each parameter, and each theorem states what it uses. Saha, Pal and Melnik take every
parameter positive, with `r > d`, `c` in `(0, 1)` and `m` the fraction of prey in a refuge.

Source: S. Saha, S. Pal and R. Melnik, Ecological Modelling 505 (2025), 111103,
arXiv:2310.01392v3, Section 2, Eqs. (1)–(4). -/
structure Params where
  /-- Prey birth parameter `r`. -/
  r : ℝ
  /-- Prey death parameter `d`. -/
  d : ℝ
  /-- Prey competition parameter `p`. -/
  p : ℝ
  /-- Predation coefficient `a`. -/
  a : ℝ
  /-- Refuge parameter `m`. -/
  m : ℝ
  /-- Response parameter `b`. -/
  b : ℝ
  /-- Food-quality parameter `α`. -/
  α : ℝ
  /-- Detection parameter `η`. -/
  η : ℝ
  /-- Additional-food parameter `A`. -/
  A : ℝ
  /-- Conversion coefficient `c`. -/
  c : ℝ
  /-- Predator death parameter `μ₁`. -/
  μ₁ : ℝ
  /-- Predator competition parameter `μ₂`. -/
  μ₂ : ℝ
  /-- Fear parameter `ω`. -/
  ω : ℝ
  /-- Interference parameter `l`. -/
  l : ℝ

namespace Params

variable (P : Params)

/-- **Standing assumptions of the predator–prey model with fear, refuge and additional food.**
Every parameter is positive, `d < r`, `c < 1` and `m ≤ 1`.

With these assumptions the parameters have their biological meaning: `r` is the prey birth rate,
`d` and `p` its natural death and intraspecific competition rates, `a` the maximum predation rate,
`m` the fraction of prey in a refuge, `b` the normalization constant of the functional response,
`A` the biomass of an additional food, `α` its quality relative to the prey and `η` the predator's
ability to detect it, `c` the efficiency with which food is converted into predator biomass, `μ₁`
and `μ₂` the predator's natural mortality and intraspecific competition rates, `ω` the level of
fear and `l` the predator interference.

Source: S. Saha, S. Pal and R. Melnik, arXiv:2310.01392v3, Section 2: the meaning of each
parameter, "c is a quantity from (0, 1)", "m is the fraction of prey hiding", and, after Eq. (4),
"The system parameters are chosen to be positive along with r > d". -/
structure Admissible : Prop where
  r_pos : 0 < P.r
  d_pos : 0 < P.d
  p_pos : 0 < P.p
  a_pos : 0 < P.a
  m_pos : 0 < P.m
  m_le_one : P.m ≤ 1
  b_pos : 0 < P.b
  α_pos : 0 < P.α
  η_pos : 0 < P.η
  A_pos : 0 < P.A
  c_pos : 0 < P.c
  c_lt_one : P.c < 1
  μ₁_pos : 0 < P.μ₁
  μ₂_pos : 0 < P.μ₂
  ω_pos : 0 < P.ω
  l_pos : 0 < P.l
  d_lt_r : P.d < P.r

-- The constant `s = b + α η A` of the functional response.
def s : ℝ := P.b + P.α * P.η * P.A

-- Denominator of the functional response. `s + (1 - m) u + l v` at the state `x = (u, v)`.
def den (x : Fin 2 → ℝ) : ℝ := P.s + (1 - P.m) * x 0 + P.l * x 1

/-- **Vector field of the predator–prey model with fear, refuge and additional food.** At a
state `x = (u, v)`, with prey biomass `u` and predator biomass `v`, the field is
`(r u / (1 + ω v) - d u - p u² - a (1 - m) u v / D, c a ((1 - m) u + η A) v / D - μ₁ v - μ₂ v²)`
with `D = s + (1 - m) u + l v` and `s = b + α η A`. The formula is used on all of `ℝ²`, with a
quotient by zero read as `0`. Saha, Pal and Melnik's system (4) is this field on the closed
quadrant `u, v ≥ 0`, under their standing assumptions, where no denominator vanishes.

Source: S. Saha, S. Pal and R. Melnik, arXiv:2310.01392v3, Eq. (4). -/
noncomputable def field (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![P.r * x 0 / (1 + P.ω * x 1) - P.d * x 0 - P.p * x 0 ^ 2 -
      P.a * (1 - P.m) * x 0 * x 1 / P.den x,
    P.c * P.a * ((1 - P.m) * x 0 + P.η * P.A) * x 1 / P.den x - P.μ₁ * x 1 - P.μ₂ * x 1 ^ 2]

-- Per-capita growth rates. `rate 0 x` is the prey's,
-- `r / (1 + ω v) - d - p u - a (1 - m) v / D`, and `rate 1 x` the predator's,
-- `c a ((1 - m) u + η A) / D - μ₁ - μ₂ v`, so that `field x i = x i * rate i x`
-- (`field_eq_mul_rate`).
noncomputable def rate (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  ![P.r / (1 + P.ω * x 1) - P.d - P.p * x 0 - P.a * (1 - P.m) * x 1 / P.den x,
    P.c * P.a * ((1 - P.m) * x 0 + P.η * P.A) / P.den x - P.μ₁ - P.μ₂ * x 1] i

/-- **Jacobian of the predator–prey model with fear, refuge and additional food.** At
`x = (u, v)`, with `D = s + (1 - m) u + l v` and `s = b + α η A`, its entries are
`a₁₁ = r / (1 + ω v) - a (1 - m) v (s + l v) / D² - d - 2 p u`,
`a₁₂ = -r ω u / (1 + ω v)² - a (1 - m) u (s + (1 - m) u) / D²`,
`a₂₁ = c a (1 - m) v (b + l v + η A (α - 1)) / D²` and
`a₂₂ = c a ((1 - m) u + η A) (s + (1 - m) u) / D² - μ₁ - 2 μ₂ v`, with quotients by zero read as
`0`. Saha, Pal and Melnik give these entries, their Eq. (8), as the Jacobian of system (4) at
states of the closed quadrant `u, v ≥ 0`.

Source: S. Saha, S. Pal and R. Melnik, arXiv:2310.01392v3, Eq. (8). -/
noncomputable def jac (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![P.r / (1 + P.ω * x 1) - P.a * (1 - P.m) * x 1 * (P.s + P.l * x 1) / P.den x ^ 2 - P.d -
      2 * P.p * x 0,
    -(P.r * P.ω * x 0 / (1 + P.ω * x 1) ^ 2) -
      P.a * (1 - P.m) * x 0 * (P.s + (1 - P.m) * x 0) / P.den x ^ 2;
    P.c * P.a * (1 - P.m) * x 1 * (P.b + P.l * x 1 + P.η * P.A * (P.α - 1)) / P.den x ^ 2,
    P.c * P.a * ((1 - P.m) * x 0 + P.η * P.A) * (P.s + (1 - P.m) * x 0) / P.den x ^ 2 - P.μ₁ -
      2 * P.μ₂ * x 1]

-- Prey carrying level `ū = (r - d) / p`.
noncomputable def uBar : ℝ := (P.r - P.d) / P.p

-- Extinction state `E₀ = (0, 0)`.
def e₀ : Fin 2 → ℝ := ![0, 0]

-- Predator-free state `E₁ = (ū, 0)` with `ū = (r - d) / p`.
noncomputable def e₁ : Fin 2 → ℝ := ![P.uBar, 0]

-- Predator level of the prey-free state. The root
-- `ṽ = (-(μ₁ l + μ₂ s) + √((μ₁ l + μ₂ s)² + 4 μ₂ l (c a η A - μ₁ s))) / (2 μ₂ l)` of
-- `μ₂ l v² + (μ₁ l + μ₂ s) v - (c a η A - μ₁ s) = 0`, positive when `μ₁ s < c a η A` (with a square
-- root of a negative number read as `0`).
noncomputable def vTilde : ℝ :=
  (-(P.μ₁ * P.l + P.μ₂ * P.s) + Real.sqrt ((P.μ₁ * P.l + P.μ₂ * P.s) ^ 2 +
    4 * (P.μ₂ * P.l) * (P.c * P.a * P.η * P.A - P.μ₁ * P.s))) / (2 * (P.μ₂ * P.l))

-- Prey-free state `E₂ = (0, ṽ)`, sustained by the additional food.
noncomputable def e₂ : Fin 2 → ℝ := ![0, P.vTilde]

-- Stability threshold of the predation coefficient at `E₁` (the source's `a_TC₁`):
-- `a_TC₁ = μ₁ (s + (1 - m) ū) / (c (η A + (1 - m) ū))`.
noncomputable def aTC₁ : ℝ :=
  P.μ₁ * (P.s + (1 - P.m) * P.uBar) / (P.c * (P.η * P.A + (1 - P.m) * P.uBar))

-- Stability expression at `E₂`:
-- `ω (d l + a (1 - m)) v² + (d s ω + a (1 - m) - (r - d) l) v - (r - d) s`, evaluated at `v = ṽ`
-- in `e₂_stability`.
def e₂Expr (v : ℝ) : ℝ :=
  P.ω * (P.d * P.l + P.a * (1 - P.m)) * v ^ 2 +
    (P.d * P.s * P.ω + P.a * (1 - P.m) - (P.r - P.d) * P.l) * v - (P.r - P.d) * P.s

variable {P}

@[simp] theorem field_zero (x : Fin 2 → ℝ) : P.field x 0 = P.r * x 0 / (1 + P.ω * x 1) -
    P.d * x 0 - P.p * x 0 ^ 2 - P.a * (1 - P.m) * x 0 * x 1 / P.den x := rfl

@[simp] theorem field_one (x : Fin 2 → ℝ) : P.field x 1 =
    P.c * P.a * ((1 - P.m) * x 0 + P.η * P.A) * x 1 / P.den x - P.μ₁ * x 1 - P.μ₂ * x 1 ^ 2 :=
  rfl

@[simp] theorem rate_zero (x : Fin 2 → ℝ) : P.rate 0 x =
    P.r / (1 + P.ω * x 1) - P.d - P.p * x 0 - P.a * (1 - P.m) * x 1 / P.den x := rfl

@[simp] theorem rate_one (x : Fin 2 → ℝ) : P.rate 1 x =
    P.c * P.a * ((1 - P.m) * x 0 + P.η * P.A) / P.den x - P.μ₁ - P.μ₂ * x 1 := rfl

-- Kolmogorov form of the field. Each component of the field is the corresponding density
-- times its per-capita growth rate: `field x i = x i * rate i x`.
theorem field_eq_mul_rate (i : Fin 2) (x : Fin 2 → ℝ) : P.field x i = x i * P.rate i x := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, field_zero, rate_zero]
    ring
  · simp only [Fin.mk_one, Fin.isValue, field_one, rate_one]
    ring

namespace Admissible

variable (hP : P.Admissible)
include hP

theorem s_pos : 0 < P.s := by
  have := mul_pos (mul_pos hP.α_pos hP.η_pos) hP.A_pos
  unfold s
  linarith [hP.b_pos]

theorem uBar_pos : 0 < P.uBar := div_pos (by linarith [hP.d_lt_r]) hP.p_pos

theorem p_mul_uBar : P.p * P.uBar = P.r - P.d := by
  rw [uBar, mul_div_cancel₀ _ hP.p_pos.ne']

theorem one_sub_m_nonneg : 0 ≤ 1 - P.m := sub_nonneg.2 hP.m_le_one

-- On the closed quadrant the functional-response denominator is at least `s`.
theorem s_le_den {x : Fin 2 → ℝ} (h0 : 0 ≤ x 0) (h1 : 0 ≤ x 1) : P.s ≤ P.den x := by
  have := mul_nonneg hP.one_sub_m_nonneg h0
  have := mul_nonneg hP.l_pos.le h1
  unfold den
  linarith

theorem one_le_fear {x : Fin 2 → ℝ} (h1 : 0 ≤ x 1) : 1 ≤ 1 + P.ω * x 1 := by
  have := mul_nonneg hP.ω_pos.le h1
  linarith

end Admissible

-- The field vanishes at `E₀ = (0, 0)` and, if `p ≠ 0`, at `E₁ = ((r - d) / p, 0)`.
private theorem field_e₀ : P.field e₀ = 0 := by
  funext i
  fin_cases i <;> simp [e₀, den]

private theorem field_e₁ (hp : P.p ≠ 0) : P.field P.e₁ = 0 := by
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, field_zero, e₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, uBar]
    field_simp
    ring
  · simp [e₁]

-- `ṽ` solves `μ₂ l v² + (μ₁ l + μ₂ s) v - (c a η A - μ₁ s) = 0` and is positive when
-- `μ₁ s < c a η A`.
private theorem vTilde_spec (hP : P.Admissible) (hE : P.μ₁ * P.s < P.c * P.a * P.η * P.A) :
    0 < P.vTilde ∧ P.μ₂ * P.l * P.vTilde ^ 2 + (P.μ₁ * P.l + P.μ₂ * P.s) * P.vTilde -
      (P.c * P.a * P.η * P.A - P.μ₁ * P.s) = 0 := by
  have hA : 0 < P.μ₂ * P.l := mul_pos hP.μ₂_pos hP.l_pos
  have hB : 0 < P.μ₁ * P.l + P.μ₂ * P.s :=
    add_pos (mul_pos hP.μ₁_pos hP.l_pos) (mul_pos hP.μ₂_pos hP.s_pos)
  set B := P.μ₁ * P.l + P.μ₂ * P.s
  set C := P.c * P.a * P.η * P.A - P.μ₁ * P.s
  have hC : 0 < C := by simp only [C]; linarith
  have hD : 0 ≤ B ^ 2 + 4 * (P.μ₂ * P.l) * C := by positivity
  set q := Real.sqrt (B ^ 2 + 4 * (P.μ₂ * P.l) * C)
  have hq : q ^ 2 = B ^ 2 + 4 * (P.μ₂ * P.l) * C := Real.sq_sqrt hD
  have hqB : B < q := by
    rw [show B = Real.sqrt (B ^ 2) from (Real.sqrt_sq hB.le).symm]
    exact Real.sqrt_lt_sqrt (sq_nonneg B) (by nlinarith)
  have hv : P.vTilde = (-B + q) / (2 * (P.μ₂ * P.l)) := rfl
  have h2 : 2 * (P.μ₂ * P.l) * P.vTilde = -B + q := by
    rw [hv, mul_div_cancel₀ _ (by positivity)]
  refine ⟨by rw [hv]; exact div_pos (by linarith) (by positivity), ?_⟩
  have hmul : P.μ₂ * P.l * (P.μ₂ * P.l * P.vTilde ^ 2 + B * P.vTilde - C) = 0 := by
    linear_combination (1 / 4 : ℝ) * hq + (1 / 4 : ℝ) * (2 * (P.μ₂ * P.l) * P.vTilde + B + q) * h2
  exact (mul_eq_zero.1 hmul).resolve_left hA.ne'

-- Under `μ₁ s < c a η A`, the field vanishes at `E₂ = (0, ṽ)`.
private theorem field_e₂ (hP : P.Admissible) (hE : P.μ₁ * P.s < P.c * P.a * P.η * P.A) :
    P.field P.e₂ = 0 := by
  obtain ⟨hv, hq⟩ := vTilde_spec hP hE
  have hden : P.s + P.l * P.vTilde ≠ 0 := by
    have := mul_pos hP.l_pos hv
    linarith [hP.s_pos]
  funext i
  fin_cases i
  · simp [e₂]
  · simp only [Fin.mk_one, Fin.isValue, field_one, e₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, den, mul_zero, add_zero, zero_add]
    have key : P.c * P.a * (P.η * P.A) = (P.μ₁ + P.μ₂ * P.vTilde) * (P.s + P.l * P.vTilde) := by
      linear_combination (-1 : ℝ) * hq
    rw [key, show (P.μ₁ + P.μ₂ * P.vTilde) * (P.s + P.l * P.vTilde) * P.vTilde =
      (P.μ₁ + P.μ₂ * P.vTilde) * P.vTilde * (P.s + P.l * P.vTilde) by ring,
      mul_div_cancel_right₀ _ hden]
    ring

-- The Jacobian is the derivative of the field. At every state where `1 + ω v ≠ 0` and
-- `s + (1 - m) u + l v ≠ 0`, the field is Fréchet differentiable with Jacobian matrix `jac x`.
theorem hasFDerivAt_field {x : Fin 2 → ℝ} (h₁ : 1 + P.ω * x 1 ≠ 0) (h₂ : P.den x ≠ 0) :
    HasFDerivAt P.field (LinearMap.toContinuousLinearMap (Matrix.toLin' (P.jac x))) x := by
  have h₂' : P.s + (1 - P.m) * x 0 + P.l * x 1 ≠ 0 := h₂
  have hX := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x
  have hY := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x
  have hF := (hY.const_mul P.ω).const_add 1
  have hD : HasFDerivAt P.den _ x :=
    ((hX.const_mul (1 - P.m)).const_add P.s).add (hY.const_mul P.l)
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · change HasFDerivAt (fun y => P.field y 0) _ _
    simp only [field_zero, div_eq_mul_inv]
    refine (((((hX.const_mul P.r).fun_mul ((hasFDerivAt_inv h₁).comp x hF)).fun_sub
      (hX.const_mul P.d)).fun_sub ((hX.pow 2).const_mul P.p)).fun_sub
      (((hX.const_mul (P.a * (1 - P.m))).fun_mul hY).fun_mul
        ((hasFDerivAt_inv h₂).comp x hD))).congr_fderiv ?_
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two, jac, den]
    field_simp
    ring
  · change HasFDerivAt (fun y => P.field y 1) _ _
    simp only [field_one, div_eq_mul_inv]
    refine ((((((((hX.const_mul (1 - P.m)).add_const (P.η * P.A)).const_mul (P.c * P.a)).fun_mul
      hY).fun_mul ((hasFDerivAt_inv h₂).comp x hD)).fun_sub (hY.const_mul P.μ₁)).fun_sub
      ((hY.pow 2).const_mul P.μ₂))).congr_fderiv ?_
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two, jac, den, s]
    field_simp
    ring

/-! ### Linearization at the boundary equilibria -/

private theorem den_e₁_pos (hP : P.Admissible) : 0 < P.s + (1 - P.m) * P.uBar := by
  have := mul_nonneg hP.one_sub_m_nonneg hP.uBar_pos.le
  linarith [hP.s_pos]

-- Entries of the Jacobian at `E₁`: `a₁₁ = -p ū`, `a₂₁ = 0`, and `a₂₂` is the predator's
-- per-capita rate at `E₁`.
private theorem jac_e₁ (hP : P.Admissible) :
    P.jac P.e₁ 0 0 = -(P.p * P.uBar) ∧ P.jac P.e₁ 1 0 = 0 ∧ P.jac P.e₁ 1 1 = P.rate 1 P.e₁ := by
  have hD := (den_e₁_pos hP).ne'
  refine ⟨?_, ?_, ?_⟩
  · simp [jac, e₁]
    linarith [hP.p_mul_uBar]
  · simp [jac, e₁]
  · simp [jac, e₁, den]
    field_simp

-- The predator's per-capita rate at `E₁` is negative exactly under the stability condition
-- `(c a - μ₁) (1 - m) ū < μ₁ s - c a η A`, which says `a < a_TC₁`.
private theorem rate_e₁_neg_iff (hP : P.Admissible) :
    P.rate 1 P.e₁ < 0 ↔
      (P.c * P.a - P.μ₁) * (1 - P.m) * P.uBar < P.μ₁ * P.s - P.c * P.a * P.η * P.A := by
  have hD := den_e₁_pos hP
  simp only [rate_one, e₁, den, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
    sub_lt_iff_lt_add, zero_add]
  rw [div_lt_iff₀ hD]
  constructor <;> intro h <;> nlinarith

private theorem rate_e₁_pos_iff (hP : P.Admissible) :
    0 < P.rate 1 P.e₁ ↔
      P.μ₁ * P.s - P.c * P.a * P.η * P.A < (P.c * P.a - P.μ₁) * (1 - P.m) * P.uBar := by
  have hD := den_e₁_pos hP
  simp only [rate_one, e₁, den, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
    lt_sub_iff_add_lt, zero_add]
  rw [lt_div_iff₀ hD]
  constructor <;> intro h <;> nlinarith

private theorem aTC₁_lt_iff (hP : P.Admissible) :
    P.aTC₁ < P.a ↔
      P.μ₁ * P.s - P.c * P.a * P.η * P.A < (P.c * P.a - P.μ₁) * (1 - P.m) * P.uBar := by
  have hpos : 0 < P.c * (P.η * P.A + (1 - P.m) * P.uBar) := by
    have := mul_nonneg hP.one_sub_m_nonneg hP.uBar_pos.le
    have := mul_pos hP.η_pos hP.A_pos
    exact mul_pos hP.c_pos (by linarith)
  rw [aTC₁, div_lt_iff₀ hpos]
  constructor <;> intro h <;> nlinarith

private theorem lt_aTC₁_iff (hP : P.Admissible) :
    P.a < P.aTC₁ ↔
      (P.c * P.a - P.μ₁) * (1 - P.m) * P.uBar < P.μ₁ * P.s - P.c * P.a * P.η * P.A := by
  have hpos : 0 < P.c * (P.η * P.A + (1 - P.m) * P.uBar) := by
    have := mul_nonneg hP.one_sub_m_nonneg hP.uBar_pos.le
    have := mul_pos hP.η_pos hP.A_pos
    exact mul_pos hP.c_pos (by linarith)
  rw [aTC₁, lt_div_iff₀ hpos]
  constructor <;> intro h <;> nlinarith

-- Entries of the Jacobian at `E₂`: `a₁₁` is the prey's per-capita rate at `E₂`, `a₁₂ = 0`, and
-- `a₂₂ < 0`.
private theorem jac_e₂ (hP : P.Admissible) (hE : P.μ₁ * P.s < P.c * P.a * P.η * P.A) :
    P.jac P.e₂ 0 0 = P.rate 0 P.e₂ ∧ P.jac P.e₂ 0 1 = 0 ∧ P.jac P.e₂ 1 1 < 0 := by
  obtain ⟨hv, hq⟩ := vTilde_spec hP hE
  have hlv := mul_pos hP.l_pos hv
  have hD : 0 < P.s + P.l * P.vTilde := by linarith [hP.s_pos]
  have hF : 0 < 1 + P.ω * P.vTilde := by have := mul_pos hP.ω_pos hv; linarith
  refine ⟨?_, ?_, ?_⟩
  · simp [jac, e₂, den]
    field_simp
    ring
  · simp [jac, e₂]
  · have key : P.c * P.a * (P.η * P.A) = (P.μ₁ + P.μ₂ * P.vTilde) * (P.s + P.l * P.vTilde) := by
      linear_combination (-1 : ℝ) * hq
    simp only [jac, e₂, den, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      mul_zero, zero_add, add_zero]
    rw [key, show (P.μ₁ + P.μ₂ * P.vTilde) * (P.s + P.l * P.vTilde) * P.s /
      (P.s + P.l * P.vTilde) ^ 2 = (P.μ₁ + P.μ₂ * P.vTilde) * (P.s / (P.s + P.l * P.vTilde)) by
        field_simp]
    have h1 : P.s / (P.s + P.l * P.vTilde) ≤ 1 := (div_le_one hD).2 (by linarith)
    have h2 : 0 < P.μ₁ + P.μ₂ * P.vTilde := by have := mul_pos hP.μ₂_pos hv; linarith [hP.μ₁_pos]
    nlinarith [mul_pos hP.μ₂_pos hv]

-- The prey's per-capita rate at `E₂` times `(1 + ω ṽ) (s + l ṽ)` is minus the stability
-- expression at `ṽ`.
private theorem rate_e₂_mul (hP : P.Admissible) (hE : P.μ₁ * P.s < P.c * P.a * P.η * P.A) :
    P.rate 0 P.e₂ * ((1 + P.ω * P.vTilde) * (P.s + P.l * P.vTilde)) = -P.e₂Expr P.vTilde := by
  obtain ⟨hv, -⟩ := vTilde_spec hP hE
  have hD : P.s + P.l * P.vTilde ≠ 0 := by have := mul_pos hP.l_pos hv; linarith [hP.s_pos]
  have hF : 1 + P.ω * P.vTilde ≠ 0 := by have := mul_pos hP.ω_pos hv; linarith
  have hr : P.rate 0 P.e₂ = P.r / (1 + P.ω * P.vTilde) - P.d -
      P.a * (1 - P.m) * P.vTilde / (P.s + P.l * P.vTilde) := by
    simp [e₂, den]
  have e1 : P.r / (1 + P.ω * P.vTilde) * ((1 + P.ω * P.vTilde) * (P.s + P.l * P.vTilde)) =
      P.r * (P.s + P.l * P.vTilde) := by
    field_simp
  have e2 : P.a * (1 - P.m) * P.vTilde / (P.s + P.l * P.vTilde) *
      ((1 + P.ω * P.vTilde) * (P.s + P.l * P.vTilde)) =
      P.a * (1 - P.m) * P.vTilde * (1 + P.ω * P.vTilde) := by
    rw [mul_comm (1 + P.ω * P.vTilde), ← mul_assoc, div_mul_cancel₀ _ hD]
  rw [hr, e₂Expr]
  linear_combination e1 - e2

/-! ### Well-posedness on the closed quadrant -/

-- Cutoff level below which `clip` raises a coordinate; it keeps both denominators of the field
-- away from `0`.
private noncomputable def cut : ℝ := min (1 / (2 * P.ω)) (P.s / (2 * (1 + P.l)))

-- Raise each coordinate to at least `-ε`.
private def clip (ε : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => max (y i) (-ε)

private theorem cut_pos (hP : P.Admissible) : 0 < P.cut :=
  lt_min (by have := hP.ω_pos; positivity) (by have := hP.s_pos; have := hP.l_pos; positivity)

-- Above the cutoff, `1 + ω v ≥ 1 / 2` and `s + (1 - m) u + l v ≥ s / 2`.
private theorem denoms_of_ge_cut (hP : P.Admissible) {y : Fin 2 → ℝ} (hy : ∀ i, -P.cut ≤ y i) :
    1 / 2 ≤ 1 + P.ω * y 1 ∧ P.s / 2 ≤ P.den y := by
  have hc1 : P.cut ≤ 1 / (2 * P.ω) := min_le_left _ _
  have hc2 : P.cut ≤ P.s / (2 * (1 + P.l)) := min_le_right _ _
  have hω := hP.ω_pos
  have hl := hP.l_pos
  have hs := hP.s_pos
  have hcut := cut_pos hP
  have hm0 := hP.one_sub_m_nonneg
  have hm1 : 1 - P.m ≤ 1 := by linarith [hP.m_pos]
  constructor
  · have h1 : P.ω * P.cut ≤ 1 / 2 := by
      calc P.ω * P.cut ≤ P.ω * (1 / (2 * P.ω)) := mul_le_mul_of_nonneg_left hc1 hω.le
        _ = 1 / 2 := by field_simp
    nlinarith [hy 1]
  · have h2 : (1 + P.l) * P.cut ≤ P.s / 2 := by
      calc (1 + P.l) * P.cut ≤ (1 + P.l) * (P.s / (2 * (1 + P.l))) :=
            mul_le_mul_of_nonneg_left hc2 (by linarith)
        _ = P.s / 2 := by field_simp
    have h3 : -((1 - P.m) * P.cut) ≤ (1 - P.m) * y 0 := by nlinarith [hy 0]
    have h4 : -(P.l * P.cut) ≤ P.l * y 1 := by nlinarith [hy 1]
    have h5 : (1 - P.m) * P.cut ≤ P.cut := by nlinarith
    unfold den
    nlinarith

private theorem contDiffAt_field {y : Fin 2 → ℝ} (h₁ : 1 + P.ω * y 1 ≠ 0)
    (h₂ : P.s + (1 - P.m) * y 0 + P.l * y 1 ≠ 0) : ContDiffAt ℝ 1 P.field y := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · change ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ => P.r * y 0 / (1 + P.ω * y 1) - P.d * y 0 -
      P.p * y 0 ^ 2 - P.a * (1 - P.m) * y 0 * y 1 / (P.s + (1 - P.m) * y 0 + P.l * y 1)) y
    fun_prop (disch := assumption)
  · change ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ =>
      P.c * P.a * ((1 - P.m) * y 0 + P.η * P.A) * y 1 / (P.s + (1 - P.m) * y 0 + P.l * y 1) -
        P.μ₁ * y 1 - P.μ₂ * y 1 ^ 2) y
    fun_prop (disch := assumption)

private theorem lipschitzWith_clip (ε : ℝ) : LipschitzWith 1 (clip ε) := by
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  refine le_trans ?_ (dist_le_pi_dist y z i)
  rw [Real.dist_eq, Real.dist_eq]
  exact abs_max_sub_max_le_abs _ _ _

-- The field composed with `clip cut` is locally Lipschitz on all of `ℝ²`.
private theorem locallyLipschitz_field_clip (hP : P.Admissible) :
    LocallyLipschitz (P.field ∘ clip P.cut) := by
  intro z
  have hge : ∀ i, -P.cut ≤ clip P.cut z i := fun i => le_max_right _ _
  obtain ⟨h₁, h₂⟩ := denoms_of_ge_cut hP hge
  obtain ⟨K, t, ht, hK⟩ := (contDiffAt_field (y := clip P.cut z) (by linarith)
    (by have : P.s / 2 ≤ P.den (clip P.cut z) := h₂; unfold den at this
        linarith [hP.s_pos])).exists_lipschitzOnWith
  refine ⟨K, clip P.cut ⁻¹' t,
    (lipschitzWith_clip P.cut).continuous.continuousAt.preimage_mem_nhds ht, ?_⟩
  simpa using hK.comp (lipschitzWith_clip P.cut).lipschitzOnWith (mapsTo_preimage _ _)

private theorem clip_eq {y : Fin 2 → ℝ} (hy : ∀ i, -P.cut ≤ y i) : clip P.cut y = y :=
  funext fun i => max_eq_left (hy i)

-- A trapping box. If `U ≥ ū` and `V ≥ c a ((1 - m) U + η A) / (s μ₂)`, the field points into
-- the box `[0, U] × [0, V]` on each of its faces.
private theorem field_inward (hP : P.Admissible) {U V : ℝ} (hU : P.uBar ≤ U)
    (hV : P.c * P.a * ((1 - P.m) * U + P.η * P.A) / (P.s * P.μ₂) ≤ V) :
    ∀ y ∈ Icc (0 : Fin 2 → ℝ) ![U, V], ∀ i,
      (y i = (0 : Fin 2 → ℝ) i → 0 ≤ P.field y i) ∧ (y i = ![U, V] i → P.field y i ≤ 0) := by
  intro y hy i
  have h0 : 0 ≤ y 0 := hy.1 0
  have h1 : 0 ≤ y 1 := hy.1 1
  have hu : y 0 ≤ U := hy.2 0
  have hden := hP.s_le_den h0 h1
  have hs := hP.s_pos
  rw [field_eq_mul_rate]
  fin_cases i
  · refine ⟨fun h => by simp_all, fun h => ?_⟩
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at h ⊢
    have hr : P.r / (1 + P.ω * y 1) ≤ P.r := div_le_self hP.r_pos.le (hP.one_le_fear h1)
    have ha : 0 ≤ P.a * (1 - P.m) * y 1 / P.den y :=
      div_nonneg (mul_nonneg (mul_nonneg hP.a_pos.le hP.one_sub_m_nonneg) h1) (by linarith)
    have hpU : P.r - P.d ≤ P.p * y 0 := by
      rw [h, ← hP.p_mul_uBar]
      exact mul_le_mul_of_nonneg_left hU hP.p_pos.le
    refine mul_nonpos_of_nonneg_of_nonpos h0 ?_
    rw [rate_zero]
    linarith
  · refine ⟨fun h => by simp_all, fun h => ?_⟩
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h ⊢
    have hnum : P.c * P.a * ((1 - P.m) * y 0 + P.η * P.A) ≤
        P.c * P.a * ((1 - P.m) * U + P.η * P.A) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hP.one_sub_m_nonneg])
        (mul_nonneg hP.c_pos.le hP.a_pos.le)
    have hnum0 : 0 ≤ P.c * P.a * ((1 - P.m) * y 0 + P.η * P.A) :=
      mul_nonneg (mul_nonneg hP.c_pos.le hP.a_pos.le)
        (add_nonneg (mul_nonneg hP.one_sub_m_nonneg h0) (mul_pos hP.η_pos hP.A_pos).le)
    have hfrac : P.c * P.a * ((1 - P.m) * y 0 + P.η * P.A) / P.den y ≤
        P.c * P.a * ((1 - P.m) * U + P.η * P.A) / P.s :=
      div_le_div₀ (hnum0.trans hnum) hnum hs hden
    have hV' : P.c * P.a * ((1 - P.m) * U + P.η * P.A) / P.s ≤ P.μ₂ * V := by
      rw [div_le_iff₀ (mul_pos hs hP.μ₂_pos)] at hV
      rw [div_le_iff₀ hs]
      linarith
    refine mul_nonpos_of_nonneg_of_nonpos h1 ?_
    rw [rate_one, h]
    linarith [hP.μ₁_pos]

-- Solutions stay in a trapping box. Every forward solution starting in a box
-- `[0, U] × [0, V]` as in `field_inward` stays in it.
private theorem mem_box (hP : P.Admissible) {U V : ℝ} (hU : P.uBar ≤ U)
    (hV : P.c * P.a * ((1 - P.m) * U + P.η * P.A) / (P.s * P.μ₂) ≤ V) {x : ℝ → Fin 2 → ℝ}
    (hx : IsForwardSolution P.field x) (h0 : x 0 ∈ Icc (0 : Fin 2 → ℝ) ![U, V]) {t : ℝ}
    (ht : 0 ≤ t) : x t ∈ Icc (0 : Fin 2 → ℝ) ![U, V] := by
  have hle : (0 : Fin 2 → ℝ) ≤ ![U, V] := fun i => (h0.1 i).trans (h0.2 i)
  have hin := field_inward hP hU hV
  have hin' : ∀ y ∈ Icc (0 : Fin 2 → ℝ) ![U, V], ∀ i,
      (y i = (0 : Fin 2 → ℝ) i → 0 ≤ (P.field ∘ clip P.cut) y i) ∧
        (y i = ![U, V] i → (P.field ∘ clip P.cut) y i ≤ 0) := by
    intro y hy i
    rw [Function.comp_apply, clip_eq fun j => (neg_nonpos.2 (cut_pos hP).le).trans (hy.1 j)]
    exact hin y hy i
  have hcont : ContinuousOn x (Icc 0 t) := fun τ hτ => (hx τ hτ.1).continuousAt.continuousWithinAt
  have key : Icc 0 t ⊆ {τ | x τ ∈ Icc (0 : Fin 2 → ℝ) ![U, V]} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ h0 ?_
    · rw [inter_comm]
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc
    · rintro σ ⟨hσB, hσ0, -⟩
      have hW : {y : Fin 2 → ℝ | ∀ i, -P.cut < y i} ∈ 𝓝 (x σ) := by
        refine IsOpen.mem_nhds ?_ fun i => (neg_neg_iff_pos.2 (cut_pos hP)).trans_le (hσB.1 i)
        simp only [ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ((hx σ hσ0).continuousAt.preimage_mem_nhds hW)
      have hsub : ∀ τ ∈ Icc σ (σ + δ / 2), ∀ i, -P.cut ≤ x τ i := by
        intro τ hτ i
        have : τ ∈ Metric.ball σ δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hτ.1, hτ.2]
        exact (hball this i).le
      have hcurve : IsIntegralCurveOn x (fun _ => P.field ∘ clip P.cut) (Icc σ (σ + δ / 2)) := by
        intro τ hτ
        have hd := (hx τ (hσ0.trans hτ.1)).hasDerivWithinAt (s := Icc σ (σ + δ / 2))
        simpa only [Function.comp_apply, clip_eq (hsub τ hτ)] using hd
      have hmaps := mapsTo_Icc_of_inward hle (locallyLipschitz_field_clip hP) hin' hcurve hσB
      filter_upwards [Ioo_mem_nhdsGT (show σ < σ + δ / 2 by linarith)] with τ hτ
      exact hmaps ⟨hτ.1.le, hτ.2.le⟩
  exact key ⟨ht, le_rfl⟩

-- A trapping box around a point of the closed quadrant.
private theorem exists_box {x₀ : Fin 2 → ℝ} (h0 : ∀ i, 0 ≤ x₀ i) :
    ∃ U V : ℝ, P.uBar ≤ U ∧ P.c * P.a * ((1 - P.m) * U + P.η * P.A) / (P.s * P.μ₂) ≤ V ∧
      x₀ ∈ Icc (0 : Fin 2 → ℝ) ![U, V] := by
  refine ⟨max (x₀ 0) P.uBar, max (x₀ 1) (P.c * P.a * ((1 - P.m) * max (x₀ 0) P.uBar +
    P.η * P.A) / (P.s * P.μ₂)), le_max_right _ _, le_max_right _ _, h0, fun i => ?_⟩
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_left _ _

-- Existence of solutions. Under the standing assumptions, every state of the closed
-- quadrant is the initial state of a forward solution.
private theorem exists_isForwardSolution (hP : P.Admissible) {x₀ : Fin 2 → ℝ} (h0 : ∀ i, 0 ≤ x₀ i) :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧ IsForwardSolution P.field x := by
  obtain ⟨U, V, hU, hV, hx₀⟩ := exists_box (P := P) h0
  have hle : (0 : Fin 2 → ℝ) ≤ ![U, V] := fun i => (hx₀.1 i).trans (hx₀.2 i)
  obtain ⟨K, hK⟩ :=
    (locallyLipschitz_field_clip hP).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_Icc : IsCompact (Icc (0 : Fin 2 → ℝ) ![U, V]))
  have hK' : LipschitzOnWith K P.field (Icc (0 : Fin 2 → ℝ) ![U, V]) := by
    intro a ha b hb
    have hca := clip_eq (P := P) fun j => (neg_nonpos.2 (cut_pos hP).le).trans (ha.1 j)
    have hcb := clip_eq (P := P) fun j => (neg_nonpos.2 (cut_pos hP).le).trans (hb.1 j)
    simpa only [Function.comp_apply, hca, hcb] using hK ha hb
  obtain ⟨x, hx0, -, hder⟩ := exists_forward_solution_in_Icc hle hK' (field_inward hP hU hV) 0 hx₀
  exact ⟨x, hx0, fun t ht => hder t ht⟩

-- Well-posedness. Under the standing assumptions, a forward solution starting in the closed
-- quadrant stays in it and is bounded on `[0, ∞)`; moreover, independently of the initial state,
-- `limsup_{t → ∞} u(t) ≤ (r - d) / p` and `limsup_{t → ∞} v(t) ≤ c a ((1 - m) ū + η A) / (s μ₂)`.
private theorem nonneg_bounded_limsup_le (hP : P.Admissible) {x : ℝ → Fin 2 → ℝ}
    (hx : IsForwardSolution P.field x) (h0 : ∀ i, 0 ≤ x 0 i) :
    (∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i) ∧ (∃ M, ∀ t, 0 ≤ t → ∀ i, x t i ≤ M) ∧
      limsup (fun t => x t 0) atTop ≤ P.uBar ∧
      limsup (fun t => x t 1) atTop ≤
        P.c * P.a * ((1 - P.m) * P.uBar + P.η * P.A) / (P.s * P.μ₂) := by
  obtain ⟨U, V, hU, hV, hx₀⟩ := exists_box (P := P) h0
  have hbox (t : ℝ) (ht : 0 ≤ t) := mem_box hP hU hV hx hx₀ ht
  have hcob (i : Fin 2) : IsCoboundedUnder (· ≤ ·) atTop (fun t => x t i) :=
    isCoboundedUnder_le_of_eventually_le atTop
      ((eventually_ge_atTop 0).mono fun t ht => (hbox t ht).1 i)
  have hev : ∀ ε > 0, ∀ᶠ t in atTop, x t 0 ≤ P.uBar + ε := by
      intro ε hε
      have hu := hP.uBar_pos
      refine BarrierDissipation.eventually_le_of_deriv_le (f' := fun t => P.field (x t) 0)
        (t₀ := 0) (c := P.p * ε * (P.uBar + ε)) (by have := hP.p_pos; positivity)
        (fun t ht => hasDerivAt_pi.1 (hx t ht.le) 0) fun t ht hL => ?_
      have hb := hbox t ht.le
      have h1 : 0 ≤ x t 1 := hb.1 1
      have hrate : P.rate 0 (x t) ≤ P.p * (P.uBar - x t 0) := by
        have hr : P.r / (1 + P.ω * x t 1) ≤ P.r := div_le_self hP.r_pos.le (hP.one_le_fear h1)
        have ha : 0 ≤ P.a * (1 - P.m) * x t 1 / P.den (x t) :=
          div_nonneg (mul_nonneg (mul_nonneg hP.a_pos.le hP.one_sub_m_nonneg) h1)
            (by linarith [hP.s_le_den (hb.1 0) h1, hP.s_pos])
        rw [rate_zero]
        nlinarith [hP.p_mul_uBar]
      have hle : P.field (x t) 0 ≤ x t 0 * (P.p * (P.uBar - x t 0)) := by
        rw [field_eq_mul_rate]
        exact mul_le_mul_of_nonneg_left hrate (hb.1 0)
      have hprod : (P.uBar + ε) * ε ≤ x t 0 * (x t 0 - P.uBar) :=
        mul_le_mul hL (by linarith) hε.le (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hprod hP.p_pos.le]
  refine ⟨fun t ht i => (hbox t ht).1 i, ⟨max U V, fun t ht i => ?_⟩,
    le_of_forall_pos_le_add fun ε hε => limsup_le_of_le (hcob 0) (hev ε hε),
    le_of_forall_pos_le_add fun ε hε => limsup_le_of_le (hcob 1) ?_⟩
  · have h := (hbox t ht).2 i
    fin_cases i
    · exact h.trans (le_max_left _ _)
    · exact h.trans (le_max_right _ _)
  -- once `u ≤ ū + ε₁`, the predator decreases at a uniform rate while `v ≥ K₀ + ε`
  set K₀ := P.c * P.a * ((1 - P.m) * P.uBar + P.η * P.A) / (P.s * P.μ₂)
  have hs := hP.s_pos
  have hμ := hP.μ₂_pos
  have hca : 0 < P.c * P.a := mul_pos hP.c_pos hP.a_pos
  have hK₀ : 0 ≤ K₀ :=
    div_nonneg (mul_nonneg hca.le (add_nonneg (mul_nonneg hP.one_sub_m_nonneg hP.uBar_pos.le)
      (mul_pos hP.η_pos hP.A_pos).le)) (mul_pos hs hμ).le
  set ε₁ := ε * (P.s * P.μ₂) / (2 * (P.c * P.a + 1))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hev ε₁ hε₁)
  refine BarrierDissipation.eventually_le_of_deriv_le (f' := fun t => P.field (x t) 1)
    (t₀ := max T 0) (c := P.μ₂ * (ε / 2) * (K₀ + ε)) (by positivity)
    (fun t ht => hasDerivAt_pi.1 (hx t ((le_max_right _ _).trans ht.le)) 1) fun t ht hL => ?_
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht.le
  have hb := hbox t ht0
  have hu := hT t ((le_max_left _ _).trans ht.le)
  have hnum : P.c * P.a * ((1 - P.m) * x t 0 + P.η * P.A) ≤
      P.c * P.a * ((1 - P.m) * (P.uBar + ε₁) + P.η * P.A) :=
    mul_le_mul_of_nonneg_left (by nlinarith [hP.one_sub_m_nonneg]) hca.le
  have hnum0 : 0 ≤ P.c * P.a * ((1 - P.m) * x t 0 + P.η * P.A) :=
    mul_nonneg hca.le (add_nonneg (mul_nonneg hP.one_sub_m_nonneg (hb.1 0))
      (mul_pos hP.η_pos hP.A_pos).le)
  have hfrac : P.c * P.a * ((1 - P.m) * x t 0 + P.η * P.A) / P.den (x t) ≤
      P.c * P.a * ((1 - P.m) * (P.uBar + ε₁) + P.η * P.A) / P.s :=
    div_le_div₀ (hnum0.trans hnum) hnum hs (hP.s_le_den (hb.1 0) (hb.1 1))
  have hK : P.c * P.a * ((1 - P.m) * (P.uBar + ε₁) + P.η * P.A) / P.s ≤
      P.μ₂ * (K₀ + ε / 2) := by
    have e1 : P.μ₂ * K₀ = P.c * P.a * ((1 - P.m) * P.uBar + P.η * P.A) / P.s := by
      simp only [K₀]
      field_simp
    have e2 : P.c * P.a * (1 - P.m) * ε₁ ≤ P.μ₂ * (ε / 2) * P.s := by
      have hq : P.c * P.a * (1 - P.m) ≤ P.c * P.a + 1 := by
        nlinarith [hP.one_sub_m_nonneg, hP.m_pos]
      calc P.c * P.a * (1 - P.m) * ε₁
          ≤ (P.c * P.a + 1) * ε₁ := mul_le_mul_of_nonneg_right hq hε₁.le
        _ = P.μ₂ * (ε / 2) * P.s := by simp only [ε₁]; field_simp
    have e3 : P.c * P.a * ((1 - P.m) * (P.uBar + ε₁) + P.η * P.A) / P.s =
        P.c * P.a * ((1 - P.m) * P.uBar + P.η * P.A) / P.s + P.c * P.a * (1 - P.m) * ε₁ / P.s := by
      ring
    have e4 : P.c * P.a * (1 - P.m) * ε₁ / P.s ≤ P.μ₂ * (ε / 2) := by
      rw [div_le_iff₀ hs]
      linarith
    rw [e3]
    linarith [e1, e4]
  have hrate : P.rate 1 (x t) ≤ P.μ₂ * (K₀ + ε / 2) - P.μ₂ * x t 1 := by
    rw [rate_one]
    linarith [hP.μ₁_pos]
  have hle : P.field (x t) 1 ≤ x t 1 * (P.μ₂ * (K₀ + ε / 2) - P.μ₂ * x t 1) := by
    rw [field_eq_mul_rate]
    exact mul_le_mul_of_nonneg_left hrate (hb.1 1)
  have hprod : (K₀ + ε) * (ε / 2) ≤ x t 1 * (x t 1 - (K₀ + ε / 2)) :=
    mul_le_mul hL (by linarith) (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hprod hμ.le]

/-- **Well-posedness of the predator–prey model with fear, refuge and additional food.** Under the
standing assumptions, every state of the closed quadrant is the initial state of a forward
solution, and every forward solution starting in the closed quadrant stays in it and is bounded
on `[0, ∞)`; moreover, independently of the initial state, `limsup_{t → ∞} u(t) ≤ ū` and
`limsup_{t → ∞} v(t) ≤ c a ((1 - m) ū + η A) / (s μ₂)`, where `ū = (r - d) / p` and
`s = b + α η A`.

Source: S. Saha, S. Pal and R. Melnik, arXiv:2310.01392v3, Theorem 3.1 and Appendix A.1, which
bounds `v` through `u + v / c`; the bound on `v` here is derived from the one on `u`, and
existence is proved by trapping solutions in boxes. -/
theorem wellPosed (hP : P.Admissible) :
    (∀ x₀ : Fin 2 → ℝ, (∀ i, 0 ≤ x₀ i) → ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧
        IsForwardSolution P.field x) ∧
      ∀ x : ℝ → Fin 2 → ℝ, IsForwardSolution P.field x → (∀ i, 0 ≤ x 0 i) →
        (∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i) ∧ (∃ M, ∀ t, 0 ≤ t → ∀ i, x t i ≤ M) ∧
        limsup (fun t => x t 0) atTop ≤ P.uBar ∧
        limsup (fun t => x t 1) atTop ≤
          P.c * P.a * ((1 - P.m) * P.uBar + P.η * P.A) / (P.s * P.μ₂) :=
  ⟨fun _ h0 => exists_isForwardSolution hP h0, fun _ hx h0 => nonneg_bounded_limsup_le hP hx h0⟩

/-! ### Instability from a positive per-capita rate -/

private theorem continuousAt_rate (hP : P.Admissible) {z : Fin 2 → ℝ} (hz : ∀ i, 0 ≤ z i)
    (i : Fin 2) : ContinuousAt (P.rate i) z := by
  have h₁ : 1 + P.ω * z 1 ≠ 0 := by linarith [hP.one_le_fear (hz 1)]
  have h₂ : P.s + (1 - P.m) * z 0 + P.l * z 1 ≠ 0 := by
    have : P.s ≤ P.den z := hP.s_le_den (hz 0) (hz 1)
    unfold den at this
    linarith [hP.s_pos]
  fin_cases i
  · change ContinuousAt (fun y : Fin 2 → ℝ => P.r / (1 + P.ω * y 1) - P.d - P.p * y 0 -
      P.a * (1 - P.m) * y 1 / (P.s + (1 - P.m) * y 0 + P.l * y 1)) z
    have : ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ => P.r / (1 + P.ω * y 1) - P.d - P.p * y 0 -
        P.a * (1 - P.m) * y 1 / (P.s + (1 - P.m) * y 0 + P.l * y 1)) z := by
      fun_prop (disch := assumption)
    exact this.continuousAt
  · change ContinuousAt (fun y : Fin 2 → ℝ =>
      P.c * P.a * ((1 - P.m) * y 0 + P.η * P.A) / (P.s + (1 - P.m) * y 0 + P.l * y 1) - P.μ₁ -
        P.μ₂ * y 1) z
    have : ContDiffAt ℝ 1 (fun y : Fin 2 → ℝ =>
        P.c * P.a * ((1 - P.m) * y 0 + P.η * P.A) / (P.s + (1 - P.m) * y 0 + P.l * y 1) - P.μ₁ -
          P.μ₂ * y 1) z := by
      fun_prop (disch := assumption)
    exact this.continuousAt

-- An equilibrium of the closed quadrant at which the per-capita rate of one species is positive
-- is unstable: that species invades.
private theorem not_isLyapunovStable_of_rate_pos (hP : P.Admissible) {z : Fin 2 → ℝ}
    (hz : ∀ i, 0 ≤ z i) (i : Fin 2) (hpos : 0 < P.rate i z) : ¬ IsLyapunovStable P.field z := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
    ((continuousAt_rate hP hz i).eventually (lt_mem_nhds (half_lt_self hpos)))
  refine not_isLyapunovStable_of_growth (i := i) hρ (half_pos hpos) (fun y hy hyi => ?_)
    fun r hr => ?_
  · rw [field_eq_mul_rate, mul_comm]
    exact mul_le_mul_of_nonneg_left (hball (by rwa [dist_eq_norm])).le hyi.le
  · set x₀ := Function.update z i (z i + r / 2)
    have hx₀ : ∀ j, 0 ≤ x₀ j := by
      intro j
      by_cases hj : j = i
      · subst hj; simp only [x₀, Function.update_self]; linarith [hz j]
      · simp only [x₀, Function.update_of_ne hj]; exact hz j
    obtain ⟨x, hx0, hx⟩ := exists_isForwardSolution hP hx₀
    refine ⟨x, hx, ?_, ?_⟩
    · rw [hx0]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ r / 2)).2 fun j => ?_)
        (by linarith)
      by_cases hj : j = i
      · subst hj; simp [x₀, abs_of_pos hr]
      · simp only [x₀, Pi.sub_apply, Function.update_of_ne hj, sub_self, norm_zero]
        positivity
    · rw [hx0]
      simp only [x₀, Function.update_self]
      linarith [hz i]

/-! ### The boundary equilibria -/

/-- **Extinction is unstable in the predator–prey model with fear, refuge and additional food.**
Under the standing assumptions, `E₀ = (0, 0)` is not Lyapunov stable: the prey grows at the
per-capita rate `r - d > 0` near `E₀`.

Source: S. Saha, S. Pal and R. Melnik, arXiv:2310.01392v3, Theorem 3.2 (a) and Appendix A.2. -/
theorem not_isLyapunovStable_e₀ (hP : P.Admissible) : ¬ IsLyapunovStable P.field e₀ := by
  refine not_isLyapunovStable_of_rate_pos hP (fun i => by fin_cases i <;> simp [e₀]) 0 ?_
  simp [e₀, den]
  linarith [hP.d_lt_r]

/-- **Predator-free stability in the predator–prey model with fear, refuge and additional food.**
Under the standing assumptions, with `ū = (r - d) / p`:

* if `(c a - μ₁) (1 - m) ū < μ₁ s - c a η A`, then `E₁ = (ū, 0)` is locally exponentially stable;
* if `μ₁ s - c a η A < (c a - μ₁) (1 - m) ū`, then `E₁` is unstable;
* the first condition holds exactly when `a < a_TC₁ = μ₁ (s + (1 - m) ū) / (c (η A + (1 - m) ū))`,
  and the second exactly when `a > a_TC₁`;
* at `a = a_TC₁` the Jacobian at `E₁` is singular.

The source states local asymptotic stability under the first condition (Theorem 3.2 (b)) and a
transcritical bifurcation at `a_TC₁` (Theorem 3.3 (i)). Only the stability switch is proved here:
a transcritical bifurcation also needs Sotomayor's nondegeneracy conditions, and one of them fails
for some admissible parameters.

Source: S. Saha, S. Pal and R. Melnik, arXiv:2310.01392v3, Theorems 3.2 (b) and 3.3 (i),
Appendix A.2 and A.3. -/
theorem e₁_stability (hP : P.Admissible) :
    ((P.c * P.a - P.μ₁) * (1 - P.m) * P.uBar < P.μ₁ * P.s - P.c * P.a * P.η * P.A →
        IsLocallyExponentiallyStable P.field P.e₁) ∧
      (P.μ₁ * P.s - P.c * P.a * P.η * P.A < (P.c * P.a - P.μ₁) * (1 - P.m) * P.uBar →
        ¬ IsLyapunovStable P.field P.e₁) ∧
      (P.a < P.aTC₁ ↔
        (P.c * P.a - P.μ₁) * (1 - P.m) * P.uBar < P.μ₁ * P.s - P.c * P.a * P.η * P.A) ∧
      (P.aTC₁ < P.a ↔
        P.μ₁ * P.s - P.c * P.a * P.η * P.A < (P.c * P.a - P.μ₁) * (1 - P.m) * P.uBar) ∧
      (P.a = P.aTC₁ → (P.jac P.e₁).det = 0) := by
  obtain ⟨h00, h10, h11⟩ := jac_e₁ hP
  have hpu := mul_pos hP.p_pos hP.uBar_pos
  have hz : ∀ i, 0 ≤ P.e₁ i := fun i => by fin_cases i <;> simp [e₁, hP.uBar_pos.le]
  refine ⟨fun h => ?_, fun h => ?_, lt_aTC₁_iff hP, aTC₁_lt_iff hP, fun ha => ?_⟩
  · have hg := (rate_e₁_neg_iff hP).2 h
    refine LinearizedStability.globalSolution_decay_of_hasFDerivAt (field_e₁ hP.p_pos.ne')
      (hasFDerivAt_field (by simp [e₁]) (by
        have := den_e₁_pos hP
        simp only [den, e₁, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
        exact this.ne')) ?_
    rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos,
      Matrix.trace_fin_two, Matrix.det_fin_two, h00, h10, h11]
    constructor <;> nlinarith
  · exact not_isLyapunovStable_of_rate_pos hP hz 1 ((rate_e₁_pos_iff hP).2 h)
  · have hg : P.rate 1 P.e₁ = 0 := by
      have hD := den_e₁_pos hP
      have hpos : 0 < P.c * (P.η * P.A + (1 - P.m) * P.uBar) := by
        have := mul_nonneg hP.one_sub_m_nonneg hP.uBar_pos.le
        have := mul_pos hP.η_pos hP.A_pos
        exact mul_pos hP.c_pos (by linarith)
      have hc := hP.c_pos.ne'
      have hE' : P.η * P.A + (1 - P.m) * P.uBar ≠ 0 := by
        have := mul_nonneg hP.one_sub_m_nonneg hP.uBar_pos.le
        have := mul_pos hP.η_pos hP.A_pos
        linarith
      have key : P.c * P.a * ((1 - P.m) * P.uBar + P.η * P.A) =
          P.μ₁ * (P.s + (1 - P.m) * P.uBar) := by
        rw [ha, aTC₁, show (1 - P.m) * P.uBar + P.η * P.A = P.η * P.A + (1 - P.m) * P.uBar by ring]
        field_simp
      simp only [rate_one, e₁, den, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
      rw [key, mul_div_cancel_right₀ _ hD.ne', sub_self, sub_zero]
    rw [Matrix.det_fin_two, h10, h11, hg]
    ring

/-- **Prey-free equilibria of the predator–prey model with fear, refuge and additional food.**
Under the standing assumptions, a prey-free equilibrium `(0, v)` with `v > 0` exists exactly when
`μ₁ s < c a η A`; it is then unique, equal to `E₂ = (0, ṽ)` with `ṽ > 0` the positive root of
`μ₂ l v² + (μ₁ l + μ₂ s) v - (c a η A - μ₁ s) = 0`.

Source: S. Saha, S. Pal and R. Melnik, arXiv:2310.01392v3, Section 3.1 (ii). -/
theorem preyFree (hP : P.Admissible) :
    ((∃ v, 0 < v ∧ P.field ![0, v] = 0) ↔ P.μ₁ * P.s < P.c * P.a * P.η * P.A) ∧
      (P.μ₁ * P.s < P.c * P.a * P.η * P.A →
        0 < P.vTilde ∧ P.field P.e₂ = 0 ∧ ∀ v, 0 < v → P.field ![0, v] = 0 → v = P.vTilde) := by
  -- at `(0, v)` with `v > 0`, the field vanishes iff `c a η A = (μ₁ + μ₂ v) (s + l v)`
  have hkey : ∀ v, 0 < v → P.field ![0, v] = 0 →
      P.c * P.a * (P.η * P.A) = (P.μ₁ + P.μ₂ * v) * (P.s + P.l * v) := by
    intro v hv h
    have hD : 0 < P.s + P.l * v := by have := mul_pos hP.l_pos hv; linarith [hP.s_pos]
    have h1 := congrFun h 1
    simp only [field_one, den, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add,
      add_zero, Pi.zero_apply] at h1
    have h2 : P.c * P.a * (P.η * P.A) * v / (P.s + P.l * v) =
        P.c * P.a * (P.η * P.A) / (P.s + P.l * v) * v := by ring
    rw [h2] at h1
    have h3 : (P.c * P.a * (P.η * P.A) / (P.s + P.l * v) - P.μ₁ - P.μ₂ * v) * v = 0 := by
      linear_combination h1
    have h4 := (mul_eq_zero.1 h3).resolve_right hv.ne'
    rw [sub_sub, sub_eq_zero, div_eq_iff hD.ne'] at h4
    exact h4
  refine ⟨⟨fun ⟨v, hv, h⟩ => ?_, fun hE => ⟨P.vTilde, (vTilde_spec hP hE).1, field_e₂ hP hE⟩⟩,
    fun hE => ⟨(vTilde_spec hP hE).1, field_e₂ hP hE, fun v hv h => ?_⟩⟩
  · have := hkey v hv h
    have := mul_pos hP.μ₂_pos hv
    have := mul_pos hP.l_pos hv
    nlinarith [hP.μ₁_pos, hP.s_pos]
  · obtain ⟨hv', hq⟩ := vTilde_spec hP hE
    have := hkey v hv h
    have hfac : (v - P.vTilde) * (P.μ₂ * P.l * (v + P.vTilde) + P.μ₁ * P.l + P.μ₂ * P.s) = 0 := by
      linear_combination (-1 : ℝ) * this - hq
    have hpos : 0 < P.μ₂ * P.l * (v + P.vTilde) + P.μ₁ * P.l + P.μ₂ * P.s := by
      have := mul_pos (mul_pos hP.μ₂_pos hP.l_pos) (add_pos hv hv')
      have := mul_pos hP.μ₁_pos hP.l_pos
      have := mul_pos hP.μ₂_pos hP.s_pos
      linarith
    linarith [(mul_eq_zero.1 hfac).resolve_right hpos.ne']

/-- **Prey-free stability in the predator–prey model with fear, refuge and additional food.**
Under the standing assumptions and `μ₁ s < c a η A`, let
`Q(ṽ) = ω (d l + a (1 - m)) ṽ² + (d s ω + a (1 - m) - (r - d) l) ṽ - (r - d) s`:

* if `Q(ṽ) > 0`, then `E₂ = (0, ṽ)` is locally exponentially stable;
* if `Q(ṽ) < 0`, then `E₂` is unstable;
* if `Q(ṽ) = 0`, the Jacobian at `E₂` is singular.

The source states local asymptotic stability under `Q(ṽ) > 0` (Theorem 3.2 (c)) and a
transcritical bifurcation where `Q(ṽ)` vanishes (Theorem 3.3 (ii)). Only the stability switch is
proved here; a transcritical bifurcation also needs Sotomayor's nondegeneracy conditions, which are
neither proved nor assumed.

Source: S. Saha, S. Pal and R. Melnik, arXiv:2310.01392v3, Theorems 3.2 (c) and 3.3 (ii),
Appendix A.2 and A.3. -/
theorem e₂_stability (hP : P.Admissible) (hE : P.μ₁ * P.s < P.c * P.a * P.η * P.A) :
    (0 < P.e₂Expr P.vTilde → IsLocallyExponentiallyStable P.field P.e₂) ∧
      (P.e₂Expr P.vTilde < 0 → ¬ IsLyapunovStable P.field P.e₂) ∧
      (P.e₂Expr P.vTilde = 0 → (P.jac P.e₂).det = 0) := by
  obtain ⟨h00, h01, h11⟩ := jac_e₂ hP hE
  obtain ⟨hv, -⟩ := vTilde_spec hP hE
  have hmul := rate_e₂_mul hP hE
  have hFD : 0 < (1 + P.ω * P.vTilde) * (P.s + P.l * P.vTilde) := by
    have := mul_pos hP.ω_pos hv
    have := mul_pos hP.l_pos hv
    exact mul_pos (by linarith) (by linarith [hP.s_pos])
  have hz : ∀ i, 0 ≤ P.e₂ i := fun i => by fin_cases i <;> simp [e₂, hv.le]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hg : P.rate 0 P.e₂ < 0 := by nlinarith
    refine LinearizedStability.globalSolution_decay_of_hasFDerivAt (field_e₂ hP hE)
      (hasFDerivAt_field (by simp [e₂]; nlinarith [mul_pos hP.ω_pos hv])
        (by simp [e₂, den]; nlinarith [mul_pos hP.l_pos hv, hP.s_pos])) ?_
    rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos,
      Matrix.trace_fin_two, Matrix.det_fin_two, h00, h01]
    constructor <;> nlinarith
  · exact not_isLyapunovStable_of_rate_pos hP hz 0 (by nlinarith)
  · have hg : P.rate 0 P.e₂ = 0 := by
      rw [h, neg_zero] at hmul
      exact (mul_eq_zero.1 hmul).resolve_right hFD.ne'
    rw [Matrix.det_fin_two, h00, h01, hg]
    ring

/-! ### Turing instability of the local reaction–diffusion model -/

/-- **Turing instability in the predator–prey model with fear, refuge and additional food.**
For the local reaction–diffusion model, let `x` be any state, `J` the Jacobian of the kinetics at
`x` (entries `aᵢⱼ`), and `d₁, d₂ > 0` the diffusion coefficients of prey and predator. Every
Fourier mode whose squared wavenumber `k²` lies strictly between the two roots
`(d₂ a₁₁ + d₁ a₂₂ ∓ √Δ) / (2 d₁ d₂)`, with `Δ = (d₂ a₁₁ + d₁ a₂₂)² - 4 d₁ d₂ det J`, of
`d₁ d₂ q² - (d₂ a₁₁ + d₁ a₂₂) q + det J` is linearly unstable, and the homogeneous mode is stable
when `tr J < 0 < det J`. When `Δ ≤ 0`, with the square root of a negative number read as `0`, the
two roots coincide and no mode qualifies.

The source states this at the coexistence state `E*` under the extra conditions that `E*` is
stable for the kinetics, `d₂ a₁₁ + d₁ a₂₂ > 0`, `Δ > 0` and `d₁ < d₂`; they make the band of
squared wavenumbers nonempty and positive and the instability diffusion-driven.

Source: S. Saha, S. Pal and R. Melnik, arXiv:2310.01392v3, Theorem 3.5, Eqs. (9)–(12). -/
theorem turing_instability (x : Fin 2 → ℝ) {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (∀ k, bandLower (P.jac x) d₁ d₂ < k ^ 2 → k ^ 2 < bandUpper (P.jac x) d₁ d₂ →
        IsUnstableMode (P.jac x) d₁ d₂ k) ∧
      ((P.jac x).trace < 0 → 0 < (P.jac x).det → ¬ IsUnstableMode (P.jac x) d₁ d₂ 0) := by
  refine ⟨fun k hk₁ hk₂ => isUnstableMode_iff.2 (Or.inr ?_), fun htr hdet =>
    not_isUnstableMode_zero htr hdet d₁ d₂⟩
  have hdisc : 0 < bandDiscriminant (P.jac x) d₁ d₂ := by
    have hlt := hk₁.trans hk₂
    rw [bandLower, bandUpper, div_lt_div_iff_of_pos_right (by positivity)] at hlt
    exact Real.sqrt_pos.1 (by linarith)
  rw [det_modeMatrix]
  exact (dispersionDet_neg_iff hd₁ hd₂ _).2 ⟨hdisc, hk₁, hk₂⟩

end Params

/-! ### The spatial and nonlocal models -/

/-- **Kernel of nonlocal fear.** A function $\phi : \mathbb{R} \to \mathbb{R}$ is a kernel of
nonlocal fear of range $\delta$ when it is nonnegative, vanishes outside $[-\delta, \delta]$ and has
integral $1$:
$$\phi(y) \ge 0 \text{ for all } y, \qquad \phi(y) = 0 \text{ for } |y| > \delta, \qquad
\int_{-\infty}^{\infty} \phi(y)\,dy = 1.$$
In the nonlocal predator–prey model a prey at $x$ is frightened by the predators at the points $y$
with $|x - y| \le \delta$, with weight $\phi(x - y)$.

Source: [S. Saha, S. Pal and R. Melnik, *Analysis of the impact of fear in the presence of
additional food and prey refuge with nonlocal predator-prey models* (§2.2, p. 6)][saha2025fear],
which takes "the kernel function $\phi_\delta$ to be non-negative with compact support", with
$\delta$ "the range of nonlocal interaction", and assumes
$\int_{-\infty}^{\infty} \phi_\delta(y)\,dy = 1$ "to preserve the same homogeneous steady-state
solutions for both the local and nonlocal models"; it uses the top-hat kernel. -/
def IsFearKernel (δ : ℝ) (φ : ℝ → ℝ) : Prop :=
  (∀ y, 0 ≤ φ y) ∧ (∀ y, δ < |y| → φ y = 0) ∧ ∫ y, φ y = 1

-- The predator density `(φ ∗ w)(x) = ∫ φ(x - y) w(y) dy` that the prey at `x` responds to in the
-- nonlocal model: Mathlib's convolution of `w` with `φ` (`fearDensity_apply`).
noncomputable def fearDensity (φ w : ℝ → ℝ) : ℝ → ℝ :=
  MeasureTheory.convolution w φ (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume

-- The fear density is the source's integral `∫ φ(x - y) w(y) dy`.
theorem fearDensity_apply (φ w : ℝ → ℝ) (x : ℝ) :
    fearDensity φ w x = ∫ y, φ (x - y) * w y := by
  rw [fearDensity, MeasureTheory.convolution_def]
  congr 1
  funext y
  rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]

-- With a kernel of integral `1`, a constant density is its own fear density.
theorem fearDensity_const {φ : ℝ → ℝ} (hφ : ∫ y, φ y = 1) (c x : ℝ) :
    fearDensity φ (fun _ => c) x = c := by
  rw [fearDensity_apply, MeasureTheory.integral_mul_const,
    MeasureTheory.integral_sub_left_eq_self φ MeasureTheory.volume x, hφ, one_mul]

namespace Params

variable (P : Params)

-- The reaction terms of the nonlocal model at the state `x = (u, v)`, when the prey responds to
-- the predator density `w`: `r u / (1 + ω w) - d u - p u² - a (1 - m) u v / D` for the prey and
-- `field x 1` for the predator, with `D = s + (1 - m) u + l v`. Only the fear term sees `w`.
noncomputable def nonlocalField (x : Fin 2 → ℝ) (w : ℝ) : Fin 2 → ℝ :=
  ![P.r * x 0 / (1 + P.ω * w) - P.d * x 0 - P.p * x 0 ^ 2 - P.a * (1 - P.m) * x 0 * x 1 / P.den x,
    P.field x 1]

-- When the prey responds to the local predator density, the nonlocal reaction terms are the
-- kinetics.
theorem nonlocalField_self (x : Fin 2 → ℝ) : P.nonlocalField x (x 1) = P.field x := by
  funext i
  fin_cases i <;> rfl

/-- **Spatial predator–prey model with fear, prey refuge and additional food.** Let $d_1, d_2$ be
real numbers and $L_1, \dots, L_n$ periods. A pair $u, v : \mathbb{R} \times \mathbb{R}^n \to
\mathbb{R}$ of prey and predator densities is a solution of the spatial model with diffusion
coefficients $d_1, d_2$,
$$\begin{aligned}
\frac{\partial u}{\partial t} &= d_1 \Delta u + \frac{ru}{1 + \omega v} - du - pu^2
  - \frac{a(1-m)uv}{s + (1-m)u + lv},\\
\frac{\partial v}{\partial t} &= d_2 \Delta v + \frac{ca\{(1-m)u + \eta A\}v}{s + (1-m)u + lv}
  - \mu_1 v - \mu_2 v^2,
\end{aligned}$$
with $s = b + \alpha\eta A$, the parameters
$r, d, p, a, m, b, \alpha, \eta, A, c, \mu_1, \mu_2, \omega, l$ of the model (`Params`) and $\Delta$
the Laplacian in $x$, for times $t > 0$ and periodic with period $L_i$ in the $i$-th coordinate,
when:
* for each $t > 0$, $u(t, \cdot)$ and $v(t, \cdot)$ are unchanged by adding $L_i$ to the $i$-th
  coordinate, for each $i$, and are twice continuously differentiable;
* $u$ and $v$ are continuously differentiable in $(t, x)$ on $(0, \infty) \times \mathbb{R}^n$;
* both equations hold at every $t > 0$ and $x \in \mathbb{R}^n$, where a quotient by zero is read
  as $0$.

The source poses this system, its (5), on a bounded domain of $\mathbb{R}^n$ for $n = 1, 2$, with
periodic boundary conditions and nonnegative initial conditions, every parameter positive and
$r > d$. Here the domain is all of $\mathbb{R}^n$ and the periodic boundary conditions of a box with
sides $L_1, \dots, L_n$ are the periodicity in each coordinate; the initial conditions and the
signs of the parameters are not part of the definition.

Source: [S. Saha, S. Pal and R. Melnik, *Analysis of the impact of fear in the presence of
additional food and prey refuge with nonlocal predator-prey models*
(§2.1, (5), pp. 5–6)][saha2025fear]. -/
def IsSpatialSolution {n : ℕ} (d₁ d₂ : ℝ) (L : Fin n → ℝ)
    (u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ t, 0 < t → ∀ x i, u t (x + L i • EuclideanSpace.single i 1) = u t x ∧
    v t (x + L i • EuclideanSpace.single i 1) = v t x) ∧
  ContDiffOn ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u q.1 q.2) (Ioi 0 ×ˢ univ) ∧
  ContDiffOn ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin n) => v q.1 q.2) (Ioi 0 ×ˢ univ) ∧
  (∀ t, 0 < t → ContDiff ℝ 2 (u t) ∧ ContDiff ℝ 2 (v t)) ∧
  ∀ t, 0 < t → ∀ x,
    HasDerivAt (fun τ => u τ x)
      (d₁ * Laplacian.laplacian (u t) x + P.field ![u t x, v t x] 0) t ∧
    HasDerivAt (fun τ => v τ x)
      (d₂ * Laplacian.laplacian (v t) x + P.field ![u t x, v t x] 1) t

/-- **Nonlocal predator–prey model with fear, prey refuge and additional food.** Let $d_1, d_2$ be
real numbers, $L$ a period and $\phi : \mathbb{R} \to \mathbb{R}$ a kernel, and write
$$(\phi * v)(x, t) = \int_{-\infty}^{\infty} \phi(x - y)\, v(y, t)\, dy.$$
A pair $u, v : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ of prey and predator densities on the
line is a solution of the nonlocal model with diffusion coefficients $d_1, d_2$ and kernel $\phi$,
$$\begin{aligned}
\frac{\partial u}{\partial t} &= d_1 \frac{\partial^2 u}{\partial x^2}
  + \frac{ru}{1 + \omega(\phi * v)} - du - pu^2 - \frac{a(1-m)uv}{s + (1-m)u + lv},\\
\frac{\partial v}{\partial t} &= d_2 \frac{\partial^2 v}{\partial x^2}
  + \frac{ca\{(1-m)u + \eta A\}v}{s + (1-m)u + lv} - \mu_1 v - \mu_2 v^2,
\end{aligned}$$
with $s = b + \alpha\eta A$ and the parameters
$r, d, p, a, m, b, \alpha, \eta, A, c, \mu_1, \mu_2, \omega, l$ of the model (`Params`), for times
$t > 0$ and $L$-periodic in $x$, when:
* for each $t > 0$, $u(t, \cdot)$ and $v(t, \cdot)$ are $L$-periodic and twice continuously
  differentiable;
* $u$ and $v$ are continuously differentiable in $(t, x)$ on $(0, \infty) \times \mathbb{R}$;
* both equations hold at every $t > 0$ and $x \in \mathbb{R}$, where a quotient by zero is read as
  $0$ and the integral of a function that is not integrable as $0$.

Only the fear term is nonlocal: the predation and growth terms use the predator density $v$ at
$x$. With $\phi * v = v$ the equations are those of the spatial model in one dimension.

The source's system (6) is this model for a kernel of nonlocal fear $\phi = \phi_\delta$ (it uses
the top-hat kernel), with periodic boundary conditions and nonnegative initial conditions, every
parameter positive and $r > d$. Here the periodic boundary conditions are the periodicity in $x$,
and the kernel's properties, the initial conditions and the signs of the parameters are not part
of the definition.

Source: [S. Saha, S. Pal and R. Melnik, *Analysis of the impact of fear in the presence of
additional food and prey refuge with nonlocal predator-prey models*
(§2.2, (6), p. 6)][saha2025fear]. -/
def IsNonlocalSolution (d₁ d₂ L : ℝ) (φ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  (∀ t, 0 < t → Function.Periodic (u t) L ∧ Function.Periodic (v t) L) ∧
  ContDiffOn ℝ 1 (fun q : ℝ × ℝ => u q.1 q.2) (Ioi 0 ×ˢ univ) ∧
  ContDiffOn ℝ 1 (fun q : ℝ × ℝ => v q.1 q.2) (Ioi 0 ×ˢ univ) ∧
  (∀ t, 0 < t → ContDiff ℝ 2 (u t) ∧ ContDiff ℝ 2 (v t)) ∧
  ∀ t, 0 < t → ∀ x,
    HasDerivAt (fun τ => u τ x)
      (d₁ * iteratedDeriv 2 (u t) x +
        P.nonlocalField ![u t x, v t x] (fearDensity φ (v t) x) 0) t ∧
    HasDerivAt (fun τ => v τ x)
      (d₂ * iteratedDeriv 2 (v t) x +
        P.nonlocalField ![u t x, v t x] (fearDensity φ (v t) x) 1) t

variable {P}

/-- **Homogeneous steady states of the spatial and nonlocal predator–prey models.** Let
$\phi : \mathbb{R} \to \mathbb{R}$ have integral $1$, as a kernel of nonlocal fear does, and let
$u_0, v_0$ be real numbers. For every dimension, all diffusion coefficients and all periods, the
constant densities $u \equiv u_0$, $v \equiv v_0$ solve the spatial model exactly when $(u_0, v_0)$
is an equilibrium of the kinetics,
$$\frac{ru_0}{1 + \omega v_0} - du_0 - pu_0^2 - \frac{a(1-m)u_0v_0}{s + (1-m)u_0 + lv_0} = 0,
\qquad \frac{ca\{(1-m)u_0 + \eta A\}v_0}{s + (1-m)u_0 + lv_0} - \mu_1 v_0 - \mu_2 v_0^2 = 0,$$
with quotients by zero read as $0$; and for all diffusion coefficients and all periods, they solve
the nonlocal model with kernel $\phi$ exactly when $(u_0, v_0)$ is an equilibrium of the kinetics.
So the two models have the same spatially homogeneous steady states.

Source: [S. Saha, S. Pal and R. Melnik, *Analysis of the impact of fear in the presence of
additional food and prey refuge with nonlocal predator-prey models* (§2.2, p. 6)][saha2025fear],
which assumes $\int_{-\infty}^{\infty} \phi_\delta(y)\,dy = 1$ "to preserve the same homogeneous
steady-state solutions for both the local and nonlocal models"; the statement and proof are derived
here. -/
theorem homogeneous_steadyState_iff {φ : ℝ → ℝ} (hφ : ∫ y, φ y = 1) (u₀ v₀ : ℝ) :
    (∀ (n : ℕ) (d₁ d₂ : ℝ) (L : Fin n → ℝ),
        P.IsSpatialSolution d₁ d₂ L (fun _ _ => u₀) (fun _ _ => v₀) ↔ P.field ![u₀, v₀] = 0) ∧
      ∀ d₁ d₂ L : ℝ,
        P.IsNonlocalSolution d₁ d₂ L φ (fun _ _ => u₀) (fun _ _ => v₀) ↔
          P.field ![u₀, v₀] = 0 := by
  have hfield : P.field ![u₀, v₀] = 0 ↔ P.field ![u₀, v₀] 0 = 0 ∧ P.field ![u₀, v₀] 1 = 0 := by
    refine ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ => ?_⟩
    funext i
    fin_cases i
    exacts [h0, h1]
  have hnl : P.nonlocalField ![u₀, v₀] v₀ = P.field ![u₀, v₀] := P.nonlocalField_self ![u₀, v₀]
  refine ⟨fun n d₁ d₂ L => ?_, fun d₁ d₂ L => ?_⟩
  · rw [hfield]
    constructor
    · rintro ⟨-, -, -, -, h⟩
      obtain ⟨hu, hv⟩ := h 1 one_pos 0
      simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, mul_zero, zero_add] at hu hv
      exact ⟨((hasDerivAt_const (1 : ℝ) u₀).unique hu).symm,
        ((hasDerivAt_const (1 : ℝ) v₀).unique hv).symm⟩
    · rintro ⟨h0, h1⟩
      refine ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, contDiffOn_const, contDiffOn_const,
        fun _ _ => ⟨contDiff_const, contDiff_const⟩, fun t _ x => ?_⟩
      simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, mul_zero, zero_add, h0, h1]
      exact ⟨hasDerivAt_const t u₀, hasDerivAt_const t v₀⟩
  · rw [hfield]
    constructor
    · rintro ⟨-, -, -, -, h⟩
      obtain ⟨hu, hv⟩ := h 1 one_pos 0
      simp only [iteratedDeriv_const, OfNat.ofNat_ne_zero, ↓reduceIte, mul_zero, zero_add,
        fearDensity_const hφ, hnl] at hu hv
      exact ⟨((hasDerivAt_const (1 : ℝ) u₀).unique hu).symm,
        ((hasDerivAt_const (1 : ℝ) v₀).unique hv).symm⟩
    · rintro ⟨h0, h1⟩
      refine ⟨fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩, contDiffOn_const, contDiffOn_const,
        fun _ _ => ⟨contDiff_const, contDiff_const⟩, fun t _ x => ?_⟩
      simp only [iteratedDeriv_const, OfNat.ofNat_ne_zero, ↓reduceIte, mul_zero, zero_add,
        fearDensity_const hφ, hnl, h0, h1]
      exact ⟨hasDerivAt_const t u₀, hasDerivAt_const t v₀⟩

end Params

end Domains.Biology.Ecology.FearRefugeAdditionalFood
