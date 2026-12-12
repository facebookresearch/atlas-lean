/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MichaelisMenten
public import MathlibExt.Analysis.GrowthFragmentation.MomentBalance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A mass-structured model of yeast in wine fermentation

Schenk and Schulz, *Existence, Uniqueness and Numerical Modeling of Wine Fermentation Based on
Integro-Differential Equations*, arXiv:2104.06777v1, §2.1. Time is the first argument of a
trajectory. The two-Gaussian daughter kernel is the formula (2.6), not a renormalized kernel.
The daughter normalization (2.8) is a modeling desideratum, not an identity of that formula.
The moment calculation therefore retains the actual kernel moments until the corresponding
per-parent hypotheses are supplied. The solution predicate defaults to the raw kernel; the same
balances also apply to a supplied daughter kernel. Cell number and biomass use different weights.
-/

@[expose] public section

open Set MeasureTheory
open scoped Interval NNReal
open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate mmRate_strictMono mmRate_nonneg_and_le)

namespace YeastFermentation

/-- Parameters of the finite mass interval, temperature-dependent kinetics, binary division and
yields. Mass endpoints are nonnegative and ordered; Michaelis constants, oxygen offset, ethanol
tolerance, ethanol-death parameters and yields are positive. Affine-law coefficients, division
parameters and natural mortality are nonnegative, with `transition < division`. Rate signs at the
chosen temperature are imposed on solutions rather than extrapolated to every real temperature.
Sources: Schenk & Schulz, arXiv:2104.06777v1, §2.1, (2.1)–(2.20). -/
structure Parameters where
  /-- Minimum cell mass, nonnegative.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.1). -/
  lo : ℝ≥0
  /-- Maximum cell mass, nonnegative.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.1). -/
  hi : ℝ≥0
  /-- The mass interval has positive length.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.1)–(2.3). -/
  lt_mass : lo < hi
  /-- The nonnegative transition mass at which budding begins.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.6)–(2.7). -/
  transition : ℝ≥0
  /-- The nonnegative division mass at which the division rate plateaus.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.7). -/
  division : ℝ≥0
  /-- The transition mass precedes the division mass.
Sources: Schenk & Schulz, arXiv:2104.06777v1, §2.1, Fig. 2.1. -/
  lt_division : transition < division
  /-- The nonnegative coefficients `(μ₁, μ₂)` give `μmax(T) = μ₁T − μ₂`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, §2.1, following (2.20). -/
  mu : ℝ≥0 × ℝ≥0
  /-- The nonnegative coefficients `(β₁, β₂)` give `βmax(T) = β₁T − β₂`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, §2.1, following (2.20). -/
  alcohol : ℝ≥0 × ℝ≥0
  /-- The nonnegative coefficients `(K_E1, K_E2)` give `K_E(T) = K_E2 − K_E1 T`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, §2.1, following (2.20). -/
  inhibition : ℝ≥0 × ℝ≥0
  /-- Positive nitrogen half-saturation constant `K_N`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.4). -/
  kN : Ioi (0 : ℝ)
  /-- Positive sugar half-saturation constant for cell growth `K_S1`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.4). -/
  kS₁ : Ioi (0 : ℝ)
  /-- Positive oxygen half-saturation constant `K_O`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.4). -/
  kO : Ioi (0 : ℝ)
  /-- Positive sugar half-saturation constant for ethanol production `K_S`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.20). -/
  kS : Ioi (0 : ℝ)
  /-- Positive oxygen-independent growth offset `ε`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.4). -/
  epsilon : Ioi (0 : ℝ)
  /-- Nonnegative two-peak kernel amplitude `λ`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.6). -/
  amplitude : ℝ≥0
  /-- Nonnegative Gaussian concentration parameter `β` for daughter partition.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.6). -/
  beta : ℝ≥0
  /-- Nonnegative plateau division rate `γ`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.7). -/
  gamma : ℝ≥0
  /-- Nonnegative Gaussian concentration parameter `δ` for division frequency.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.7). -/
  delta : ℝ≥0
  /-- Positive ethanol tolerance `tol` at which the ethanol mortality vanishes.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.5). -/
  tolerance : Ioi (0 : ℝ)
  /-- Positive ethanol-response steepness `k_d1`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.5). -/
  steepness : Ioi (0 : ℝ)
  /-- Positive ethanol-mortality scale `k_d2`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.5). -/
  deathScale : Ioi (0 : ℝ)
  /-- Nonnegative natural death rate `k_d`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.1). -/
  naturalDeath : ℝ≥0
  /-- Positive nitrogen uptake coefficient `k₁`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.10). -/
  k₁ : Ioi (0 : ℝ)
  /-- Positive sugar-to-ethanol coefficient `k₂`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.17). -/
  k₂ : Ioi (0 : ℝ)
  /-- Positive sugar-for-growth coefficient `k₃`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.17). -/
  k₃ : Ioi (0 : ℝ)
  /-- Positive oxygen uptake coefficient `k₄`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.12). -/
  k₄ : Ioi (0 : ℝ)

/-- At mass `m`, temperature `T`, and concentrations `N,S,O`, the growth rate with offset `e`
is `(μ₁T−μ₂) N/(K_N+N) S/(K_S1+S) (O/(K_O+O)+e) m`. Use `e = ε > 0` for cell
growth and `e = 0` for oxygen consumption. Division by zero is totalized to zero.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.4), (2.14). -/
noncomputable def Parameters.growth (q : Parameters) (e T N S O m : ℝ) : ℝ :=
  ((q.mu.1 : ℝ) * T - q.mu.2) * mmRate 1 q.kN N * mmRate 1 q.kS₁ S *
    (mmRate 1 q.kO O + e) * m

/-- Ethanol production at mass `m` is `(β₁T−β₂) S/(K_S+S) K_E(T)/(K_E(T)+E) m`,
where `K_E(T) = K_E2−K_E1 T`; division by zero is totalized to zero for the bare rate.
A solution requires `K_E(T)+E > 0`, so this convention is not used on its trajectory.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.20) and the following paragraph. -/
noncomputable def Parameters.ethanolRate (q : Parameters) (T S E m : ℝ) : ℝ :=
  let K := (q.inhibition.2 : ℝ) - q.inhibition.1 * T
  ((q.alcohol.1 : ℝ) * T - q.alcohol.2) * mmRate 1 q.kS S * (K / (K + E)) * m

/-- The ethanol mortality is `(1/2 + arctan(k_d1(E−tol))/π) k_d2 (E−tol)²` at every real `E`;
there is no cutoff below tolerance.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.5). -/
noncomputable def Parameters.ethanolDeath (q : Parameters) (E : ℝ) : ℝ :=
  (1 / 2 + Real.arctan (q.steepness.1 * (E - q.tolerance.1)) / Real.pi) * q.deathScale.1 *
    (E - q.tolerance.1) ^ 2

/-- The division rate `Γ(m)` is zero through `m_t`, `γ exp(−δ(m−m_d)²)` between `m_t` and
`m_d`, and `γ` from `m_d` onwards.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.7). -/
noncomputable def Parameters.divisionRate (q : Parameters) (m : ℝ) : ℝ :=
  if m ≤ q.transition then 0 else if m < q.division then
    q.gamma * Real.exp (-(q.delta : ℝ) * (m - q.division) ^ 2) else q.gamma

/-- The daughter kernel at child mass `x` and parent mass `y` is the sum of Gaussians
`λ exp(−β(x−m_t)²) + λ exp(−β(x−y+m_t)²)` when `x < y` and `m_t < y`, and zero otherwise.
This is the raw kernel; the formula alone does not impose unit integral for each parent.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.6), contrasted with (2.8). -/
noncomputable def Parameters.partition (q : Parameters) (x y : ℝ) : ℝ :=
  if x < y ∧ (q.transition : ℝ) < y then
    q.amplitude * Real.exp (-(q.beta : ℝ) * (x - q.transition) ^ 2) +
    q.amplitude * Real.exp (-(q.beta : ℝ) * (x - y + q.transition) ^ 2) else 0

/-- For any positive daughter mass `x` strictly below the parent mass `y`, reflection
`x ↦ y−x` interchanges the two kernel peaks and leaves their sum unchanged, including
when the parent is below the division threshold. This is not normalization on a truncated interval.
Sources: derived here from Schenk & Schulz, arXiv:2104.06777v1, (2.6), (2.9). -/
theorem Parameters.partition_reflect (q : Parameters) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    q.partition x y = q.partition (y - x) y := by
  by_cases ht : (q.transition : ℝ) < y
  · have hyx : y - x < y := by linarith
    simp only [Parameters.partition, hxy, hyx, ht, and_self, ite_true]
    rw [show (y - x - (q.transition : ℝ)) ^ 2 = (x - y + q.transition) ^ 2 by ring,
      show (y - x - y + (q.transition : ℝ)) ^ 2 = (x - q.transition) ^ 2 by ring, add_comm]
  · simp [Parameters.partition, ht]

/-- At fixed temperature with nonnegative `μmax(T)`, mass and offset, growth is nondecreasing
when nitrogen, sugar and oxygen are each increased from nonnegative concentrations.
Sources: derived here from Schenk & Schulz, arXiv:2104.06777v1, (2.4), (2.14). -/
theorem Parameters.growth_mono (q : Parameters) {e T m N S O N' S' O' : ℝ}
    (hμ : 0 ≤ (q.mu.1 : ℝ) * T - q.mu.2) (he : 0 ≤ e) (hm : 0 ≤ m)
    (hN : 0 ≤ N) (hS : 0 ≤ S) (hO : 0 ≤ O) (hn : N ≤ N') (hs : S ≤ S') (ho : O ≤ O') :
    q.growth e T N S O m ≤ q.growth e T N' S' O' m := by
  have mono (K : Ioi (0 : ℝ)) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      mmRate 1 K x ≤ mmRate 1 K y :=
    (mmRate_strictMono zero_lt_one K.2).monotoneOn hx (hx.trans hxy) hxy
  have pos (K : Ioi (0 : ℝ)) {x : ℝ} (hx : 0 ≤ x) := (mmRate_nonneg_and_le zero_le_one K.2 hx).1
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left (mono q.kN hN hn) hμ) (mono q.kS₁ hS hs)
      (pos q.kS₁ hS) (mul_nonneg hμ (pos q.kN (hN.trans hn))))
    (add_le_add (mono q.kO hO ho) (le_refl e)) (add_nonneg (pos q.kO hO) he)
    (mul_nonneg (mul_nonneg hμ (pos q.kN (hN.trans hn))) (pos q.kS₁ (hS.trans hs)))) hm

/-- The unknowns are number density `W(t,m)` and the four concentration trajectories
`N(t), S(t), O(t), E(t)`. Equations and initial values are specified by `IsSolution`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, §2.1, (2.1)–(2.20). -/
structure State where
  /-- Yeast number density at time `t` and mass `m`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.1). -/
  W : ℝ → ℝ → ℝ
  /-- Assimilable nitrogen concentration as a function of time.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.10). -/
  N : ℝ → ℝ
  /-- Sugar concentration as a function of time.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.15). -/
  S : ℝ → ℝ
  /-- Oxygen concentration as a function of time.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.12). -/
  O : ℝ → ℝ
  /-- Ethanol concentration as a function of time.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.18). -/
  E : ℝ → ℝ

/-- The mass transport flux is the offset growth rate at the current temperature and
concentrations multiplied by the local number density: `F(t,m) = rε(m,N,S,O)W(t,m)`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.1), (2.3), (2.4). -/
noncomputable def Parameters.flux (q : Parameters) (X : State) (T : ℝ → ℝ) (t m : ℝ) : ℝ :=
  q.growth q.epsilon (T t) (X.N t) (X.S t) (X.O t) m * X.W t m

/-- The density of division events is `Γ(m)W(t,m)`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.1), (2.7). -/
noncomputable def Parameters.divisions (q : Parameters) (X : State) (t m : ℝ) : ℝ :=
  q.divisionRate m * X.W t m

/-- A classical solution on the time window `[0,τ]` consists of a physical trajectory with
initial data `W₀,N₀,S₀,O₀,E₀=0`, time continuity up to both endpoints, nonnegative
concentrations, density and temperature rates, positive ethanol-inhibition denominator, finite
mass integrals, continuous mass flux with zero boundary traces, the growth–fragmentation equation
in the open mass interval, and the nitrogen, oxygen, sugar and ethanol balances. Differential
equations hold at interior times. At each interior child mass the birth integrand is integrable
in parent mass. Its kernel defaults to (2.6); replacing it changes only the birth term and its
integrability condition. No normalization or existence claim is made.
Sources: Schenk & Schulz, arXiv:2104.06777v1, §2.1, (2.1)–(2.20). -/
structure IsSolution (q : Parameters) (X : State) (T W₀ : ℝ → ℝ) (N₀ S₀ O₀ τ : ℝ)
    (p : ℝ → ℝ → ℝ := q.partition) : Prop where
  /-- The observation horizon is positive.
Sources: Schenk & Schulz, arXiv:2104.06777v1, §2.1 (positive-time evolution). -/
  horizon_pos : 0 < τ
  /-- At time zero the density on the mass interval is `W₀`, and the four concentrations are
`N₀,S₀,O₀,0` in nitrogen, sugar, oxygen, ethanol order.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.2), (2.11), (2.13), (2.16), (2.19). -/
  initial : EqOn (X.W 0) W₀ (Icc q.lo q.hi : Set ℝ) ∧
    X.N 0 = N₀ ∧ X.S 0 = S₀ ∧ X.O 0 = O₀ ∧ X.E 0 = 0
  /-- Density at each mass and all four concentrations are continuous on `[0,τ]`, including
right continuity at the prescribed initial data and left continuity at the terminal time.
Sources: classical initial-value interpretation of Schenk & Schulz, arXiv:2104.06777v1,
(2.1)–(2.3), (2.10)–(2.19). -/
  time_cont : (∀ m ∈ (Icc q.lo q.hi : Set ℝ), ContinuousOn (fun t ↦ X.W t m) (Icc 0 τ)) ∧
    ContinuousOn X.N (Icc 0 τ) ∧ ContinuousOn X.S (Icc 0 τ) ∧
    ContinuousOn X.O (Icc 0 τ) ∧ ContinuousOn X.E (Icc 0 τ)
  /-- At times in `[0,τ]` the four concentrations are nonnegative and `W` is nonnegative
throughout the closed mass interval.
Sources: Schenk & Schulz, arXiv:2104.06777v1, §2.1 (densities and concentrations). -/
  nonneg : ∀ t ∈ Icc 0 τ, 0 ≤ X.N t ∧ 0 ≤ X.S t ∧ 0 ≤ X.O t ∧ 0 ≤ X.E t ∧
    ∀ m ∈ (Icc q.lo q.hi : Set ℝ), 0 ≤ X.W t m
  /-- At all observed temperatures the three affine laws `μmax, βmax, K_E` are nonnegative.
Sources: Schenk & Schulz, arXiv:2104.06777v1, §2.1, following (2.20). -/
  temperature : ∀ t ∈ Icc 0 τ, 0 ≤ (q.mu.1 : ℝ) * T t - q.mu.2 ∧
    0 ≤ (q.alcohol.1 : ℝ) * T t - q.alcohol.2 ∧ 0 ≤ (q.inhibition.2 : ℝ) - q.inhibition.1 * T t
  /-- The product-inhibition denominator `K_E(T(t))+E(t)` is strictly positive on `[0,τ]`.
Sources: domain of the quotient in Schenk & Schulz, arXiv:2104.06777v1, (2.20). -/
  inhibition_pos : ∀ t ∈ Icc 0 τ, 0 < (q.inhibition.2 : ℝ) - q.inhibition.1 * T t + X.E t
  /-- At each time in the window the number density is integrable over the finite mass interval.
Sources: Schenk & Schulz, arXiv:2104.06777v1, §2.1 (cell number density). -/
  finite_density : ∀ t ∈ Icc 0 τ, IntervalIntegrable (X.W t) volume q.lo q.hi
  /-- At each observed time the flux is continuous in mass up to both boundaries, so the
endpoint values in (2.3) agree with the one-sided traces of the interior flux.
Sources: classical no-flux boundary condition in Schenk & Schulz, arXiv:2104.06777v1, (2.3). -/
  flux_cont : ∀ t ∈ Icc 0 τ, ContinuousOn (q.flux X T t) (Icc q.lo q.hi : Set ℝ)
  /-- At each time in `[0,τ]` the mass flux vanishes at both endpoints.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.3). -/
  no_flux : ∀ t ∈ Icc 0 τ, q.flux X T t q.lo = 0 ∧ q.flux X T t q.hi = 0
  /-- At interior times the mass flux is differentiable at interior masses.
Sources: classical interpretation of the spatial derivative in Schenk & Schulz,
arXiv:2104.06777v1, (2.1). -/
  flux_diff : ∀ t ∈ Ioo 0 τ, ∀ m ∈ (Ioo q.lo q.hi : Set ℝ), DifferentiableAt ℝ (q.flux X T t) m
  /-- At each interior time and child mass, the daughter kernel times the parent division-event
density is integrable over parent mass. The birth term is thus a finite integral, not the
totalized value of a divergent integral.
Sources: integrability of the birth term in Schenk & Schulz, arXiv:2104.06777v1, (2.1). -/
  birth_integrable : ∀ t ∈ Ioo 0 τ, ∀ x ∈ (Ioo q.lo q.hi : Set ℝ),
    IntervalIntegrable (fun y ↦ p x y * q.divisions X t y) volume q.lo q.hi
  /-- At each interior time and mass the density's time derivative is `−∂m F + 2∫pΓW − ΓW
− (Φ(E)+k_d)W`, with the parent integrated over the entire mass interval.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.1). -/
  pbe : ∀ t ∈ Ioo 0 τ, ∀ m ∈ (Ioo q.lo q.hi : Set ℝ), HasDerivAt (fun s ↦ X.W s m)
    (GrowthFragmentation.balanceRate q.lo q.hi (q.ethanolDeath (X.E t) + q.naturalDeath)
      (q.flux X T t) (q.divisions X t) (X.W t) p m) t
  /-- At interior times, `N' = −k₁∫ rε W` and `O' = −k₄∫ r₀ W`: only oxygen uptake
uses the offset-free growth rate.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.10), (2.12), (2.14). -/
  nutrients : ∀ t ∈ Ioo 0 τ,
    HasDerivAt X.N (-q.k₁.1 * ∫ m in (q.lo : ℝ)..q.hi, q.flux X T t m) t ∧
    HasDerivAt X.O (-q.k₄.1 * ∫ m in (q.lo : ℝ)..q.hi,
      q.growth 0 (T t) (X.N t) (X.S t) (X.O t) m * X.W t m) t
  /-- At interior times, `S' = −∫(k₂ q_E + k₃ rε)W` and `E' = ∫q_E W`.
Sources: Schenk & Schulz, arXiv:2104.06777v1, (2.15), (2.17), (2.18), (2.20). -/
  products : ∀ t ∈ Ioo 0 τ,
    HasDerivAt X.S (-(∫ m in (q.lo : ℝ)..q.hi,
      (q.k₂.1 * q.ethanolRate (T t) (X.S t) (X.E t) m +
        q.k₃.1 * q.growth q.epsilon (T t) (X.N t) (X.S t) (X.O t) m) * X.W t m)) t ∧
    HasDerivAt X.E (∫ m in (q.lo : ℝ)..q.hi, q.ethanolRate (T t) (X.S t) (X.E t) m * X.W t m) t

/-- For a solution with daughter kernel `p` and the specified initial data, at an interior time `t`,
let `w` be continuous on the closed mass interval, with integrable derivative `w'` in its interior.
Assume `MomentRegularAt`: integrable flux derivative and weighted densities,
product-integrable weighted births and locally measurable weighted density with an integrable
local time-Lipschitz envelope. With `B=ΓW` and `D=Φ(E)+k_d`, the derivative of `∫wW` is
`∫w'F + 2∫(∫w p)B − ∫wB − D∫wW`. Both boundary terms vanish by (2.3).
Sources: derived here from Schenk & Schulz, arXiv:2104.06777v1, (2.1)–(2.3). -/
theorem IsSolution.hasDerivAt_moment {q : Parameters} {X : State} {T W₀ : ℝ → ℝ}
    {N₀ S₀ O₀ τ t : ℝ} {p : ℝ → ℝ → ℝ} (sol : IsSolution q X T W₀ N₀ S₀ O₀ τ p)
    (ht : t ∈ Ioo 0 τ)
    {w w' : ℝ → ℝ} (reg : GrowthFragmentation.MomentRegularAt q.lo q.hi t w (q.flux X T t)
      (q.divisions X t) p X.W) (hw : ContinuousOn w (uIcc q.lo q.hi : Set ℝ))
    (hw' : ∀ x ∈ (Ioo q.lo q.hi : Set ℝ), HasDerivAt w (w' x) x)
    (hwi : IntervalIntegrable w' volume q.lo q.hi) :
    HasDerivAt (fun s ↦ ∫ x in (q.lo : ℝ)..q.hi, w x * X.W s x)
      ((∫ x in (q.lo : ℝ)..q.hi, w' x * q.flux X T t x) +
        2 * (∫ y in (q.lo : ℝ)..q.hi, (∫ x in (q.lo : ℝ)..q.hi, w x * p x y) *
          q.divisions X t y) - (∫ x in (q.lo : ℝ)..q.hi, w x * q.divisions X t x) -
          (q.ethanolDeath (X.E t) + q.naturalDeath) *
            ∫ x in (q.lo : ℝ)..q.hi, w x * X.W t x) t := by
  obtain ⟨ha, hb⟩ := sol.no_flux t ⟨ht.1.le, ht.2.le⟩
  simpa only [ha, hb, mul_zero, sub_zero, zero_add] using
    GrowthFragmentation.hasDerivAt_moment (show (q.lo : ℝ) ≤ q.hi from q.lt_mass.le) reg
      (by simpa only [uIcc_of_le (show (q.lo : ℝ) ≤ q.hi from q.lt_mass.le)] using
        sol.flux_cont t ⟨ht.1.le, ht.2.le⟩) (sol.flux_diff t ht) hw hw' hwi (sol.pbe t ht)

/-- At an interior time of a solution with the specified initial data, assume moment regularity
for weight one (integrable flux derivative, density, division and joint birth
densities, local measurability and an integrable time-Lipschitz envelope). If the supplied daughter
kernel has unit integral for each dividing interior parent, then the derivative of cell number
is `∫ΓW − (Φ(E)+k_d)∫W`. One division adds one cell, not two.
Sources: derived here from Schenk & Schulz, arXiv:2104.06777v1, (2.1), (2.3), (2.8). -/
theorem IsSolution.hasDerivAt_cellNumber {q : Parameters} {X : State} {T W₀ : ℝ → ℝ}
    {N₀ S₀ O₀ τ t : ℝ} {p : ℝ → ℝ → ℝ} (sol : IsSolution q X T W₀ N₀ S₀ O₀ τ p)
    (ht : t ∈ Ioo 0 τ)
    (reg : GrowthFragmentation.MomentRegularAt q.lo q.hi t (fun _ ↦ 1) (q.flux X T t)
      (q.divisions X t) p X.W)
    (hn : ∀ y ∈ (Ioo q.lo q.hi : Set ℝ), q.divisionRate y ≠ 0 →
      (∫ x in (q.lo : ℝ)..q.hi, p x y) = 1) :
    HasDerivAt (fun s ↦ ∫ x in (q.lo : ℝ)..q.hi, X.W s x)
      ((∫ x in (q.lo : ℝ)..q.hi, q.divisions X t x) -
        (q.ethanolDeath (X.E t) + q.naturalDeath) * ∫ x in (q.lo : ℝ)..q.hi, X.W t x) t := by
  have h := sol.hasDerivAt_moment ht reg (w' := fun _ ↦ 0) continuousOn_const
    (fun x _ ↦ hasDerivAt_const x 1) intervalIntegrable_const
  simp only [zero_mul, intervalIntegral.integral_zero, zero_add, one_mul] at h
  apply h.congr_deriv
  have eq : (∫ y in (q.lo : ℝ)..q.hi, (∫ x in (q.lo : ℝ)..q.hi, p x y) *
      q.divisions X t y) = ∫ y in (q.lo : ℝ)..q.hi, q.divisions X t y := by
    apply intervalIntegral.integral_congr_Ioo_of_le (show (q.lo : ℝ) ≤ q.hi from q.lt_mass.le)
    intro y hy
    by_cases hΓ : q.divisionRate y = 0
    · simp [Parameters.divisions, hΓ]
    · simp [hn y hy hΓ]
  rw [eq]
  ring

/-- At an interior time of a solution with the specified initial data, assume moment regularity
for weight `m` (integrable flux derivative and mass-weighted population,
division and joint birth densities, local measurability and integrable time-Lipschitz bound).
If twice the supplied kernel's daughter first moment equals each dividing interior parent's mass,
then biomass has derivative `∫rε W − (Φ(E)+k_d)∫mW`. No division or boundary term remains.
Sources: derived here from Schenk & Schulz, arXiv:2104.06777v1, (2.1), (2.3), with the
mass-conservation condition on the actual integration interval made explicit; cf. (2.8)–(2.9). -/
theorem IsSolution.hasDerivAt_totalBiomass {q : Parameters} {X : State} {T W₀ : ℝ → ℝ}
    {N₀ S₀ O₀ τ t : ℝ} {p : ℝ → ℝ → ℝ} (sol : IsSolution q X T W₀ N₀ S₀ O₀ τ p)
    (ht : t ∈ Ioo 0 τ)
    (reg : GrowthFragmentation.MomentRegularAt q.lo q.hi t id (q.flux X T t)
      (q.divisions X t) p X.W)
    (hm : ∀ y ∈ (Ioo q.lo q.hi : Set ℝ), q.divisionRate y ≠ 0 →
      2 * (∫ x in (q.lo : ℝ)..q.hi, x * p x y) = y) :
    HasDerivAt (fun s ↦ ∫ x in (q.lo : ℝ)..q.hi, x * X.W s x)
      ((∫ x in (q.lo : ℝ)..q.hi, q.flux X T t x) -
        (q.ethanolDeath (X.E t) + q.naturalDeath) * ∫ x in (q.lo : ℝ)..q.hi, x * X.W t x) t := by
  have h := sol.hasDerivAt_moment ht reg (w' := fun _ ↦ 1) continuous_id.continuousOn
    (fun x _ ↦ hasDerivAt_id x) intervalIntegrable_const
  simp only [id_eq, one_mul] at h
  apply h.congr_deriv
  rw [← intervalIntegral.integral_const_mul]
  have eq : (∫ y in (q.lo : ℝ)..q.hi, 2 * ((∫ x in (q.lo : ℝ)..q.hi, x * p x y) *
      q.divisions X t y)) = ∫ y in (q.lo : ℝ)..q.hi, y * q.divisions X t y := by
    apply intervalIntegral.integral_congr_Ioo_of_le (show (q.lo : ℝ) ≤ q.hi from q.lt_mass.le)
    intro y hy
    by_cases hΓ : q.divisionRate y = 0
    · simp [Parameters.divisions, hΓ]
    · change 2 * ((∫ x in (q.lo : ℝ)..q.hi, x * p x y) * q.divisions X t y) =
        y * q.divisions X t y
      rw [← mul_assoc, hm y hy hΓ]
  rw [eq]
  ring

end YeastFermentation
