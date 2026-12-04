/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Analysis.PDE.CylinderSobolev
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Fokker–Planck control of colon cancer–immune dynamics under combination therapy

Roy and Pal follow the four cell populations `x = (T, N, L, C)` of de Pillis's colon cancer model
(tumour cells, natural killer cells, CD8⁺ T cells and other lymphocytes) under a chemotherapy dose
`u₁` (doxorubicin) and an immunotherapy dose `u₂` (IL-2), perturbed by independent Wiener
processes with constant dispersions `σⱼ`. The density `f(x, t)` of the process, reflected at the
boundary of a bounded Lipschitz domain `Ω ⊆ ℝ⁴₊`, solves the Fokker–Planck equation
`∂ₜf + ∇ · (F(x, U) f) = ½ ∇ · (S² ∇f)` in `Q = Ω × (0, T_f)`, `S = diag(σ₁, …, σ₄)`, with the
no-flux condition `(σⱼ² ∂ⱼf / 2 - Fⱼ f)ⱼ · n̂ = 0` on `∂Ω`, and the therapy `U = (u₁, u₂)` is
chosen to minimize a tracking cost. This module defines the model, the admissible therapies, weak
solutions and the cost, and proves the drift bound and mass conservation;
`WantedExt.Biology.CancerGenomics.ColonCancerFokkerPlanckWanted` states well-posedness, the `L²`
stability bound and the existence of optimal therapies.

* `Params`: the nondimensional model coefficients; `killRate P x`, the ratio-dependent CD8⁺
  killing rate `D = d (L / T)^l / (s + (L / T)^l)`; `drift P x v`, the drift `F(x, v)` at doses
  `v = (u₁, u₂)`.
* `controlBox D`, the dose box `[0, D₁] × [0, D₂]`, and `admissibleControls T_f D`, the set
  `U_ad` of controls in `L²(0, T_f)²` with values in the dose box on `[0, T_f]`.
* `driftSup P Ω D`, the supremum `N` of `|F(x, v)|` over `x ∈ Ω` and doses in the dose box.
* `IsBoundedLipschitzDomain Ω`: `Ω` is open and bounded, and near each boundary point it is the
  region on one side of the graph of a Lipschitz function.
* `IsNoFluxWeakSolution Ω T_f σ V f₀ f`, weak solutions of the no-flux Fokker–Planck problem for
  a drift field `V` in any dimension, and `IsStateSolution P σ Ω T_f U f₀ f`, its case
  `V(t, x) = F(x, U(t))`.
* `cost Ω T_f α ν₁ ν₂ f* f U`, the tracking cost `J(f, U)`.

## Main results

* `drift_sub_drift_zero`: the doses enter the drift affinely.
* `norm_drift_le_driftSup`: on a bounded subset of `ℝ⁴₊`, with `k > 0` and `s > 0`, the values
  `|F(x, v)|` with `v` in the dose box have a finite upper bound, and each is at most
  `driftSup P Ω D`.
* `integral_eq_integral_initial` (Proposition 3.2): on a bounded measurable `Ω`, every weak
  solution conserves mass, `∫_Ω f(x, t) dx = ∫_Ω f₀ dx` for every `t ∈ [0, T_f]`.
* `cost_nonneg`: `J ≥ 0` when `α ≥ 0`, `ν₁ ≥ 0` and `ν₂ ≥ 0`.

## Conventions

* `ℝ⁴ = EuclideanSpace ℝ (Fin 4)` with coordinates `x 0 = T`, `x 1 = N`, `x 2 = L`, `x 3 = C`;
  doses are `v : Fin 2 → ℝ` with `v 0 = u₁` and `v 1 = u₂`, and a control is a map
  `U : ℝ → Fin 2 → ℝ`.
* The constant `s` is the normalized constant `4 s̄·10⁻³ (k₁/k₃)^l` of the source's `D̄`, written
  `s'` on the roadmap page. `L / T = 0` when `T = 0` (Lean division), and `(L / T)^l` is the real
  power `Real.rpow`.
* A time-dependent density is a map `f : ℝ → ℝⁿ → ℝ`, `f t` being its profile at time `t`;
  space-time integrals are over `cylinder T_f Ω = (0, T_f) × Ω` (time first) with Lebesgue
  measure. Spatial test functions are those of `IsTestFunctionOn univ`, and weak derivatives are
  those of `MathlibExt.Analysis.PDE.CylinderSobolev.IsWeakDerivOn`.
* Integrals are Lebesgue integrals, `0` for an integrand that is not integrable.

## References

* S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune response
  using a Fokker-Planck framework", arXiv:2209.03812 (2022): Section 3.2 (the Itô system (3.5),
  the Fokker–Planck equation (3.7), the flux and no-flux condition (3.8)–(3.10), the admissible
  set `U_ad` and the cost (3.11)) and Section 3.3 (Propositions 3.1–3.3 and Theorem 3.1).
  Published as "Optimal Personalized Therapies in Colon Cancer Induced Immune Response using a
  Fokker-Planck Framework", *Mathematics and Computer Science Volume 2* (2023), 33–47,
  <https://doi.org/10.1002/9781119896715.ch3>; numbering here follows arXiv:2209.03812.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder IsWeakDerivOn MemCSobolev)

@[expose] public section

namespace Domains.Biology.CancerGenomics.ColonCancerFokkerPlanck

/-- **Coefficients of the colon cancer–immune model.** The nondimensional coefficients of the
drift of the source's Itô system (3.5): tumour growth `a` and inverse capacity `b`; NK killing
`c`; the CD8⁺ killing rate `d` with saturation constant `s` and exponent `l`; NK recruitment `e`,
death `f` and inactivation `p`; CD8⁺ growth `m`, recruitment `j` with half-saturation `k`,
inactivation `q` and stimulation `r₁`, `r₂`; lymphocyte influx `α` and death `β`; the
chemotherapy kill rates `α₁`, `α₂`, `α₃`, `α₄`; and the immunotherapy stimulation rates `β₂`,
`β₃`. The factors `10⁻¹⁰` and `10⁻⁸` that the source writes in front of `p` and `q`, and the
normalization constants of the killing rate, are absorbed into `p`, `q` and `s`.

Source: S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune
response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.2, (3.3) and (3.5). -/
structure Params where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  s : ℝ
  l : ℝ
  e : ℝ
  f : ℝ
  p : ℝ
  m : ℝ
  j : ℝ
  k : ℝ
  q : ℝ
  r₁ : ℝ
  r₂ : ℝ
  α : ℝ
  β : ℝ
  α₁ : ℝ
  α₂ : ℝ
  α₃ : ℝ
  α₄ : ℝ
  β₂ : ℝ
  β₃ : ℝ

/-- **Ratio-dependent CD8⁺ killing rate.** For coefficients `P` and a state `x = (T, N, L, C)`,
`D(x) = d (L / T)^l / (s + (L / T)^l)`, with `L / T = 0` when `T = 0` and `(L / T)^l` the real
power `Real.rpow`.

Source: S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune
response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.2, the rate `D̄` after
(3.3). -/
noncomputable def killRate (P : Params) (x : E 4) : ℝ :=
  P.d * (x 2 / x 0) ^ P.l / (P.s + (x 2 / x 0) ^ P.l)

/-- **Drift of the colon cancer–immune system.** For coefficients `P`, a state
`x = (T, N, L, C)` and doses `v = (u₁, u₂)`, the drift `F(x, v) ∈ ℝ⁴` has the components
`F₁, …, F₄` (Lean indices `0, …, 3`)

* `F₁ = a T (1 - b T) - c N T - D T - α₁ u₁ T`,
* `F₂ = e C - f N - p N T - α₂ u₁ N + β₂ u₂ N`,
* `F₃ = m L + j (T / (k + T)) L - q L T + (r₁ N + r₂ C) T - α₃ u₁ L + β₃ u₂ L`,
* `F₄ = α - β C - α₄ u₁ C`,

with `D = killRate P x` and `T / (k + T) = 0` when `k + T = 0`.

Source: S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune
response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.2, the drift of (3.5)
and (3.6). -/
noncomputable def drift (P : Params) (x : E 4) (v : Fin 2 → ℝ) : E 4 :=
  WithLp.toLp 2 ![
    P.a * x 0 * (1 - P.b * x 0) - P.c * x 1 * x 0 - killRate P x * x 0 - P.α₁ * v 0 * x 0,
    P.e * x 3 - P.f * x 1 - P.p * x 1 * x 0 - P.α₂ * v 0 * x 1 + P.β₂ * v 1 * x 1,
    P.m * x 2 + P.j * (x 0 / (P.k + x 0)) * x 2 - P.q * x 2 * x 0 +
      (P.r₁ * x 1 + P.r₂ * x 3) * x 0 - P.α₃ * v 0 * x 2 + P.β₃ * v 1 * x 2,
    P.α - P.β * x 3 - P.α₄ * v 0 * x 3]

/-- **Dose box.** For dose bounds `D = (D₁, D₂)`, the set of doses `v : Fin 2 → ℝ` with
`0 ≤ v i ≤ D i` for `i = 0, 1`.

Source: S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune
response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.2, the admissible set
`U_ad` after (3.7). -/
def controlBox (D : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {v | ∀ i, 0 ≤ v i ∧ v i ≤ D i}

/-- **Admissible therapies.** For a final time `T_f` and dose bounds `D`, the set `U_ad` of
controls `U : ℝ → Fin 2 → ℝ` whose components `t ↦ U t i` lie in `L²(0, T_f)` and whose values
`U t` lie in the dose box `controlBox D` for every `t ∈ [0, T_f]`; values at times outside
`[0, T_f]` are unconstrained.

Source: S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune
response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.2, the admissible set
`U_ad` after (3.7). -/
def admissibleControls (Tf : ℝ) (D : Fin 2 → ℝ) : Set (ℝ → Fin 2 → ℝ) :=
  {U | (∀ i, MemLp (fun t => U t i) 2 (volume.restrict (Ioo 0 Tf))) ∧
    ∀ t ∈ Icc 0 Tf, U t ∈ controlBox D}

/-- **Supremum of the drift.** `N = sup |F(x, v)|` over states `x ∈ Ω` and doses `v` in the dose
box `controlBox D`, with `|·|` the Euclidean norm of `ℝ⁴`. As a real supremum (`sSup`) it is `0`
when the set of these values is empty or has no finite upper bound.

Source: S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune
response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.3, Proposition 3.3 (the
supremum `N` of the drift in (3.12)). -/
noncomputable def driftSup (P : Params) (Ω : Set (E 4)) (D : Fin 2 → ℝ) : ℝ :=
  sSup ((fun z : E 4 × (Fin 2 → ℝ) => ‖drift P z.1 z.2‖) '' (Ω ×ˢ controlBox D))

/-- **Bounded Lipschitz domain.** A set `Ω ⊆ ℝⁿ` is a bounded Lipschitz domain if it is open and
bounded, and every boundary point `x₀ ∈ frontier Ω` has a radius `r > 0`, a unit vector `ν` and a
Lipschitz function `γ : ℝⁿ → ℝ` that is constant along `ν` (`γ (y + c • ν) = γ y` for every
real `c`) with `Ω ∩ B(x₀, r) = {y ∈ B(x₀, r) | γ y < ⟪y, ν⟫}`.

Source: S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune
response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.2 (the process is
confined in a Lipschitz domain `Ω` by a reflecting barrier). -/
def IsBoundedLipschitzDomain {n : ℕ} (Ω : Set (E n)) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x₀ ∈ frontier Ω, ∃ r > 0, ∃ ν : E n, ‖ν‖ = 1 ∧ ∃ K : ℝ≥0, ∃ γ : E n → ℝ,
      LipschitzWith K γ ∧ (∀ (y : E n) (c : ℝ), γ (y + c • ν) = γ y) ∧
        Ω ∩ Metric.ball x₀ r = {y | y ∈ Metric.ball x₀ r ∧ γ y < ⟪y, ν⟫}

/-- **Weak solution of a no-flux Fokker–Planck problem.** For `Ω ⊆ ℝⁿ`, a final time `T_f`,
dispersions `σ = (σ₁, …, σₙ)`, a drift field `V : ℝ → ℝⁿ → ℝⁿ` and an initial density `f₀`, a
map `f : ℝ → ℝⁿ → ℝ` is a weak solution of `∂ₜf + ∇ · (V f) = ½ ∑ⱼ σⱼ² ∂ⱼ²f` in
`Q = (0, T_f) × Ω` with `(σⱼ² ∂ⱼf / 2 - Vⱼ f)ⱼ · n̂ = 0` on `∂Ω` and `f(0) = f₀` if

* `f₀ ∈ L²(Ω)`, `f ∈ C([0, T_f]; L²(Ω))` (`MemCSobolev 0`) and `f ∈ L²(Q)`;
* there are `Dⱼf ∈ L²(Q)` such that, for almost every `t ∈ (0, T_f)` and every `j`, `Dⱼf t` is
  the weak partial derivative `∂ⱼ(f t)` on `Ω` (`IsWeakDerivOn Ω (Pi.single j 1)`);
* for every test function `ψ` on `ℝⁿ` (`IsTestFunctionOn univ`) and every `t ∈ [0, T_f]`,
  `∫_Ω f(t) ψ = ∫_Ω f₀ ψ - ∫₀ᵗ ∫_Ω ∑ⱼ (σⱼ² Dⱼf(τ) / 2 - Vⱼ(τ) f(τ)) ∂ⱼψ dx dτ`.

The test functions `ψ` need not vanish on `∂Ω`. Integrals are Lebesgue integrals, `0` for an
integrand that is not integrable.

Source: S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune
response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.2, (3.7)–(3.10), and
Section 3.3, Proposition 3.1 (the class `L²(0, T_f; H¹(Ω)) ∩ C([0, T_f]; L²(Ω))`). -/
def IsNoFluxWeakSolution {n : ℕ} (Ω : Set (E n)) (Tf : ℝ) (σ : Fin n → ℝ)
    (V : ℝ → E n → E n) (f₀ : E n → ℝ) (f : ℝ → E n → ℝ) : Prop :=
  MemLp f₀ 2 (volume.restrict Ω) ∧ MemCSobolev 0 Tf Ω f ∧
    MemLp (Function.uncurry f) 2 (volume.restrict (cylinder Tf Ω)) ∧
    ∃ Df : Fin n → ℝ → E n → ℝ,
      (∀ j, MemLp (Function.uncurry (Df j)) 2 (volume.restrict (cylinder Tf Ω))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 Tf), ∀ j,
        IsWeakDerivOn Ω (Pi.single j 1) (f t) (Df j t)) ∧
      ∀ ψ : E n → ℝ, IsTestFunctionOn univ ψ → ∀ t ∈ Icc 0 Tf,
        ∫ x in Ω, f t x * ψ x = (∫ x in Ω, f₀ x * ψ x) -
          ∫ τ in Ioo 0 t, ∫ x in Ω,
            ∑ j, (σ j ^ 2 / 2 * Df j τ x - V τ x j * f τ x) * partialDeriv j ψ x

/-- **State of the colon cancer Fokker–Planck control problem.** For coefficients `P`,
dispersions `σ`, a set `Ω ⊆ ℝ⁴`, a final time `T_f`, a control `U` and an initial density `f₀`,
`f` is a state for `U` if it is a weak solution of the no-flux Fokker–Planck problem
(`IsNoFluxWeakSolution`) with the drift field `V(t, x) = F(x, U(t))` (`drift`).

Source: S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune
response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.2, (3.7)–(3.10) (the
system written `𝓔(f₀, U) = 0` in Section 3.3). -/
def IsStateSolution (P : Params) (σ : Fin 4 → ℝ) (Ω : Set (E 4)) (Tf : ℝ)
    (U : ℝ → Fin 2 → ℝ) (f₀ : E 4 → ℝ) (f : ℝ → E 4 → ℝ) : Prop :=
  IsNoFluxWeakSolution Ω Tf σ (fun t x => drift P x (U t)) f₀ f

/-- **Tracking cost.** For `Ω ⊆ ℝ⁴`, a final time `T_f`, weights `α`, `ν₁`, `ν₂`, a target
density `f*`, a density `f` and a control `U`,
`J(f, U) = (α / 2) ∫_Q (f - f*)² + (ν₁ / 2) ∫₀^{T_f} (U t 0)² dt + (ν₂ / 2) ∫₀^{T_f} (U t 1)² dt`
with `Q = (0, T_f) × Ω`.

Source: S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune
response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.2, (3.11). -/
noncomputable def cost (Ω : Set (E 4)) (Tf α ν₁ ν₂ : ℝ) (fstar f : ℝ → E 4 → ℝ)
    (U : ℝ → Fin 2 → ℝ) : ℝ :=
  α / 2 * (∫ z in cylinder Tf Ω, (f z.1 z.2 - fstar z.1 z.2) ^ 2) +
    ν₁ / 2 * (∫ t in Ioo 0 Tf, U t 0 ^ 2) + ν₂ / 2 * (∫ t in Ioo 0 Tf, U t 1 ^ 2)

/-- **The doses enter the drift affinely.** For all coefficients `P`, states
`x = (T, N, L, C)` and doses `v = (u₁, u₂)`,
`F(x, v) - F(x, 0) = u₁ (-α₁ T, -α₂ N, -α₃ L, -α₄ C) + u₂ (0, β₂ N, β₃ L, 0)`.

Source: S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune
response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.2, the drift of (3.5). -/
theorem drift_sub_drift_zero (P : Params) (x : E 4) (v : Fin 2 → ℝ) :
    drift P x v - drift P x 0 =
      v 0 • WithLp.toLp 2 ![-(P.α₁ * x 0), -(P.α₂ * x 1), -(P.α₃ * x 2), -(P.α₄ * x 3)] +
        v 1 • WithLp.toLp 2 ![0, P.β₂ * x 1, P.β₃ * x 2, 0] := by
  ext i
  fin_cases i <;> simp [drift] <;> ring

private theorem abs_sub_le_abs_add_abs' (a b : ℝ) : |a - b| ≤ |a| + |b| :=
  abs_le.mpr ⟨by linarith [neg_abs_le a, le_abs_self b], by linarith [le_abs_self a, neg_abs_le b]⟩

private theorem abs_add_le_abs_add_abs' (a b : ℝ) : |a + b| ≤ |a| + |b| :=
  abs_le.mpr ⟨by linarith [neg_abs_le a, neg_abs_le b], by linarith [le_abs_self a, le_abs_self b]⟩

private theorem abs_mul_le_mul' {p z P Z : ℝ} (hp : |p| ≤ P) (hz : |z| ≤ Z) :
    |p * z| ≤ P * Z := by
  rw [abs_mul]
  exact mul_le_mul hp hz (abs_nonneg _) ((abs_nonneg _).trans hp)

private theorem abs_killRate_le (P : Params) {x : E 4} (hx : ∀ i, 0 ≤ x i) (hs : 0 < P.s) :
    |killRate P x| ≤ |P.d| := by
  unfold killRate
  have hr : 0 ≤ (x 2 / x 0) ^ P.l := Real.rpow_nonneg (div_nonneg (hx 2) (hx 0)) _
  rw [mul_div_assoc, abs_mul]
  have h1 : |(x 2 / x 0) ^ P.l / (P.s + (x 2 / x 0) ^ P.l)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hr (by linarith)), div_le_one (by linarith)]
    linarith
  calc |P.d| * |(x 2 / x 0) ^ P.l / (P.s + (x 2 / x 0) ^ P.l)| ≤ |P.d| * 1 := by gcongr
    _ = |P.d| := mul_one _

private theorem abs_frac_le_one {k T : ℝ} (hk : 0 < k) (hT : 0 ≤ T) : |T / (k + T)| ≤ 1 := by
  rw [abs_of_nonneg (div_nonneg hT (by linarith)), div_le_one (by linarith)]
  linarith

-- The sum of the component bounds used in `abs_drift_le`.
private noncomputable def compBound (P : Params) (R : ℝ) (D : Fin 2 → ℝ) : ℝ :=
  (|P.a| * R * (1 + |P.b| * R) + |P.c| * R * R + |P.d| * R + |P.α₁| * |D 0| * R) +
    (|P.e| * R + |P.f| * R + |P.p| * R * R + |P.α₂| * |D 0| * R + |P.β₂| * |D 1| * R) +
    (|P.m| * R + |P.j| * 1 * R + |P.q| * R * R + (|P.r₁| * R + |P.r₂| * R) * R +
      |P.α₃| * |D 0| * R + |P.β₃| * |D 1| * R) +
    (|P.α| + |P.β| * R + |P.α₄| * |D 0| * R)

private theorem abs_drift_le (P : Params) {x : E 4} {v : Fin 2 → ℝ} {R : ℝ} {D : Fin 2 → ℝ}
    (hR : 0 ≤ R) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ R) (hv : v ∈ controlBox D) (hk : 0 < P.k)
    (hs : 0 < P.s) (i : Fin 4) : |drift P x v i| ≤ compBound P R D := by
  have hxa : ∀ i, |x i| ≤ R := fun i => by rw [abs_of_nonneg (hx i).1]; exact (hx i).2
  have hva : ∀ i, |v i| ≤ |D i| := fun i => by
    rw [abs_of_nonneg (hv i).1, abs_of_nonneg ((hv i).1.trans (hv i).2)]; exact (hv i).2
  have hb : |1 - P.b * x 0| ≤ 1 + |P.b| * R :=
    (abs_sub_le_abs_add_abs' _ _).trans
      (by rw [abs_one]; gcongr; exact abs_mul_le_mul' le_rfl (hxa 0))
  have hK := abs_killRate_le P (fun i => (hx i).1) hs
  have hF := abs_frac_le_one hk (hx 0).1
  have hr : |P.r₁ * x 1 + P.r₂ * x 3| ≤ |P.r₁| * R + |P.r₂| * R :=
    (abs_add_le_abs_add_abs' _ _).trans
      (add_le_add (abs_mul_le_mul' le_rfl (hxa 1)) (abs_mul_le_mul' le_rfl (hxa 3)))
  have t01 := abs_mul_le_mul' (abs_mul_le_mul' (le_refl |P.a|) (hxa 0)) hb
  have t02 := abs_mul_le_mul' (abs_mul_le_mul' (le_refl |P.c|) (hxa 1)) (hxa 0)
  have t03 := abs_mul_le_mul' hK (hxa 0)
  have t04 := abs_mul_le_mul' (abs_mul_le_mul' (le_refl |P.α₁|) (hva 0)) (hxa 0)
  have t11 := abs_mul_le_mul' (le_refl |P.e|) (hxa 3)
  have t12 := abs_mul_le_mul' (le_refl |P.f|) (hxa 1)
  have t13 := abs_mul_le_mul' (abs_mul_le_mul' (le_refl |P.p|) (hxa 1)) (hxa 0)
  have t14 := abs_mul_le_mul' (abs_mul_le_mul' (le_refl |P.α₂|) (hva 0)) (hxa 1)
  have t15 := abs_mul_le_mul' (abs_mul_le_mul' (le_refl |P.β₂|) (hva 1)) (hxa 1)
  have t21 := abs_mul_le_mul' (le_refl |P.m|) (hxa 2)
  have t22 := abs_mul_le_mul' (abs_mul_le_mul' (le_refl |P.j|) hF) (hxa 2)
  have t23 := abs_mul_le_mul' (abs_mul_le_mul' (le_refl |P.q|) (hxa 2)) (hxa 0)
  have t24 := abs_mul_le_mul' hr (hxa 0)
  have t25 := abs_mul_le_mul' (abs_mul_le_mul' (le_refl |P.α₃|) (hva 0)) (hxa 2)
  have t26 := abs_mul_le_mul' (abs_mul_le_mul' (le_refl |P.β₃|) (hva 1)) (hxa 2)
  have t32 := abs_mul_le_mul' (le_refl |P.β|) (hxa 3)
  have t33 := abs_mul_le_mul' (abs_mul_le_mul' (le_refl |P.α₄|) (hva 0)) (hxa 3)
  have p01 : 0 ≤ |P.a| * R * (1 + |P.b| * R) := by positivity
  have p0 : 0 ≤ |P.a| * R * (1 + |P.b| * R) + |P.c| * R * R + |P.d| * R +
      |P.α₁| * |D 0| * R := by positivity
  have p1 : 0 ≤ |P.e| * R + |P.f| * R + |P.p| * R * R + |P.α₂| * |D 0| * R +
      |P.β₂| * |D 1| * R := by positivity
  have p2 : 0 ≤ |P.m| * R + |P.j| * 1 * R + |P.q| * R * R + (|P.r₁| * R + |P.r₂| * R) * R +
      |P.α₃| * |D 0| * R + |P.β₃| * |D 1| * R := by positivity
  have p3 : 0 ≤ |P.α| + |P.β| * R + |P.α₄| * |D 0| * R := by positivity
  unfold compBound
  fin_cases i <;> simp only [drift, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    rw [abs_le] <;> constructor
  all_goals first
    | linarith [neg_abs_le (P.a * x 0 * (1 - P.b * x 0)), le_abs_self (P.a * x 0 * (1 - P.b * x 0)),
        neg_abs_le (P.c * x 1 * x 0), le_abs_self (P.c * x 1 * x 0),
        neg_abs_le (killRate P x * x 0), le_abs_self (killRate P x * x 0),
        neg_abs_le (P.α₁ * v 0 * x 0), le_abs_self (P.α₁ * v 0 * x 0)]
    | linarith [neg_abs_le (P.e * x 3), le_abs_self (P.e * x 3), neg_abs_le (P.f * x 1),
        le_abs_self (P.f * x 1), neg_abs_le (P.p * x 1 * x 0), le_abs_self (P.p * x 1 * x 0),
        neg_abs_le (P.α₂ * v 0 * x 1), le_abs_self (P.α₂ * v 0 * x 1),
        neg_abs_le (P.β₂ * v 1 * x 1), le_abs_self (P.β₂ * v 1 * x 1)]
    | linarith [neg_abs_le (P.m * x 2), le_abs_self (P.m * x 2),
        neg_abs_le (P.j * (x 0 / (P.k + x 0)) * x 2), le_abs_self (P.j * (x 0 / (P.k + x 0)) * x 2),
        neg_abs_le (P.q * x 2 * x 0), le_abs_self (P.q * x 2 * x 0),
        neg_abs_le ((P.r₁ * x 1 + P.r₂ * x 3) * x 0), le_abs_self ((P.r₁ * x 1 + P.r₂ * x 3) * x 0),
        neg_abs_le (P.α₃ * v 0 * x 2), le_abs_self (P.α₃ * v 0 * x 2),
        neg_abs_le (P.β₃ * v 1 * x 2), le_abs_self (P.β₃ * v 1 * x 2)]
    | linarith [neg_abs_le P.α, le_abs_self P.α, neg_abs_le (P.β * x 3), le_abs_self (P.β * x 3),
        neg_abs_le (P.α₄ * v 0 * x 3), le_abs_self (P.α₄ * v 0 * x 3)]

/-- **Finite drift supremum on bounded subsets of the orthant.** Let `Ω ⊆ ℝ⁴` be bounded and
contained in the closed orthant `ℝ⁴₊ = {x | 0 ≤ x i for every i}`, let `D` be dose bounds, and
let the coefficients `P` have `k > 0` and `s > 0`. Then the values `|F(x, v)|` over `x ∈ Ω` and
doses `v` in the dose box `controlBox D` have a finite upper bound, and each of them is at most
`driftSup P Ω D`.

Source: S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune
response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.3, Proposition 3.3 (the
supremum `N` of the drift in (3.12)). -/
theorem norm_drift_le_driftSup (P : Params) {Ω : Set (E 4)} (D : Fin 2 → ℝ)
    (hΩ : Bornology.IsBounded Ω) (hΩp : ∀ x ∈ Ω, ∀ i, 0 ≤ x i) (hk : 0 < P.k)
    (hs : 0 < P.s) :
    BddAbove ((fun z : E 4 × (Fin 2 → ℝ) => ‖drift P z.1 z.2‖) '' (Ω ×ˢ controlBox D)) ∧
      ∀ x ∈ Ω, ∀ v ∈ controlBox D, ‖drift P x v‖ ≤ driftSup P Ω D := by
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_closedBall (0 : E 4)
  set R := max R₀ 0 with hRdef
  have hR : 0 ≤ R := le_max_right _ _
  have hxR : ∀ x ∈ Ω, ∀ i, 0 ≤ x i ∧ x i ≤ R := fun x hx i => by
    refine ⟨hΩp x hx i, ?_⟩
    have h1 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
    have h2 : ‖x‖ ≤ R₀ := by simpa using hR₀ hx
    rw [Real.norm_eq_abs] at h1
    linarith [le_abs_self (x i), le_max_left R₀ 0]
  have hbound : ∀ x ∈ Ω, ∀ v ∈ controlBox D, ‖drift P x v‖ ≤ 2 * compBound P R D := by
    intro x hx v hv
    have hc := abs_drift_le P hR (hxR x hx) hv hk hs
    have hB : 0 ≤ compBound P R D := (abs_nonneg _).trans (hc 0)
    rw [PiLp.norm_eq_of_L2, Real.sqrt_le_left (by positivity)]
    have hsq : ∀ i, ‖drift P x v i‖ ^ 2 ≤ compBound P R D ^ 2 := fun i => by
      rw [Real.norm_eq_abs, sq_abs]
      exact sq_le_sq' (by linarith [neg_abs_le (drift P x v i), hc i])
        (by linarith [le_abs_self (drift P x v i), hc i])
    rw [Fin.sum_univ_four]
    nlinarith [hsq 0, hsq 1, hsq 2, hsq 3]
  have hbdd : BddAbove ((fun z : E 4 × (Fin 2 → ℝ) => ‖drift P z.1 z.2‖) ''
      (Ω ×ˢ controlBox D)) := by
    refine ⟨2 * compBound P R D, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hbound z.1 hz.1 z.2 hz.2
  exact ⟨hbdd, fun x hx v hv => le_csSup hbdd ⟨(x, v), ⟨hx, hv⟩, rfl⟩⟩

/-- **Conservation of mass** (Roy and Pal, Proposition 3.2). Let `Ω ⊆ ℝⁿ` be bounded and
measurable, `T_f` a final time, `σ` dispersions, `V : ℝ → ℝⁿ → ℝⁿ` a drift field and `f₀` an
initial density. Every weak solution `f` of the no-flux Fokker–Planck problem
(`IsNoFluxWeakSolution Ω T_f σ V f₀ f`) satisfies `∫_Ω f(x, t) dx = ∫_Ω f₀(x) dx` for every
`t ∈ [0, T_f]`.

Source: S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune
response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.3, Proposition 3.2. -/
theorem integral_eq_integral_initial {n : ℕ} {Ω : Set (E n)} (hΩ : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) {Tf : ℝ} {σ : Fin n → ℝ} {V : ℝ → E n → E n} {f₀ : E n → ℝ}
    {f : ℝ → E n → ℝ} (hf : IsNoFluxWeakSolution Ω Tf σ V f₀ f) {t : ℝ} (ht : t ∈ Icc 0 Tf) :
    ∫ x in Ω, f t x = ∫ x in Ω, f₀ x := by
  obtain ⟨-, -, -, Df, -, -, hweak⟩ := hf
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : E n)
  let φ : ContDiffBump (0 : E n) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hin : ∀ x ∈ Ω, x ∈ Metric.ball (0 : E n) (|R| + 1) := fun x hx => by
    have := hR hx
    simp only [Metric.mem_ball] at this ⊢
    linarith [le_abs_self R]
  have h1 : ∀ x ∈ Ω, φ x = 1 := fun x hx =>
    φ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hin x hx))
  have hd : ∀ x ∈ Ω, ∀ j, partialDeriv j φ x = 0 := by
    intro x hx j
    have hev : (φ : E n → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (hin x hx)] with y hy
      exact φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp [partialDeriv, hev.fderiv_eq]
  have htest : IsTestFunctionOn univ (φ : E n → ℝ) :=
    ⟨φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
  have key := hweak φ htest t ht
  have hinner : ∀ τ, (∫ x in Ω, ∑ j, (σ j ^ 2 / 2 * Df j τ x - V τ x j * f τ x) *
      partialDeriv j φ x) = 0 := by
    intro τ
    rw [setIntegral_congr_fun hΩm (g := fun _ => (0 : ℝ)) (fun x hx => by simp [hd x hx])]
    simp
  simp only [hinner, integral_zero, sub_zero] at key
  rw [setIntegral_congr_fun hΩm (g := fun x => f t x * φ x) (fun x hx => by simp [h1 x hx]), key]
  exact setIntegral_congr_fun hΩm (fun x hx => by simp [h1 x hx])

/-- **The tracking cost is nonnegative.** For every `Ω ⊆ ℝ⁴`, final time `T_f`, target density
`f*`, density `f` and control `U`, and weights `α ≥ 0`, `ν₁ ≥ 0` and `ν₂ ≥ 0`, the cost
`J(f, U)` (`cost`) is nonnegative.

Source: S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune
response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.2, (3.11). -/
theorem cost_nonneg (Ω : Set (E 4)) (Tf : ℝ) {α ν₁ ν₂ : ℝ} (hα : 0 ≤ α) (hν₁ : 0 ≤ ν₁)
    (hν₂ : 0 ≤ ν₂) (fstar f : ℝ → E 4 → ℝ) (U : ℝ → Fin 2 → ℝ) :
    0 ≤ cost Ω Tf α ν₁ ν₂ fstar f U := by
  unfold cost
  have h1 : 0 ≤ ∫ z in cylinder Tf Ω, (f z.1 z.2 - fstar z.1 z.2) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have h2 : 0 ≤ ∫ t in Ioo 0 Tf, U t 0 ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h3 : 0 ≤ ∫ t in Ioo 0 Tf, U t 1 ^ 2 := integral_nonneg fun _ => sq_nonneg _
  positivity

end Domains.Biology.CancerGenomics.ColonCancerFokkerPlanck
