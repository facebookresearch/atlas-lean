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
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section

/-!
# Steady states of the bistable reaction–diffusion equation with a Robin boundary

On `Ω = (-L, L)` consider the reaction–diffusion equation
`∂ₜp - ∂ₓₓp = f(p)` with the inhomogeneous Robin boundary condition `∂_ν p = -D (p - pᵉˣᵗ)`,
migration rate `D > 0` and exterior proportion `pᵉˣᵗ ∈ (0, 1)`, and its steady states
`-p'' = f(p)`, `p'(L) = -D (p(L) - pᵉˣᵗ)`, `-p'(-L) = -D (p(-L) - pᵉˣᵗ)`, for a bistable
reaction term `f` (L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, arXiv:2209.07165,
Eqs. (1)–(2) and Assumptions 2.1–2.2). Solutions take values in `[0, 1]`, so only the values
of `f` on `[0, 1]` enter; `f` is taken `C¹` on `ℝ`, which every `C¹` function on `[0, 1]`
extends to.

The wanted theorems state the existence thresholds `M_d`, `M_i`, `M_*` for symmetric
decreasing, symmetric increasing and other steady states (Theorems 2.1 and 2.2 of the source),
the absence of steady states monotone on the whole interval (Remark 2.1 (c)), their linearized
stability (Theorem 2.3 and Remark 2.2), and the small-zone result (Corollary 2.1).
-/

namespace WantedExt.Biology.BistableRobinSteadyStatesWanted

open Set Filter Real
open scoped ENNReal

/-- **Bistable reaction term** (Assumption 2.1). `f` is `C¹`, `f(0) = f(θ) = f(1) = 0` for some
`θ ∈ (0, 1)`, `f < 0` on `(0, θ)`, `f > 0` on `(θ, 1)`, and `∫₀¹ f > 0`.

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Assumption 2.1. -/
structure IsBistable (f : ℝ → ℝ) (θ : ℝ) : Prop where
  contDiff : ContDiff ℝ 1 f
  mem_θ : θ ∈ Ioo (0 : ℝ) 1
  apply_zero : f 0 = 0
  apply_θ : f θ = 0
  apply_one : f 1 = 0
  neg : ∀ q ∈ Ioo 0 θ, f q < 0
  pos : ∀ q ∈ Ioo θ 1, 0 < f q
  integral_pos : 0 < ∫ s in (0 : ℝ)..1, f s

/-- **Bistable reaction term with two inflection regimes** (Assumptions 2.1 and 2.2). `f` is
bistable with middle zero `θ`, and there are `α₁ ∈ (0, θ)` and `α₂ ∈ (θ, 1)` with
`f'(α₁) = f'(α₂) = 0`, `f' < 0` on `[0, α₁) ∪ (α₂, 1]`, `f' > 0` on `(α₁, α₂)`, `f` convex on
`(0, α₁)` and concave on `(α₂, 1)`.

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Assumptions 2.1 and 2.2. -/
structure IsConvexBistable (f : ℝ → ℝ) (θ α₁ α₂ : ℝ) : Prop extends IsBistable f θ where
  mem_α₁ : α₁ ∈ Ioo 0 θ
  mem_α₂ : α₂ ∈ Ioo θ 1
  deriv_α₁ : deriv f α₁ = 0
  deriv_α₂ : deriv f α₂ = 0
  deriv_neg : ∀ q ∈ Ico 0 α₁ ∪ Ioc α₂ 1, deriv f q < 0
  deriv_pos : ∀ q ∈ Ioo α₁ α₂, 0 < deriv f q
  convexOn : ConvexOn ℝ (Ioo 0 α₁) f
  concaveOn : ConcaveOn ℝ (Ioo α₂ 1) f

/-- **Steady state of the Robin problem** (Eq. (2)). `p` is `C²`, takes values in `[0, 1]` on
`[-L, L]`, solves `-p'' = f(p)` on `(-L, L)`, and satisfies `p'(L) = -D (p(L) - pᵉˣᵗ)` and
`-p'(-L) = -D (p(-L) - pᵉˣᵗ)`. Only the values of `p` on `[-L, L]` matter; `p` is taken `C²` on
`ℝ`, which every `C²` function on `[-L, L]` extends to.

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Eq. (2). -/
def IsSteadyState (f : ℝ → ℝ) (L D pext : ℝ) (p : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 p ∧ (∀ x ∈ Icc (-L) L, p x ∈ Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Ioo (-L) L, -deriv (deriv p) x = f (p x)) ∧
    deriv p L = -D * (p L - pext) ∧ -deriv p (-L) = -D * (p (-L) - pext)

/-- **Symmetric decreasing steady state** ((SD), Definition 2.1). A steady state that is even on
`[-L, L]` and non-increasing on `[0, L]`.

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Definition 2.1. -/
def IsSymmDecreasing (f : ℝ → ℝ) (L D pext : ℝ) (p : ℝ → ℝ) : Prop :=
  IsSteadyState f L D pext p ∧ (∀ x ∈ Icc (-L) L, p (-x) = p x) ∧ AntitoneOn p (Icc 0 L)

/-- **Symmetric increasing steady state** ((SI), Definition 2.1). A steady state that is even on
`[-L, L]` and non-decreasing on `[0, L]`.

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Definition 2.1. -/
def IsSymmIncreasing (f : ℝ → ℝ) (L D pext : ℝ) (p : ℝ → ℝ) : Prop :=
  IsSteadyState f L D pext p ∧ (∀ x ∈ Icc (-L) L, p (-x) = p x) ∧ MonotoneOn p (Icc 0 L)

/-- **Steady state that is not symmetric-monotone.** A steady state that is neither (SD) nor
(SI).

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Definition 2.1 and Theorem 2.2. -/
def IsNotSymmMonotone (f : ℝ → ℝ) (L D pext : ℝ) (p : ℝ → ℝ) : Prop :=
  IsSteadyState f L D pext p ∧ ¬ IsSymmDecreasing f L D pext p ∧ ¬ IsSymmIncreasing f L D pext p

/-- **Threshold `M_d(pᵉˣᵗ, D)`.** The infimum in `[0, ∞]` of the half-lengths `L > 0` for which
an (SD) steady state exists (`∞` if there is none).

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Theorem 2.1, Eq. (7). -/
noncomputable def thresholdSD (f : ℝ → ℝ) (pext D : ℝ) : ℝ≥0∞ :=
  ⨅ (L : ℝ) (_ : 0 < L) (_ : ∃ p, IsSymmDecreasing f L D pext p), ENNReal.ofReal L

/-- **Threshold `M_i(pᵉˣᵗ, D)`.** The infimum in `[0, ∞]` of the half-lengths `L > 0` for which
an (SI) steady state exists (`∞` if there is none).

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Theorem 2.1, Eq. (7). -/
noncomputable def thresholdSI (f : ℝ → ℝ) (pext D : ℝ) : ℝ≥0∞ :=
  ⨅ (L : ℝ) (_ : 0 < L) (_ : ∃ p, IsSymmIncreasing f L D pext p), ENNReal.ofReal L

/-- **Threshold `M_*(pᵉˣᵗ, D)`.** The infimum in `[0, ∞]` of the half-lengths `L > 0` for which a
steady state that is neither (SD) nor (SI) exists (`∞` if there is none).

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Theorem 2.2, Eq. (8). -/
noncomputable def thresholdNotSM (f : ℝ → ℝ) (pext D : ℝ) : ℝ≥0∞ :=
  ⨅ (L : ℝ) (_ : 0 < L) (_ : ∃ p, IsNotSymmMonotone f L D pext p), ENNReal.ofReal L

/-- **Classical solution of the Robin problem** (Eq. (1)) on `[0, ∞) × [-L, L]`. `u` is continuous
on `[0, ∞) × [-L, L]` with values in `[0, 1]` there; for every `t > 0`, `x ↦ u t x` is `C²`,
`∂ₜu(t, x) = ∂ₓₓu(t, x) + f(u(t, x))` for `x ∈ (-L, L)`, and
`∂ₓu(t, L) = -D (u(t, L) - pᵉˣᵗ)`, `-∂ₓu(t, -L) = -D (u(t, -L) - pᵉˣᵗ)`. The initial datum is
`u 0` on `[-L, L]`.

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Eq. (1) and Remark 2.1 (a). -/
def IsSolution (f : ℝ → ℝ) (L D pext : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ Icc (-L) L) ∧
    (∀ t ≥ 0, ∀ x ∈ Icc (-L) L, u t x ∈ Icc (0 : ℝ) 1) ∧
    (∀ t > 0, ContDiff ℝ 2 (u t)) ∧
    (∀ t > 0, ∀ x ∈ Ioo (-L) L,
      HasDerivAt (fun s => u s x) (deriv (deriv (u t)) x + f (u t x)) t) ∧
    ∀ t > 0, deriv (u t) L = -D * (u t L - pext) ∧ -deriv (u t) (-L) = -D * (u t (-L) - pext)

/-- **Lyapunov stability in the supremum norm** (Definition 2.2). For every `ε > 0` there is
`δ > 0` such that every continuous initial datum `p₀` with values in `[0, 1]` and
`‖p₀ - p‖_∞ < δ` on `[-L, L]` has a solution of the Robin problem, and every such solution `u`
satisfies `‖u(t, ·) - p‖_∞ < ε` on `[-L, L]` for every `t > 0`.

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Definition 2.2. -/
def IsStable (f : ℝ → ℝ) (L D pext : ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ p₀ : ℝ → ℝ, ContinuousOn p₀ (Icc (-L) L) →
    (∀ x ∈ Icc (-L) L, p₀ x ∈ Icc (0 : ℝ) 1 ∧ |p₀ x - p x| < δ) →
      (∃ u, IsSolution f L D pext u ∧ ∀ x ∈ Icc (-L) L, u 0 x = p₀ x) ∧
      ∀ u, IsSolution f L D pext u → (∀ x ∈ Icc (-L) L, u 0 x = p₀ x) →
        ∀ t > 0, ∀ x ∈ Icc (-L) L, |u t x - p x| < ε

/-- **Asymptotic stability in the supremum norm** (Definition 2.2). `p` is stable, and there is
`δ > 0` such that every solution `u` of the Robin problem with `‖u(0, ·) - p‖_∞ < δ` on `[-L, L]`
converges to `p` uniformly on `[-L, L]` as `t → ∞`.

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Definition 2.2. -/
def IsAsymptoticallyStable (f : ℝ → ℝ) (L D pext : ℝ) (p : ℝ → ℝ) : Prop :=
  IsStable f L D pext p ∧ ∃ δ > 0, ∀ u, IsSolution f L D pext u →
    (∀ x ∈ Icc (-L) L, |u 0 x - p x| < δ) → TendstoUniformlyOn u p atTop (Icc (-L) L)

/-- **Existence thresholds of steady states** (Theorems 2.1 and 2.2). Let `f` satisfy
Assumptions 2.1 and 2.2, `pᵉˣᵗ ∈ (0, 1)`, `D > 0` and `L > 0`. Then an (SD) steady state exists
iff `L ≥ M_d(pᵉˣᵗ, D)`, an (SI) steady state exists iff `L ≥ M_i(pᵉˣᵗ, D)`, and a steady state
that is neither exists iff `L ≥ M_*(pᵉˣᵗ, D)`. Every (SD) steady state takes values in
`[pᵉˣᵗ, 1]` and every (SI) steady state in `[0, pᵉˣᵗ]` on `[-L, L]`.

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Theorems 2.1 and 2.2. -/
theorem_wanted exists_steadyState_iff {f : ℝ → ℝ} {θ α₁ α₂ : ℝ}
    (hf : IsConvexBistable f θ α₁ α₂) {pext D L : ℝ} (hpext : pext ∈ Ioo (0 : ℝ) 1)
    (hD : 0 < D) (hL : 0 < L) :
    ((∃ p, IsSymmDecreasing f L D pext p) ↔ thresholdSD f pext D ≤ ENNReal.ofReal L) ∧
    ((∃ p, IsSymmIncreasing f L D pext p) ↔ thresholdSI f pext D ≤ ENNReal.ofReal L) ∧
    ((∃ p, IsNotSymmMonotone f L D pext p) ↔ thresholdNotSM f pext D ≤ ENNReal.ofReal L) ∧
    (∀ p, IsSymmDecreasing f L D pext p → ∀ x ∈ Icc (-L) L, p x ∈ Icc pext 1) ∧
    ∀ p, IsSymmIncreasing f L D pext p → ∀ x ∈ Icc (-L) L, p x ∈ Icc 0 pext

/-- **Thresholds for a mostly wild exterior** (Theorem 2.1 (a)). Under Assumptions 2.1 and 2.2,
if `0 < pᵉˣᵗ < θ` and `D > 0`, then `M_i(pᵉˣᵗ, D) = 0` and `0 < M_d(pᵉˣᵗ, D) < ∞`; if moreover
`pᵉˣᵗ ≤ α₁`, then for every `L > 0` any two (SI) steady states agree on `[-L, L]`.

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Theorem 2.1 (a). -/
theorem_wanted thresholds_of_lt_θ {f : ℝ → ℝ} {θ α₁ α₂ : ℝ} (hf : IsConvexBistable f θ α₁ α₂)
    {pext D : ℝ} (hpext : 0 < pext) (hpθ : pext < θ) (hD : 0 < D) :
    thresholdSI f pext D = 0 ∧ 0 < thresholdSD f pext D ∧ thresholdSD f pext D < ⊤ ∧
    (pext ≤ α₁ → ∀ L > 0, ∀ p q, IsSymmIncreasing f L D pext p →
      IsSymmIncreasing f L D pext q → EqOn p q (Icc (-L) L))

/-- **Thresholds for a mostly treated exterior** (Theorems 2.1 (b) and 2.2). Under Assumptions
2.1 and 2.2, let `θ < pᵉˣᵗ < 1` and let `β ∈ (θ, 1)` satisfy `∫₀^β f = 0`. Then
`M_d(pᵉˣᵗ, D) = 0` for every `D > 0`; if `pᵉˣᵗ ≥ α₂`, any two (SD) steady states agree on
`[-L, L]`; if `pᵉˣᵗ ≤ β`, then `0 < M_i(pᵉˣᵗ, D) < ∞` for every `D > 0`; and if `pᵉˣᵗ > β`,
there is `D_* > 0` such that `0 < M_i(pᵉˣᵗ, D) < M_*(pᵉˣᵗ, D) < ∞` for `0 < D < D_*` and
`M_i(pᵉˣᵗ, D) = M_*(pᵉˣᵗ, D) = ∞` for `D ≥ D_*`.

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Theorem 2.1 (b) and Theorem 2.2. -/
theorem_wanted thresholds_of_θ_lt {f : ℝ → ℝ} {θ α₁ α₂ : ℝ} (hf : IsConvexBistable f θ α₁ α₂)
    {β : ℝ} (hβ : β ∈ Ioo θ 1) (hFβ : ∫ s in (0 : ℝ)..β, f s = 0) {pext : ℝ} (hθp : θ < pext)
    (hp1 : pext < 1) :
    (∀ D > 0, thresholdSD f pext D = 0) ∧
    (α₂ ≤ pext → ∀ D > 0, ∀ L > 0, ∀ p q, IsSymmDecreasing f L D pext p →
      IsSymmDecreasing f L D pext q → EqOn p q (Icc (-L) L)) ∧
    (pext ≤ β → ∀ D > 0, 0 < thresholdSI f pext D ∧ thresholdSI f pext D < ⊤) ∧
    (β < pext → ∃ Dstar > 0,
      (∀ D ∈ Ioo 0 Dstar, 0 < thresholdSI f pext D ∧
        thresholdSI f pext D < thresholdNotSM f pext D ∧ thresholdNotSM f pext D < ⊤) ∧
      ∀ D ≥ Dstar, thresholdSI f pext D = ⊤ ∧ thresholdNotSM f pext D = ⊤)

/-- **Thresholds at `pᵉˣᵗ = θ`** (Theorem 2.1 (c)). Under Assumptions 2.1 and 2.2, for `D > 0`,
`M_d(θ, D) = M_i(θ, D) = 0`, and the constant `θ` is a steady state for every `L > 0`.

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Theorem 2.1 (c). -/
theorem_wanted thresholds_θ {f : ℝ → ℝ} {θ α₁ α₂ : ℝ} (hf : IsConvexBistable f θ α₁ α₂) {D : ℝ}
    (hD : 0 < D) :
    thresholdSD f θ D = 0 ∧ thresholdSI f θ D = 0 ∧
    ∀ L > 0, IsSteadyState f L D θ (fun _ => θ)

/-- **Threshold for other steady states** (Theorem 2.2). Under Assumptions 2.1 and 2.2, let
`β ∈ (θ, 1)` satisfy `∫₀^β f = 0`, `0 < pᵉˣᵗ ≤ β` and `D > 0`. Then
`M_i(pᵉˣᵗ, D) + M_d(pᵉˣᵗ, D) < M_*(pᵉˣᵗ, D) < ∞`, and `M_i(pᵉˣᵗ, D) + M_d(pᵉˣᵗ, D) > 0` when
`pᵉˣᵗ ≠ θ`. The source states `0 < M_i + M_d` for all `pᵉˣᵗ ≤ β`; at `pᵉˣᵗ = θ` that contradicts
`M_d(θ, D) = M_i(θ, D) = 0` of its Theorem 2.1 (c), so it is stated for `pᵉˣᵗ ≠ θ`.

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Theorem 2.2, Eq. (9). -/
theorem_wanted thresholdNotSM_of_le_β {f : ℝ → ℝ} {θ α₁ α₂ : ℝ}
    (hf : IsConvexBistable f θ α₁ α₂) {β : ℝ} (hβ : β ∈ Ioo θ 1)
    (hFβ : ∫ s in (0 : ℝ)..β, f s = 0) {pext D : ℝ} (hpext : 0 < pext) (hpβ : pext ≤ β)
    (hD : 0 < D) :
    thresholdSI f pext D + thresholdSD f pext D < thresholdNotSM f pext D ∧
    thresholdNotSM f pext D < ⊤ ∧
    (pext ≠ θ → 0 < thresholdSI f pext D + thresholdSD f pext D)

/-- **No steady state is monotone on the whole interval** (Remark 2.1 (c)). For a bistable `f`,
`pᵉˣᵗ ∈ (0, 1)`, `D > 0` and `L > 0`, a steady state that is monotone on `[-L, L]` exists only if
`pᵉˣᵗ = θ`.

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Remark 2.1 (c). -/
theorem_wanted eq_θ_of_monotoneOn {f : ℝ → ℝ} {θ : ℝ} (hf : IsBistable f θ) {pext D L : ℝ}
    (hpext : pext ∈ Ioo (0 : ℝ) 1) (hD : 0 < D) (hL : 0 < L) {p : ℝ → ℝ}
    (hp : IsSteadyState f L D pext p)
    (hmono : MonotoneOn p (Icc (-L) L) ∨ AntitoneOn p (Icc (-L) L)) :
    pext = θ

/-- **Linearized stability of steady states** (Theorem 2.3 and Remark 2.2). Under Assumptions 2.1
and 2.2, let `L, D > 0` and `pᵉˣᵗ ∈ (0, 1)`. The smallest positive root `λ₁` of
`√λ tan(L √λ) = D` lies in `(0, π² / (4L²))`, and for every steady state `p`: if
`f'(p(x)) > λ₁` for all `x ∈ (-L, L)`, then `p` is unstable; if `f'(p(x)) < λ₁` for all
`x ∈ (-L, L)`, then `p` is asymptotically stable; in particular `p` is asymptotically stable if
its values on `[-L, L]` lie in `[0, α₁]` or all lie in `[α₂, 1]`.

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Theorem 2.3 and Remark 2.2. -/
theorem_wanted steadyState_stability {f : ℝ → ℝ} {θ α₁ α₂ : ℝ}
    (hf : IsConvexBistable f θ α₁ α₂) {pext D L : ℝ} (hpext : pext ∈ Ioo (0 : ℝ) 1)
    (hD : 0 < D) (hL : 0 < L) :
    ∃ lam₁ ∈ Ioo 0 (π ^ 2 / (4 * L ^ 2)), √lam₁ * tan (L * √lam₁) = D ∧
      (∀ μ > 0, √μ * tan (L * √μ) = D → lam₁ ≤ μ) ∧
      ∀ p, IsSteadyState f L D pext p →
        ((∀ x ∈ Ioo (-L) L, lam₁ < deriv f (p x)) → ¬ IsStable f L D pext p) ∧
        ((∀ x ∈ Ioo (-L) L, deriv f (p x) < lam₁) → IsAsymptoticallyStable f L D pext p) ∧
        ((∀ x ∈ Icc (-L) L, p x ∈ Icc 0 α₁) ∨ (∀ x ∈ Icc (-L) L, p x ∈ Icc α₂ 1) →
          IsAsymptoticallyStable f L D pext p)

/-- **Small zones with a mostly wild exterior** (Corollary 2.1, first case). Under Assumptions 2.1
and 2.2, if `0 < pᵉˣᵗ ≤ α₁`, then for every `D > 0` and `L > 0` there is an (SI) steady state,
unique on `[-L, L]` among (SI) steady states and asymptotically stable; if moreover
`L < M_d(pᵉˣᵗ, D)`, it is the unique steady state on `[-L, L]`.

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Corollary 2.1. -/
theorem_wanted existsUnique_symmIncreasing_of_le_α₁ {f : ℝ → ℝ} {θ α₁ α₂ : ℝ}
    (hf : IsConvexBistable f θ α₁ α₂) {pext D L : ℝ} (hpext : 0 < pext) (hpα : pext ≤ α₁)
    (hD : 0 < D) (hL : 0 < L) :
    ∃ p, IsSymmIncreasing f L D pext p ∧ IsAsymptoticallyStable f L D pext p ∧
      (∀ q, IsSymmIncreasing f L D pext q → EqOn q p (Icc (-L) L)) ∧
      (ENNReal.ofReal L < thresholdSD f pext D →
        ∀ q, IsSteadyState f L D pext q → EqOn q p (Icc (-L) L))

/-- **Small zones with a mostly treated exterior** (Corollary 2.1, second case). Under Assumptions
2.1 and 2.2, if `α₂ ≤ pᵉˣᵗ < 1`, then for every `D > 0` and `L > 0` there is an (SD) steady
state, unique on `[-L, L]` among (SD) steady states and asymptotically stable; if moreover
`L < M_i(pᵉˣᵗ, D)`, it is the unique steady state on `[-L, L]`.

Source: L. Almeida, P.-A. Bliman, N. Nguyen and N. Vauchelet, *Steady-state solutions for a
reaction-diffusion equation with Robin boundary conditions: application to the control of dengue
vectors*, arXiv:2209.07165 (2022), Corollary 2.1. -/
theorem_wanted existsUnique_symmDecreasing_of_α₂_le {f : ℝ → ℝ} {θ α₁ α₂ : ℝ}
    (hf : IsConvexBistable f θ α₁ α₂) {pext D L : ℝ} (hαp : α₂ ≤ pext) (hp1 : pext < 1)
    (hD : 0 < D) (hL : 0 < L) :
    ∃ p, IsSymmDecreasing f L D pext p ∧ IsAsymptoticallyStable f L D pext p ∧
      (∀ q, IsSymmDecreasing f L D pext q → EqOn q p (Icc (-L) L)) ∧
      (ENNReal.ofReal L < thresholdSI f pext D →
        ∀ q, IsSteadyState f L D pext q → EqOn q p (Icc (-L) L))

end WantedExt.Biology.BistableRobinSteadyStatesWanted
