/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import MathlibExt.Analysis.PDE.CylinderSobolev

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Early tumour states in a Cahn–Hilliard–reaction–diffusion model

On a bounded open set `Ω ⊆ ℝⁿ` the tumour phase field `φ`, the chemical potential `μ` and the
nutrient `σ` solve, on `Q_T = (0, T) × Ω` with homogeneous Neumann conditions,

* `∂ₜφ - Δμ = P(φ) (σ + χ (1 - φ) - μ) - c h(φ)`,
* `μ = -Δφ + F'(φ) - χ σ`,
* `∂ₜσ - Δσ + χ Δφ = -P(φ) (σ + χ (1 - φ) - μ) + (1 - σ)`,

with `φ(0) = φ₀`, `σ(0) = σ₀`. The inverse problem recovers `(φ₀, σ₀)` from `(φ(T), σ(T))`.

This module states the hypotheses A1–A6 of the source, weak and strong solutions, the
admissible initial data, the Tikhonov functional, and the linearised and adjoint systems.

## Encoding

* Functions on `Q_T` are curried, `u : ℝ → E n → ℝ` (time first). `Lᵖ(0, T; X)` membership is
  `MemLp` of the uncurried function on `(0, T) × Ω` together with slice-wise weak derivatives
  for almost every `t`; every weak-derivative witness is required to be in `L²`.
* Weak forms are integrated in time against `θ ∈ C_c^∞(0, T)` and tested with every
  `ζ ∈ H¹(Ω)` (or every `w` in the Neumann space `W`), so the Neumann
  conditions enter through the choice of test functions. The time derivative enters only through
  these time-integrated forms.
* Continuity in time with values in `L²(Ω)` is imposed on the pointwise representative, so
  `u T` is the final state and `u 0` the initial one.

## References

* A. Agosti, E. Beretta, C. Cavaterra, M. Fornoni and E. Rocca, *Identifying early tumour states
  in a Cahn–Hilliard–reaction–diffusion model*, arXiv:2409.15925 (2024), §3 (hypotheses A1–A8,
  Theorem 3.2), §4 (hypotheses B1–B4, Theorems 4.1 and 4.4), §5 (problem (MP), hypotheses
  C1–C4, systems (5.2)–(5.6) and (5.31)–(5.35), Theorems 5.2, 5.4, 5.5, 5.6 and 5.8).
  Published version: Math. Models Methods Appl. Sci. 35 (2025) 2329–2394.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStates

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal
open Laplacian
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH1On)
open MathlibExt.Analysis.PDE

variable {n : ℕ}

/-! ### Spatial notions -/

/-- **`C²` boundary through a defining function.** `Ω ⊆ ℝⁿ` has a boundary of class `C²` when
`Ω = {x | ρ x < 0}` for some `ρ ∈ C²(ℝⁿ)` whose derivative does not vanish where `ρ = 0`.
Convention: the source's "boundary of class `C²`" (hypothesis A1 of Agosti et al.,
arXiv:2409.15925, §3) is encoded by such a global defining function.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, §3, hypothesis A1. -/
def HasC2Boundary (Ω : Set (E n)) : Prop :=
  ∃ ρ : E n → ℝ, ContDiff ℝ 2 ρ ∧ Ω = {x | ρ x < 0} ∧ ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0

/-- **Weak derivative in `L²` on a set.** For a multi-index `m`, `g` is the weak derivative
`D^m u` of `u` on `Ω` in `L²` when `u, g ∈ L²(Ω)` and `g` is a weak derivative `D^m u` on `Ω` in
the sense of `CylinderSobolev.IsWeakDerivOn`: `u` and `g` are locally integrable on `Ω` and
`∫_Ω u D^m ψ = (-1)^{|m|} ∫_Ω g ψ` for every `ψ ∈ C_c^∞(Ω)`.

Source: J. K. Hunter, *Notes on Partial Differential Equations*, UC Davis, Chapter 3,
Definition 3.1. -/
def IsL2WeakDerivOn (Ω : Set (E n)) (m : Fin n → ℕ) (u g : E n → ℝ) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧ MemLp g 2 (volume.restrict Ω) ∧
    CylinderSobolev.IsWeakDerivOn Ω m u g

/-- **Weak gradient in `L²`.** `Du` is a weak gradient of `u` on `Ω` when `u ∈ L²(Ω)` and, for
every `i`, `Du i ∈ L²(Ω)` is the weak partial derivative `∂ᵢu` on `Ω`
(`IsWeakPartialDerivOn Ω i u (Du i)`).

Source: J. K. Hunter, *Notes on Partial Differential Equations*, UC Davis, Chapter 3,
Definitions 3.1 and 3.23. -/
def IsWeakGradient (Ω : Set (E n)) (u : E n → ℝ) (Du : Fin n → E n → ℝ) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧
    ∀ i, MemLp (Du i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i u (Du i)

/-- **Weak Laplacian in `L²`.** `L` is the weak Laplacian of `u` on `Ω` when `u, L ∈ L²(Ω)` and
`∫_Ω u Δψ = ∫_Ω L ψ` for every `ψ ∈ C_c^∞(Ω)`, where `Δ` is Mathlib's Laplacian
(`InnerProductSpace.instLaplacian`). Unlike `CylinderSobolev.IsWeakLaplacianOn`, it applies
Mathlib's `Δ` to the test function and asks for `L²` membership rather than local
integrability.

Source: J. K. Hunter, *Notes on Partial Differential Equations*, UC Davis, Chapter 3,
Definition 3.1 (summed over the multi-indices `2 eᵢ`). -/
def IsL2WeakLaplacian (Ω : Set (E n)) (u L : E n → ℝ) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧ MemLp L 2 (volume.restrict Ω) ∧
    ∀ ψ : E n → ℝ, IsTestFunctionOn Ω ψ →
      ∫ x in Ω, u x * Δ ψ x = ∫ x in Ω, L x * ψ x

/-- **Neumann space `W`.** The source's `W = {u ∈ H²(Ω) | ∂ₙu = 0 on ∂Ω}`, with weak gradient
`Du` and weak Laplacian `Lu`, encoded as `u ∈ H²(Ω)` (`CylinderSobolev.MemSobolevOn 2 2`) with
the zero normal derivative in Green's form,
`∫_Ω (Lu v + Du · Dv) = 0` for every `v ∈ H¹(Ω)` with weak gradient `Dv`.
Unlike `MathlibExt.Analysis.PDE.NeumannCylinder.MemNeumannH2` (cylinder setting), this takes
explicit `H²` witnesses `Du`, `Lu` and is applied slice-wise in time (`IsL2W`).

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, §3 (the space `W`). -/
def MemNeumannH2 (Ω : Set (E n)) (u : E n → ℝ) (Du : Fin n → E n → ℝ) (Lu : E n → ℝ) :
    Prop :=
  CylinderSobolev.MemSobolevOn 2 2 Ω u ∧ IsWeakGradient Ω u Du ∧ IsL2WeakLaplacian Ω u Lu ∧
    ∀ v : E n → ℝ, ∀ Dv : Fin n → E n → ℝ, IsWeakGradient Ω v Dv →
      ∫ x in Ω, (Lu x * v x + ∑ i, Du i x * Dv i x) = 0

/-! ### Space-time notions -/

/-- **Test function in time.** `θ ∈ C_c^∞(0, T)`: smooth, compactly supported, with support in
the open interval `(0, T)`.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925,
§3 (time-integrated weak forms). -/
def IsTimeTest (T : ℝ) (θ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo 0 T

/-- **`L²(Q_T)`.** The function `(t, x) ↦ u t x` is in `L²` on `Q_T = (0, T) × Ω` for the product
Lebesgue measure.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, §3 (notation `Q_T`). -/
def MemL2Q (Ω : Set (E n)) (T : ℝ) (u : ℝ → E n → ℝ) : Prop :=
  MemLp (fun p : ℝ × E n => u p.1 p.2) 2 (volume.restrict (Ioo 0 T ×ˢ Ω))

/-- **`L²(0, T; Hᵏ(Ω))`.** For every multi-index `m` with `|m| ≤ k` there is `g ∈ L²(Q_T)`
with `g t = D^m (u t)` weakly on `Ω` (`IsL2WeakDerivOn`) for almost every `t ∈ (0, T)`.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925,
Theorem 3.2 (the space `L²(0, T; H³(Ω))`). -/
def MemL2Hk (Ω : Set (E n)) (T : ℝ) (k : ℕ) (u : ℝ → E n → ℝ) : Prop :=
  ∀ m : Fin n → ℕ, ∑ i, m i ≤ k → ∃ g : ℝ → E n → ℝ, MemL2Q Ω T g ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), IsL2WeakDerivOn Ω m (u t) (g t)

/-- **`L²(0, T; H¹(Ω))` with a named gradient.** `u` and every component `Du i` are in `L²(Q_T)`,
and `Du · t` is a weak gradient of `u t` on `Ω` for almost every `t ∈ (0, T)`.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925,
Theorem 3.2 (the space `L²(0, T; V)`). -/
def IsL2H1 (Ω : Set (E n)) (T : ℝ) (u : ℝ → E n → ℝ) (Du : Fin n → ℝ → E n → ℝ) : Prop :=
  MemL2Q Ω T u ∧ (∀ i, MemL2Q Ω T (Du i)) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), IsWeakGradient Ω (u t) (fun i => Du i t)

/-- **`L²(0, T; W)` with named gradient and Laplacian.** `u`, `Du i` and `Lu` are in `L²(Q_T)`,
`u ∈ L²(0, T; H²(Ω))`, and for almost every `t ∈ (0, T)` the slice `u t` lies in the Neumann
space `W` with gradient `Du · t` and Laplacian `Lu t` (`MemNeumannH2`).

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925,
Theorem 5.4 (the space `L²(0, T; W)`). -/
def IsL2W (Ω : Set (E n)) (T : ℝ) (u : ℝ → E n → ℝ) (Du : Fin n → ℝ → E n → ℝ)
    (Lu : ℝ → E n → ℝ) : Prop :=
  MemL2Q Ω T u ∧ (∀ i, MemL2Q Ω T (Du i)) ∧ MemL2Q Ω T Lu ∧ MemL2Hk Ω T 2 u ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), MemNeumannH2 Ω (u t) (fun i => Du i t) (Lu t)

/-- **Continuity in `L²(Ω)` on `[0, T]`.** Every slice `u t`, `t ∈ [0, T]`, is in `L²(Ω)`, and
`‖u s - u t‖_{L²(Ω)} → 0` as `s → t` within `[0, T]`: `u ∈ C⁰([0, T]; L²(Ω))` for the
pointwise representative.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925,
Theorem 3.2 (the space `C⁰([0, T]; H)`). -/
def IsL2Continuous (Ω : Set (E n)) (T : ℝ) (u : ℝ → E n → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, MemLp (u t) 2 (volume.restrict Ω) ∧
    Tendsto (fun s => eLpNorm (u s - u t) 2 (volume.restrict Ω)) (𝓝[Icc 0 T] t) (𝓝 0)

/-- **Weak time derivative in `L²(Q_T)`.** There is `g ∈ L²(Q_T)`
with `∫₀ᵀ θ'(t) ∫_Ω u ζ dt = -∫₀ᵀ θ(t) ∫_Ω g ζ dt` for all `θ ∈ C_c^∞(0, T)` and
`ζ ∈ C_c^∞(Ω)`.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925,
Theorem 4.1 (the space `H¹(0, T; H)`). -/
def HasL2TimeDeriv (Ω : Set (E n)) (T : ℝ) (u : ℝ → E n → ℝ) : Prop :=
  ∃ g : ℝ → E n → ℝ, MemL2Q Ω T g ∧
    ∀ θ : ℝ → ℝ, IsTimeTest T θ → ∀ ζ : E n → ℝ, IsTestFunctionOn Ω ζ →
      ∫ t in Ioo 0 T, deriv θ t * ∫ x in Ω, u t x * ζ x =
        -∫ t in Ioo 0 T, θ t * ∫ x in Ω, g t x * ζ x

/-! ### Model data and hypotheses -/

/-- **Model data.** Dimension-`n` data of the Cahn–Hilliard–reaction–diffusion model: domain `Ω`,
final time `T`, chemotaxis coefficient `χ`, potential `F`, proliferation function `P`, the
treatment profile `h` and the treatment intensity `c` on `(0, T) × Ω`.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, (1.1)–(1.5). -/
structure Data (n : ℕ) where
  /-- The domain `Ω ⊆ ℝⁿ`. -/
  Ω : Set (E n)
  /-- The final time `T`. -/
  T : ℝ
  /-- The chemotaxis coefficient `χ`. -/
  χ : ℝ
  /-- The double-well potential `F`. -/
  F : ℝ → ℝ
  /-- The proliferation function `P`. -/
  P : ℝ → ℝ
  /-- The treatment profile `h`. -/
  h : ℝ → ℝ
  /-- The treatment intensity `c(t, x)` (time first). -/
  c : ℝ → E n → ℝ

/-- **Hypothesis A4 with exponent `s`.** `F = F₀ + F₁` with `F₀, F₁ ∈ C²(ℝ)`, and there are
`c₀, c₀' > 0` and `l ≥ 0` with `c₀' (1 + |y|^{s-2}) ≤ F₀''(y) ≤ c₀ (1 + |y|^{s-2})` and
`|F₁''(y)| ≤ l` for every `y`. Powers are real powers (`|y|^0 = 1`).

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, §3, hypothesis A4. -/
def SplitConvexA4 (F : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ F₀ F₁ : ℝ → ℝ, ContDiff ℝ 2 F₀ ∧ ContDiff ℝ 2 F₁ ∧ F = F₀ + F₁ ∧
    ∃ c₀ c₀' l : ℝ, 0 < c₀ ∧ 0 < c₀' ∧ 0 ≤ l ∧ ∀ y : ℝ,
      c₀' * (1 + |y| ^ (s - 2)) ≤ deriv (deriv F₀) y ∧
        deriv (deriv F₀) y ≤ c₀ * (1 + |y| ^ (s - 2)) ∧ |deriv (deriv F₁) y| ≤ l

/-- **Hypothesis A5 with exponent `q`.** There is `c₅ > 0` with
`0 ≤ P(y) ≤ c₅ (1 + |y|^q)` for every `y` (real power).

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, §3, hypothesis A5. -/
def GrowthA5 (P : ℝ → ℝ) (q : ℝ) : Prop :=
  ∃ c₅ : ℝ, 0 < c₅ ∧ ∀ y : ℝ, 0 ≤ P y ∧ P y ≤ c₅ * (1 + |y| ^ q)

/-- **`W^{2,∞}(ℝ)`.** `f ∈ C¹(ℝ)`, `f` and `f'` are bounded, and `f'` is Lipschitz.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, §5, hypothesis C4. -/
def IsW2Infty (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ (∃ M, ∀ y, |f y| ≤ M) ∧ (∃ M, ∀ y, |deriv f y| ≤ M) ∧
    ∃ K, LipschitzWith K (deriv f)

/-- **Standing hypotheses A1–A6.** A1: `n ∈ {2, 3}`, `T > 0`, `χ ≥ 0`, and `Ω` is open, bounded
and has a `C²` boundary. A2: `F ∈ C²(ℝ)` and `F(y) ≥ c₁ y² - c₂` with `c₁ > χ²`, `c₂ ≥ 0`.
A3: `|F'(y)| ≤ c₃ F(y) + c₄` with `c₃ > 0`, `c₄ ≥ 0`. A4: `SplitConvexA4 F s` for some
`s ∈ [2, 6)`. A5: `P` is continuous and `GrowthA5 P q` for some `q ∈ [1, 4]`. A6: `h` is
continuous and bounded, and `c ∈ L^∞(Q_T)`.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, §3, hypotheses
A1–A6. -/
structure StandingAssumptions (d : Data n) : Prop where
  dim : n = 2 ∨ n = 3
  T_pos : 0 < d.T
  χ_nonneg : 0 ≤ d.χ
  isOpen : IsOpen d.Ω
  isBounded : Bornology.IsBounded d.Ω
  c2Boundary : HasC2Boundary d.Ω
  F_contDiff : ContDiff ℝ 2 d.F
  F_lower : ∃ c₁ c₂ : ℝ, d.χ ^ 2 < c₁ ∧ 0 ≤ c₂ ∧ ∀ y, c₁ * y ^ 2 - c₂ ≤ d.F y
  F_deriv : ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 ≤ c₄ ∧ ∀ y, |deriv d.F y| ≤ c₃ * d.F y + c₄
  F_split : ∃ s ∈ Ico (2 : ℝ) 6, SplitConvexA4 d.F s
  P_continuous : Continuous d.P
  P_growth : ∃ q ∈ Icc (1 : ℝ) 4, GrowthA5 d.P q
  h_continuous : Continuous d.h
  h_bounded : ∃ M, ∀ y, |d.h y| ≤ M
  c_memLp : MemLp (fun p : ℝ × E n => d.c p.1 p.2) ∞ (volume.restrict (Ioo 0 d.T ×ˢ d.Ω))

/-! ### Solutions -/

/-- **Proliferation term.** `S(φ, σ, μ) = P(φ) (σ + χ (1 - φ) - μ)`, pointwise.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, (1.1) and (1.3). -/
def proliferation (d : Data n) (φ σ μ : ℝ) : ℝ :=
  d.P φ * (σ + d.χ * (1 - φ) - μ)

/-- **Weak solution.** `(φ, μ, σ)` is a weak solution with initial data `(φ₀, σ₀)` when there are
gradients `Dφ, Dμ, Dσ` with:

* `φ, σ ∈ C⁰([0, T]; L²(Ω))` (`IsL2Continuous`), `φ 0 = φ₀` and `σ 0 = σ₀` a.e. in `Ω`;
* `φ, μ, σ ∈ L²(0, T; H¹(Ω))` with these gradients, `φ ∈ L²(0, T; H³(Ω))`, and
  `φ ∈ L^∞(0, T; H¹(Ω))`: an `M` bounds `‖φ t‖_{L²}` and every `‖Dφ i t‖_{L²}` for a.e. `t`;
* for every `θ ∈ C_c^∞(0, T)` and every `ζ ∈ H¹(Ω)` with weak gradient `Dζ`,
  `-∫₀ᵀ θ' (φ, ζ) + ∫₀ᵀ θ (∇μ, ∇ζ) = ∫₀ᵀ θ (S(φ, σ, μ) - c h(φ), ζ)`,
  `∫₀ᵀ θ (μ, ζ) = ∫₀ᵀ θ ((∇φ, ∇ζ) + (F'(φ), ζ) - χ (σ, ζ))`, and
  `-∫₀ᵀ θ' (σ, ζ) + ∫₀ᵀ θ (∇σ - χ ∇φ, ∇ζ) = ∫₀ᵀ θ (-S(φ, σ, μ) + 1 - σ, ζ)`,
  where `(·, ·)` is the `L²(Ω)` product and `S` is `proliferation`.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, Theorem 3.2,
(3.2)–(3.4). -/
def IsWeakSolution (d : Data n) (φ₀ σ₀ : E n → ℝ) (φ μ σ : ℝ → E n → ℝ) : Prop :=
  ∃ Dφ Dμ Dσ : Fin n → ℝ → E n → ℝ,
    IsL2Continuous d.Ω d.T φ ∧ IsL2Continuous d.Ω d.T σ ∧
    φ 0 =ᵐ[volume.restrict d.Ω] φ₀ ∧ σ 0 =ᵐ[volume.restrict d.Ω] σ₀ ∧
    IsL2H1 d.Ω d.T φ Dφ ∧ IsL2H1 d.Ω d.T μ Dμ ∧ IsL2H1 d.Ω d.T σ Dσ ∧
    MemL2Hk d.Ω d.T 3 φ ∧
    (∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Ioo 0 d.T)),
      eLpNorm (φ t) 2 (volume.restrict d.Ω) ≤ ENNReal.ofReal M ∧
        ∀ i, eLpNorm (Dφ i t) 2 (volume.restrict d.Ω) ≤ ENNReal.ofReal M) ∧
    ∀ θ : ℝ → ℝ, IsTimeTest d.T θ → ∀ ζ : E n → ℝ, ∀ Dζ : Fin n → E n → ℝ,
      IsWeakGradient d.Ω ζ Dζ →
        (-∫ t in Ioo 0 d.T, deriv θ t * ∫ x in d.Ω, φ t x * ζ x) +
            ∫ t in Ioo 0 d.T, θ t * ∫ x in d.Ω, ∑ i, Dμ i t x * Dζ i x =
          ∫ t in Ioo 0 d.T, θ t * ∫ x in d.Ω,
            (proliferation d (φ t x) (σ t x) (μ t x) - d.c t x * d.h (φ t x)) * ζ x ∧
        ∫ t in Ioo 0 d.T, θ t * ∫ x in d.Ω, μ t x * ζ x =
          ∫ t in Ioo 0 d.T, θ t * ∫ x in d.Ω,
            ((∑ i, Dφ i t x * Dζ i x) + deriv d.F (φ t x) * ζ x - d.χ * σ t x * ζ x) ∧
        (-∫ t in Ioo 0 d.T, deriv θ t * ∫ x in d.Ω, σ t x * ζ x) +
            ∫ t in Ioo 0 d.T, θ t * ∫ x in d.Ω,
              ∑ i, (Dσ i t x - d.χ * Dφ i t x) * Dζ i x =
          ∫ t in Ioo 0 d.T, θ t * ∫ x in d.Ω,
            (-proliferation d (φ t x) (σ t x) (μ t x) + (1 - σ t x)) * ζ x

/-- **Strong solution.** A weak solution (`IsWeakSolution`) with the higher regularity
`φ ∈ H¹(0, T; L²(Ω)) ∩ L²(0, T; H⁴(Ω))`, `μ ∈ L²(0, T; H²(Ω))` and
`σ ∈ H¹(0, T; L²(Ω)) ∩ L²(0, T; H²(Ω))`.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, Theorem 4.1. -/
def IsStrongSolution (d : Data n) (φ₀ σ₀ : E n → ℝ) (φ μ σ : ℝ → E n → ℝ) : Prop :=
  IsWeakSolution d φ₀ σ₀ φ μ σ ∧ HasL2TimeDeriv d.Ω d.T φ ∧ MemL2Hk d.Ω d.T 4 φ ∧
    MemL2Hk d.Ω d.T 2 μ ∧ HasL2TimeDeriv d.Ω d.T σ ∧ MemL2Hk d.Ω d.T 2 σ

/-! ### The Tikhonov problem -/

/-- **Admissible initial data.** `φ₀ ∈ H¹(Ω)` with weak gradient `Dφ₀`, `σ₀ ∈ L²(Ω)`, and
`0 ≤ φ₀ ≤ 1`, `0 ≤ σ₀ ≤ 1` almost everywhere in `Ω`: the set `U_ad × V_ad`.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, §5, problem (MP). -/
def IsAdmissible (Ω : Set (E n)) (φ₀ : E n → ℝ) (Dφ₀ : Fin n → E n → ℝ) (σ₀ : E n → ℝ) :
    Prop :=
  IsWeakGradient Ω φ₀ Dφ₀ ∧ MemLp σ₀ 2 (volume.restrict Ω) ∧
    (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ φ₀ x ∧ φ₀ x ≤ 1) ∧
    ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ σ₀ x ∧ σ₀ x ≤ 1

/-- **Ginzburg–Landau energy.** `E(φ₀) = ∫_Ω (F(φ₀) + ½ |∇φ₀|²)`, with `∇φ₀` given by the
gradient `Dφ₀`.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, §5, problem (MP). -/
noncomputable def ginzburgLandau (Ω : Set (E n)) (F : ℝ → ℝ) (φ₀ : E n → ℝ)
    (Dφ₀ : Fin n → E n → ℝ) : ℝ :=
  ∫ x in Ω, (F (φ₀ x) + (1 / 2) * ∑ i, Dφ₀ i x ^ 2)

/-- **Tikhonov functional.** For weights `l₁, l₂, a₁, a₂`, measurements `φm, σm`, initial data
`(φ₀, σ₀)` with gradient `Dφ₀` and final states `(φT, σT)`:
`(l₁/2) ‖φT - φm‖²_{L²} + a₁ E(φ₀) + (l₂/2) ‖σT - σm‖²_{L²} + (a₂/2) ‖σ₀‖²_{L²}`, where `E` is
`ginzburgLandau`. In problem (MP), `(φT, σT)` is the final state of a solution with data
`(φ₀, σ₀)`; the source writes `λ₁, λ₂, α₁, α₂` for `l₁, l₂, a₁, a₂`.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, §5, problem (MP). -/
noncomputable def tikhonovCost (Ω : Set (E n)) (F : ℝ → ℝ) (l₁ l₂ a₁ a₂ : ℝ)
    (φm σm φ₀ : E n → ℝ) (Dφ₀ : Fin n → E n → ℝ) (σ₀ φT σT : E n → ℝ) : ℝ :=
  l₁ / 2 * (∫ x in Ω, (φT x - φm x) ^ 2) + a₁ * ginzburgLandau Ω F φ₀ Dφ₀ +
    l₂ / 2 * (∫ x in Ω, (σT x - σm x) ^ 2) + a₂ / 2 * (∫ x in Ω, σ₀ x ^ 2)


/-! ### Linearised and adjoint systems -/

/-- **Linearisation coefficient.** `A = P'(φ̄) (σ̄ + χ (1 - φ̄) - μ̄)`, pointwise, for the reference
state `(φ̄, μ̄, σ̄)`.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, (5.2) and (5.4). -/
noncomputable def linCoeff (d : Data n) (φb σb μb : ℝ) : ℝ :=
  deriv d.P φb * (σb + d.χ * (1 - φb) - μb)

/-- **Weak solution of the linearised system.** For the reference state `(φ̄, μ̄, σ̄)` and the
increments `(δφ, δσ)`, `(ξ, η, ρ)` solves the linearised system when there are `Dξ`, `Lξ`, `Dρ`
with `ξ, ρ ∈ C⁰([0, T]; L²(Ω))`, `ξ 0 = δφ` and `ρ 0 = δσ` a.e. in `Ω`,
`ξ ∈ L²(0, T; W)` with gradient `Dξ` and Laplacian `Lξ` (`IsL2W`), `η ∈ L²(Q_T)`,
`ρ ∈ L²(0, T; H¹(Ω))` with gradient `Dρ`, `η = -Lξ + F''(φ̄) ξ - χ ρ` a.e. in `Q_T`, and for every
`θ ∈ C_c^∞(0, T)`:

* `-∫₀ᵀ θ' (ξ, w) - ∫₀ᵀ θ (η, Lw) = ∫₀ᵀ θ (G, w)` for every `w ∈ W` with gradient `Dw` and
  Laplacian `Lw`, where `G = A ξ + P(φ̄) (ρ - χ ξ - η) - h'(φ̄) c ξ` and `A` is `linCoeff`;
* `-∫₀ᵀ θ' (ρ, v) + ∫₀ᵀ θ (∇ρ - χ ∇ξ, ∇v) = -∫₀ᵀ θ (A ξ + P(φ̄) (ρ - χ ξ - η) + ρ, v)` for
  every `v ∈ H¹(Ω)` with gradient `Dv`.

The variational signs follow the strong form (5.4): the `ρ` term enters the second identity as
`-ρ`, in agreement with the linearisation of the nutrient equation.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, (5.2)–(5.6) and
Theorem 5.4 (variational form (5.7)–(5.9)). -/
def IsLinearizedSolution (d : Data n) (φb μb σb : ℝ → E n → ℝ) (δφ δσ : E n → ℝ)
    (ξ η ρ : ℝ → E n → ℝ) : Prop :=
  ∃ (Dξ : Fin n → ℝ → E n → ℝ) (Lξ : ℝ → E n → ℝ) (Dρ : Fin n → ℝ → E n → ℝ),
    IsL2Continuous d.Ω d.T ξ ∧ IsL2Continuous d.Ω d.T ρ ∧
    ξ 0 =ᵐ[volume.restrict d.Ω] δφ ∧ ρ 0 =ᵐ[volume.restrict d.Ω] δσ ∧
    IsL2W d.Ω d.T ξ Dξ Lξ ∧ MemL2Q d.Ω d.T η ∧ IsL2H1 d.Ω d.T ρ Dρ ∧
    (∀ᵐ p ∂(volume.restrict (Ioo 0 d.T ×ˢ d.Ω)), η p.1 p.2 =
      -Lξ p.1 p.2 + deriv (deriv d.F) (φb p.1 p.2) * ξ p.1 p.2 - d.χ * ρ p.1 p.2) ∧
    ∀ θ : ℝ → ℝ, IsTimeTest d.T θ →
      (∀ w : E n → ℝ, ∀ Dw : Fin n → E n → ℝ, ∀ Lw : E n → ℝ, MemNeumannH2 d.Ω w Dw Lw →
        (-∫ t in Ioo 0 d.T, deriv θ t * ∫ x in d.Ω, ξ t x * w x) -
            ∫ t in Ioo 0 d.T, θ t * ∫ x in d.Ω, η t x * Lw x =
          ∫ t in Ioo 0 d.T, θ t * ∫ x in d.Ω,
            (linCoeff d (φb t x) (σb t x) (μb t x) * ξ t x +
              d.P (φb t x) * (ρ t x - d.χ * ξ t x - η t x) -
              deriv d.h (φb t x) * d.c t x * ξ t x) * w x) ∧
      (∀ v : E n → ℝ, ∀ Dv : Fin n → E n → ℝ, IsWeakGradient d.Ω v Dv →
        (-∫ t in Ioo 0 d.T, deriv θ t * ∫ x in d.Ω, ρ t x * v x) +
            ∫ t in Ioo 0 d.T, θ t * ∫ x in d.Ω,
              ∑ i, (Dρ i t x - d.χ * Dξ i t x) * Dv i x =
          -∫ t in Ioo 0 d.T, θ t * ∫ x in d.Ω,
            (linCoeff d (φb t x) (σb t x) (μb t x) * ξ t x +
              d.P (φb t x) * (ρ t x - d.χ * ξ t x - η t x) + ρ t x) * v x)

/-- **Weak solution of the adjoint system.** For the reference state `(φ̄, μ̄, σ̄)`, weights
`l₁, l₂` and measurements `φm, σm`, `(p, q, r)` solves the adjoint system when there are `Dp`,
`Lp`, `Dr` with `p, r ∈ C⁰([0, T]; L²(Ω))`, the final conditions `p T = l₁ (φ̄ T - φm)` and
`r T = l₂ (σ̄ T - σm)` a.e. in `Ω`, `p ∈ L²(0, T; W)` with gradient `Dp` and Laplacian `Lp`,
`q ∈ L²(Q_T)`, `r ∈ L²(0, T; H¹(Ω))` with gradient `Dr`, `q = -Lp + P(φ̄) (p - r)` a.e. in `Q_T`,
and for every `θ ∈ C_c^∞(0, T)`:

* `∫₀ᵀ θ' (p, w) - ∫₀ᵀ θ (q, Lw) - χ ∫₀ᵀ θ (∇r, ∇w) +`
  `∫₀ᵀ θ (F''(φ̄) q + χ P(φ̄) (p - r) - A (p - r) + c h'(φ̄) p, w) = 0` for every `w ∈ W`
  with gradient `Dw` and Laplacian `Lw`, where `A` is `linCoeff`;
* `∫₀ᵀ θ' (r, v) + ∫₀ᵀ θ (∇r, ∇v) + ∫₀ᵀ θ (-χ q - P(φ̄) (p - r) + r, v) = 0` for every
  `v ∈ H¹(Ω)` with gradient `Dv`.

These conditions encode the time-integrated weak forms of the backward system
`-∂ₜp - Δq + F''(φ̄) q + χ Δr + χ P(φ̄)(p - r) - A (p - r) + c h'(φ̄) p = 0`,
`-q - Δp + P(φ̄)(p - r) = 0`, `-∂ₜr - Δr - χ q - P(φ̄)(p - r) + r = 0` with homogeneous Neumann
conditions. The variational signs follow the strong form (5.31): the `χ Δr` term gives
`-χ (∇r, ∇w)`, in agreement with the adjoint (transpose) of the linearised system.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, (5.31)–(5.35) and
Theorem 5.6 (variational form (5.36)–(5.38)). -/
def IsAdjointSolution (d : Data n) (l₁ l₂ : ℝ) (φm σm : E n → ℝ) (φb μb σb : ℝ → E n → ℝ)
    (p q r : ℝ → E n → ℝ) : Prop :=
  ∃ (Dp : Fin n → ℝ → E n → ℝ) (Lp : ℝ → E n → ℝ) (Dr : Fin n → ℝ → E n → ℝ),
    IsL2Continuous d.Ω d.T p ∧ IsL2Continuous d.Ω d.T r ∧
    (∀ᵐ x ∂(volume.restrict d.Ω), p d.T x = l₁ * (φb d.T x - φm x)) ∧
    (∀ᵐ x ∂(volume.restrict d.Ω), r d.T x = l₂ * (σb d.T x - σm x)) ∧
    IsL2W d.Ω d.T p Dp Lp ∧ MemL2Q d.Ω d.T q ∧ IsL2H1 d.Ω d.T r Dr ∧
    (∀ᵐ z ∂(volume.restrict (Ioo 0 d.T ×ˢ d.Ω)), q z.1 z.2 =
      -Lp z.1 z.2 + d.P (φb z.1 z.2) * (p z.1 z.2 - r z.1 z.2)) ∧
    ∀ θ : ℝ → ℝ, IsTimeTest d.T θ →
      (∀ w : E n → ℝ, ∀ Dw : Fin n → E n → ℝ, ∀ Lw : E n → ℝ, MemNeumannH2 d.Ω w Dw Lw →
        (∫ t in Ioo 0 d.T, deriv θ t * ∫ x in d.Ω, p t x * w x) -
            (∫ t in Ioo 0 d.T, θ t * ∫ x in d.Ω, q t x * Lw x) -
            d.χ * (∫ t in Ioo 0 d.T, θ t * ∫ x in d.Ω, ∑ i, Dr i t x * Dw i x) +
            ∫ t in Ioo 0 d.T, θ t * ∫ x in d.Ω,
              (deriv (deriv d.F) (φb t x) * q t x +
                d.χ * d.P (φb t x) * (p t x - r t x) -
                linCoeff d (φb t x) (σb t x) (μb t x) * (p t x - r t x) +
                d.c t x * deriv d.h (φb t x) * p t x) * w x = 0) ∧
      (∀ v : E n → ℝ, ∀ Dv : Fin n → E n → ℝ, IsWeakGradient d.Ω v Dv →
        (∫ t in Ioo 0 d.T, deriv θ t * ∫ x in d.Ω, r t x * v x) +
            (∫ t in Ioo 0 d.T, θ t * ∫ x in d.Ω, ∑ i, Dr i t x * Dv i x) +
            ∫ t in Ioo 0 d.T, θ t * ∫ x in d.Ω,
              (-d.χ * q t x - d.P (φb t x) * (p t x - r t x) + r t x) * v x = 0)

/-! ### Basic properties -/

private theorem foldr_single_eq (i : Fin n) (φ : E n → ℝ) (l : List (Fin n)) (hl : l.Nodup) :
    l.foldr (fun j ψ => (partialDeriv j)^[(Pi.single i 1 : Fin n → ℕ) j] ψ) φ =
      if i ∈ l then partialDeriv i φ else φ := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.foldr_cons, ih hl.2, List.mem_cons]
    by_cases hji : j = i
    · subst hji
      simp [hl.1]
    · have : (Pi.single i 1 : Fin n → ℕ) j = 0 := Pi.single_eq_of_ne hji _
      rw [this]
      simp [Ne.symm hji]

/-- **First-order mixed derivatives.** For the multi-index `eᵢ`, `D^{eᵢ} ψ = ∂ᵢ ψ`.

Source: J. K. Hunter, *Notes on Partial Differential Equations*, UC Davis, Chapter 3,
Definition 3.1 (multi-index notation). -/
theorem mixedDeriv_single (i : Fin n) (ψ : E n → ℝ) :
    mixedDeriv (Pi.single i 1) ψ = partialDeriv i ψ := by
  rw [mixedDeriv, foldr_single_eq i ψ _ (List.nodup_finRange n)]
  simp

/-- **Partial derivatives of test functions integrate to zero.** For `ψ ∈ C_c^∞(Ω)`,
`∫_Ω ∂ᵢ ψ = 0`.

Source: J. K. Hunter, *Notes on Partial Differential Equations*, UC Davis, Chapter 3,
Definition 3.1 (integration by parts against a constant). -/
theorem setIntegral_partialDeriv_eq_zero {Ω : Set (E n)} (i : Fin n) {ψ : E n → ℝ}
    (hψ : IsTestFunctionOn Ω ψ) : ∫ x in Ω, partialDeriv i ψ x = 0 := by
  obtain ⟨hs, hc, hsub⟩ := hψ
  have hd : Continuous fun x => fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ)) :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : HasCompactSupport fun x => fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ)) :=
    hc.fderiv_apply (𝕜 := ℝ) _
  have hzero : ∀ x ∉ Ω, partialDeriv i ψ x = 0 := by
    intro x hx
    have hx' : x ∉ tsupport (fderiv ℝ ψ) := fun h => hx (hsub (tsupport_fderiv_subset ℝ h))
    simp [partialDeriv, image_eq_zero_of_notMem_tsupport hx']
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : E n => (1 : ℝ)) (g := ψ) (v := EuclideanSpace.single i (1 : ℝ))
    (by simp) (by simpa using hd.integrable_of_hasCompactSupport hcs)
    (by simpa using hs.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _)
    (fun x _ => (hs.differentiable (by simp)) x)
  simpa [partialDeriv] using key

/-- **Constants have zero weak gradient.** On a set `Ω` of finite measure, the constant
function `a` has the zero weak gradient.

Source: J. K. Hunter, *Notes on Partial Differential Equations*, UC Davis, Chapter 3,
Definition 3.1. -/
theorem isWeakGradient_const {Ω : Set (E n)} (hfin : volume Ω < ⊤)
    (a : ℝ) : IsWeakGradient Ω (fun _ => a) (fun _ _ => 0) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  refine ⟨memLp_const a, fun i => ⟨memLp_const 0, fun ψ hψ => ?_⟩⟩
  simp [integral_const_mul, setIntegral_partialDeriv_eq_zero i hψ]

/-- **`H¹(Ω)` through weak gradients.** `u` lies in `H¹(Ω)` in the sense of `MemH1On` exactly
when it has a weak gradient in the sense of `IsWeakGradient`.

Source: J. K. Hunter, *Notes on Partial Differential Equations*, UC Davis, Chapter 3,
Definition 3.23. -/
theorem memH1On_iff_exists_isWeakGradient {Ω : Set (E n)} {u : E n → ℝ} :
    MemH1On Ω u ↔ ∃ Du, IsWeakGradient Ω u Du := by
  constructor
  · rintro ⟨hu, h⟩
    choose Du hDu using h
    exact ⟨Du, hu, hDu⟩
  · rintro ⟨Du, hu, h⟩
    exact ⟨hu, fun i => ⟨Du i, h i⟩⟩

/-- **Constant admissible initial data.** On a set `Ω` of finite measure, constants
`a, b ∈ [0, 1]` with the zero gradient are admissible initial data.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, §5, problem (MP). -/
theorem isAdmissible_const {Ω : Set (E n)} (hfin : volume Ω < ⊤)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IsAdmissible Ω (fun _ => a) (fun _ _ => 0) (fun _ => b) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  exact ⟨isWeakGradient_const hfin a, memLp_const b, ae_of_all _ fun _ => ha,
    ae_of_all _ fun _ => hb⟩

/-- **Ginzburg–Landau energy of a constant.** For the constant `a` with the zero gradient,
`E(a) = F(a) |Ω|`. Both sides are `0` when `Ω` has infinite measure.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, §5, problem (MP). -/
theorem ginzburgLandau_const (Ω : Set (E n)) (F : ℝ → ℝ) (a : ℝ) :
    ginzburgLandau Ω F (fun _ => a) (fun _ _ => 0) = volume.real Ω * F a := by
  simp [ginzburgLandau, smul_eq_mul]

/-- **Nonnegativity of the Tikhonov functional.** If `F ≥ 0` and the weights
`l₁, l₂, a₁, a₂` are nonnegative, the Tikhonov functional is nonnegative.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, §5, problem (MP). -/
theorem tikhonovCost_nonneg {Ω : Set (E n)} {F : ℝ → ℝ} (hF : ∀ y, 0 ≤ F y) {l₁ l₂ a₁ a₂ : ℝ}
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (φm σm φ₀ : E n → ℝ) (Dφ₀ : Fin n → E n → ℝ) (σ₀ φT σT : E n → ℝ) :
    0 ≤ tikhonovCost Ω F l₁ l₂ a₁ a₂ φm σm φ₀ Dφ₀ σ₀ φT σT := by
  have h1 : 0 ≤ ∫ x in Ω, (φT x - φm x) ^ 2 :=
    setIntegral_nonneg_of_ae (ae_of_all _ fun _ => sq_nonneg _)
  have h2 : 0 ≤ ginzburgLandau Ω F φ₀ Dφ₀ :=
    setIntegral_nonneg_of_ae (ae_of_all _ fun x => add_nonneg (hF _)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)))
  have h3 : 0 ≤ ∫ x in Ω, (σT x - σm x) ^ 2 :=
    setIntegral_nonneg_of_ae (ae_of_all _ fun _ => sq_nonneg _)
  have h4 : 0 ≤ ∫ x in Ω, σ₀ x ^ 2 := setIntegral_nonneg_of_ae (ae_of_all _ fun _ => sq_nonneg _)
  unfold tikhonovCost
  have := mul_nonneg (div_nonneg hl₁ (by norm_num : (0 : ℝ) ≤ 2)) h1
  have := mul_nonneg ha₁ h2
  have := mul_nonneg (div_nonneg hl₂ (by norm_num : (0 : ℝ) ≤ 2)) h3
  have := mul_nonneg (div_nonneg ha₂ (by norm_num : (0 : ℝ) ≤ 2)) h4
  linarith


/-! ### Constant states -/

private theorem isTestFunctionOn_partialDeriv {Ω : Set (E n)} (i : Fin n) {ψ : E n → ℝ}
    (hψ : IsTestFunctionOn Ω ψ) : IsTestFunctionOn Ω (partialDeriv i ψ) := by
  obtain ⟨hs, hc, hsub⟩ := hψ
  refine ⟨(hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    hc.fderiv_apply (𝕜 := ℝ) _, ?_⟩
  intro x hx
  have h1 : tsupport (partialDeriv i ψ) ⊆ tsupport (fderiv ℝ ψ) := by
    apply closure_mono
    intro y hy
    by_contra h
    exact hy (by simp [partialDeriv, Function.notMem_support.mp h])
  exact hsub (tsupport_fderiv_subset ℝ (h1 hx))

private theorem isTestFunctionOn_iterate {Ω : Set (E n)} (i : Fin n) (k : ℕ) {ψ : E n → ℝ}
    (hψ : IsTestFunctionOn Ω ψ) : IsTestFunctionOn Ω ((partialDeriv i)^[k] ψ) := by
  induction k with
  | zero => simpa using hψ
  | succ k ih => rw [Function.iterate_succ_apply']; exact isTestFunctionOn_partialDeriv i ih

private theorem foldr_test_and_integral {Ω : Set (E n)} (m : Fin n → ℕ) (l : List (Fin n))
    {ψ : E n → ℝ} (hψ : IsTestFunctionOn Ω ψ) :
    IsTestFunctionOn Ω (l.foldr (fun i ψ => (partialDeriv i)^[m i] ψ) ψ) ∧
      ((∃ i ∈ l, m i ≠ 0) →
        ∫ x in Ω, l.foldr (fun i ψ => (partialDeriv i)^[m i] ψ) ψ x = 0) := by
  induction l with
  | nil => simpa using hψ
  | cons j l ih =>
    simp only [List.foldr_cons]
    refine ⟨isTestFunctionOn_iterate j (m j) ih.1, fun hex => ?_⟩
    rcases Nat.eq_zero_or_eq_succ_pred (m j) with h0 | hk
    · rw [h0]
      apply ih.2
      obtain ⟨i, hi, hne⟩ := hex
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact absurd h0 hne
      · exact ⟨i, hi', hne⟩
    · rw [hk, Function.iterate_succ_apply']
      exact setIntegral_partialDeriv_eq_zero j (isTestFunctionOn_iterate j _ ih.1)

/-- **Mixed derivatives of test functions integrate to zero.** For `ψ ∈ C_c^∞(Ω)` and a
multi-index `m ≠ 0`, `∫_Ω D^m ψ = 0`.

Source: J. K. Hunter, *Notes on Partial Differential Equations*, UC Davis, Chapter 3,
Definition 3.1 (integration by parts against a constant). -/
theorem setIntegral_mixedDeriv_eq_zero {Ω : Set (E n)} {m : Fin n → ℕ} (hm : m ≠ 0)
    {ψ : E n → ℝ} (hψ : IsTestFunctionOn Ω ψ) : ∫ x in Ω, mixedDeriv m ψ x = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h
    push Not at h
    exact hm (funext h)
  exact (foldr_test_and_integral m _ hψ).2 ⟨i, List.mem_finRange i, hi⟩

/-- **Constants lie in every `Hᵏ(Ω)`.** On a set `Ω` of finite measure, the constant `a` lies in
`Hᵏ(Ω) = W^{k,2}(Ω)` (`CylinderSobolev.MemSobolevOn k 2`): its weak derivative is `a` for
`m = 0` and `0` for every `m ≠ 0`.

Source: J. K. Hunter, *Notes on Partial Differential Equations*, UC Davis, Chapter 3,
Definitions 3.1 and 3.23. -/
theorem memSobolevOn_const {Ω : Set (E n)} (hfin : volume Ω < ⊤) (k : ℕ) (a : ℝ) :
    CylinderSobolev.MemSobolevOn k 2 Ω (fun _ => a) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  refine ⟨memLp_const a, ?_⟩
  rw [CylinderSobolev.sobolevNorm]
  refine ENNReal.sum_lt_top.2 fun m _ => ?_
  by_cases hm : m = 0
  · subst hm
    exact lt_of_le_of_lt (iInf₂_le (fun _ => a) ⟨aestronglyMeasurable_const,
      CylinderSobolev.isWeakDerivOn_zero_self (locallyIntegrableOn_const a)⟩)
      (memLp_const a).eLpNorm_lt_top
  · refine lt_of_le_of_lt (iInf₂_le (0 : E n → ℝ) ⟨aestronglyMeasurable_zero,
      locallyIntegrableOn_const a, locallyIntegrableOn_zero, fun ψ hψ => ?_⟩) (by simp)
    simp [integral_const_mul, setIntegral_mixedDeriv_eq_zero hm hψ]

private theorem laplacian_eq_sum_partialDeriv {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x : E n) :
    Δ ψ x = ∑ i, partialDeriv i (partialDeriv i ψ) x := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis ψ
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hc := fderiv_clm_apply hd (differentiableAt_const (EuclideanSpace.single i (1 : ℝ)))
  have hp : partialDeriv i ψ = fun y => fderiv ℝ ψ y (EuclideanSpace.single i (1 : ℝ)) := rfl
  simp only [partialDeriv, iteratedFDeriv_two_apply]
  rw [hp, hc]
  simp [EuclideanSpace.basisFun_apply]

/-- **Constants lie in the Neumann space `W`.** On `Ω` of finite measure, the constant `a` with
the zero gradient and the zero Laplacian satisfies `MemNeumannH2`.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, §3 (the space `W`). -/
theorem memNeumannH2_const {Ω : Set (E n)} (hfin : volume Ω < ⊤) (a : ℝ) :
    MemNeumannH2 Ω (fun _ => a) (fun _ _ => 0) (fun _ => 0) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  refine ⟨memSobolevOn_const hfin 2 a, isWeakGradient_const hfin a,
    ⟨memLp_const a, memLp_const 0, fun ψ hψ => ?_⟩, fun v Dv _ => by simp⟩
  have hint : ∀ i, Integrable (fun x => partialDeriv i (partialDeriv i ψ) x)
      (volume.restrict Ω) := fun i => by
    obtain ⟨hs, hc, -⟩ := isTestFunctionOn_partialDeriv i (isTestFunctionOn_partialDeriv i hψ)
    exact (hs.continuous.integrable_of_hasCompactSupport hc).restrict
  simp only [laplacian_eq_sum_partialDeriv hψ.1, zero_mul, integral_zero]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
  simp [setIntegral_partialDeriv_eq_zero _ (isTestFunctionOn_partialDeriv _ hψ)]

private theorem isFiniteMeasure_Q {Ω : Set (E n)} (hfin : volume Ω < ⊤) (T : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo 0 T ×ˢ Ω)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top (by simp) hfin

/-- **Constants in the space-time classes.** On `Ω` of finite measure, the constant `a` lies in
`L²(0, T; Hᵏ(Ω))`, in `L²(0, T; H¹(Ω))` with the zero gradient, and in `C⁰([0, T]; L²(Ω))`.

Source: J. K. Hunter, *Notes on Partial Differential Equations*, UC Davis, Chapter 3,
Definitions 3.1 and 3.23. -/
theorem const_mem_spaces {Ω : Set (E n)} (hfin : volume Ω < ⊤) (T : ℝ) (k : ℕ) (a : ℝ) :
    MemL2Hk Ω T k (fun _ _ => a) ∧ IsL2H1 Ω T (fun _ _ => a) (fun _ _ _ => 0) ∧
      IsL2Continuous Ω T (fun _ _ => a) := by
  have := isFiniteMeasure_Q hfin T
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  refine ⟨fun m hm => ?_, ⟨memLp_const a, fun _ => memLp_const 0,
    ae_of_all _ fun _ => isWeakGradient_const hfin a⟩,
    fun t _ => ⟨memLp_const a, by simpa using tendsto_const_nhds⟩⟩
  by_cases h0 : m = 0
  · subst h0
    exact ⟨fun _ _ => a, memLp_const a, ae_of_all _ fun _ =>
      ⟨memLp_const a, memLp_const a,
        CylinderSobolev.isWeakDerivOn_zero_self (locallyIntegrableOn_const a)⟩⟩
  · exact ⟨fun _ _ => 0, memLp_const 0, ae_of_all _ fun _ =>
      ⟨memLp_const a, memLp_const 0, locallyIntegrableOn_const a, locallyIntegrableOn_const 0,
        fun ψ hψ => by simp [integral_const_mul, setIntegral_mixedDeriv_eq_zero h0 hψ]⟩⟩

/-- **Constants in `L²(0, T; W)`.** On `Ω` of finite measure, the constant `a` with the zero
gradient and the zero Laplacian lies in `L²(0, T; W)` (`IsL2W`).

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, §3 (the space `W`) and
Theorem 5.4 (the space `L²(0, T; W)`). -/
theorem isL2W_const {Ω : Set (E n)} (hfin : volume Ω < ⊤) (T : ℝ) (a : ℝ) :
    IsL2W Ω T (fun _ _ => a) (fun _ _ _ => 0) (fun _ _ => 0) := by
  have := isFiniteMeasure_Q hfin T
  exact ⟨memLp_const a, fun _ => memLp_const 0, memLp_const 0, (const_mem_spaces hfin T 2 a).1,
    ae_of_all _ fun _ => memNeumannH2_const hfin a⟩

/-- **Time derivatives of test functions integrate to zero.** For `θ ∈ C_c^∞(0, T)` with
`0 < T`, `∫₀ᵀ θ' = 0`.

Source: W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., McGraw–Hill (1976),
Theorem 6.21. -/
theorem integral_deriv_timeTest {T : ℝ} (hT : 0 < T) {θ : ℝ → ℝ} (hθ : IsTimeTest T θ) :
    ∫ t in Ioo 0 T, deriv θ t = 0 := by
  obtain ⟨hs, _, hsub⟩ := hθ
  have h0 : θ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hsub h).1.false
  have hT' : θ T = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl _ (hsub h).2)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => (hs.differentiable (by simp)) x)
      ((hs.continuous_deriv (by simp)).intervalIntegrable _ _), h0, hT', sub_self]

/-- **Constant weak solutions.** On `Ω` of finite measure with `0 < T`, the constant state
`(φ, μ, σ) = (a, m, 1)` is a weak solution with initial data `(a, 1)` when
`P(a) (1 + χ (1 - a) - m) = 0`, `m = F'(a) - χ` and `c(t, x) h(a) = 0` for all `t, x`.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, Theorem 3.2,
(3.2)–(3.4). -/
theorem isWeakSolution_const (d : Data n) (hfin : volume d.Ω < ⊤) (hT : 0 < d.T) {a m : ℝ}
    (hS : proliferation d a 1 m = 0) (hm : m = deriv d.F a - d.χ)
    (hc : ∀ t x, d.c t x * d.h a = 0) :
    IsWeakSolution d (fun _ => a) (fun _ => 1) (fun _ _ => a) (fun _ _ => m) (fun _ _ => 1) := by
  have hfm : IsFiniteMeasure (volume.restrict d.Ω) := ⟨by simpa using hfin⟩
  obtain ⟨h3, hφ, hφc⟩ := const_mem_spaces hfin d.T 3 a
  obtain ⟨-, hμ, -⟩ := const_mem_spaces hfin d.T 1 m
  obtain ⟨-, hσ, hσc⟩ := const_mem_spaces hfin d.T 1 1
  refine ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, hφc, hσc, ae_of_all _ fun _ => rfl,
    ae_of_all _ fun _ => rfl, hφ, hμ, hσ, h3,
    ⟨(eLpNorm (fun _ : E n => a) 2 (volume.restrict d.Ω)).toReal, ae_of_all _ fun t => ⟨?_, ?_⟩⟩,
    fun θ hθ ζ Dζ _ => ⟨?_, ?_, ?_⟩⟩
  · rw [ENNReal.ofReal_toReal (memLp_const a).eLpNorm_ne_top]
  · intro i; simp
  · have hd := integral_deriv_timeTest hT hθ
    simp [integral_mul_const, hd, hS, hc]
  · rw [hm]; congr 1; ext t; congr 1; congr 1; ext x; simp; ring
  · have hd := integral_deriv_timeTest hT hθ
    simp [integral_mul_const, hd, hS]

/-- **Constants have a zero weak time derivative.** On `Ω` of finite measure with `0 < T`, the
constant `a` lies in `H¹(0, T; L²(Ω))` with time derivative `0`.

Source: J. K. Hunter, *Notes on Partial Differential Equations*, UC Davis, Chapter 3,
Definition 3.1. -/
theorem hasL2TimeDeriv_const {Ω : Set (E n)} (hfin : volume Ω < ⊤) {T : ℝ} (hT : 0 < T)
    (a : ℝ) : HasL2TimeDeriv Ω T (fun _ _ => a) := by
  have := isFiniteMeasure_Q hfin T
  refine ⟨fun _ _ => 0, memLp_const 0, fun θ hθ ζ _ => ?_⟩
  simp [integral_mul_const, integral_deriv_timeTest hT hθ]

/-- **Constant strong solutions.** On `Ω` of finite measure with `0 < T`, the constant state
`(φ, μ, σ) = (a, m, 1)` is a strong solution with initial data `(a, 1)` when
`P(a) (1 + χ (1 - a) - m) = 0`, `m = F'(a) - χ` and `c(t, x) h(a) = 0` for all `t, x`.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, Theorem 4.1. -/
theorem isStrongSolution_const (d : Data n) (hfin : volume d.Ω < ⊤) (hT : 0 < d.T) {a m : ℝ}
    (hS : proliferation d a 1 m = 0) (hm : m = deriv d.F a - d.χ)
    (hc : ∀ t x, d.c t x * d.h a = 0) :
    IsStrongSolution d (fun _ => a) (fun _ => 1) (fun _ _ => a) (fun _ _ => m)
      (fun _ _ => 1) :=
  ⟨isWeakSolution_const d hfin hT hS hm hc, hasL2TimeDeriv_const hfin hT a,
    (const_mem_spaces hfin d.T 4 a).1, (const_mem_spaces hfin d.T 2 m).1,
    hasL2TimeDeriv_const hfin hT 1, (const_mem_spaces hfin d.T 2 1).1⟩

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
