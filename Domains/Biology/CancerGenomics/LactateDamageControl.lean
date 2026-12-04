/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Lactate-driven brain tumour growth with tissue damage under two drugs

Cavalleri and Miranville's model of a brain tumour in a bounded `C²` domain `Ω ⊆ ℝᵈ`
(`d ∈ {2, 3}`) over the treatment period `(0, T)`, with tumour cell density `φ`, intracellular
lactate concentration `σ`, small displacement `u` of the viscoelastic tissue and damage `z`,
under a cytotoxic drug `χ₁` and a lactate-targeting drug `χ₂`:

  `∂ₜφ - Δφ = (p(σ, z) - χ₁) φ (1 - φ / N) - φ g(σ, z)`,
  `∂ₜσ - Δσ + k₁(φ, z) σ / (k₂(φ, z) + σ) = χ₂ S(φ, z)`,
  `-div [𝔸 ε(∂ₜu) + 𝔹(φ, z) ε(u)] = f`,
  `∂ₜz - Δz + β(z) + π(z) ∋ ι - Ψ(x, φ, ε(u))`,

with `∂_ν φ = ∂_ν z = 0`, `∂_ν σ = σ_Γ - σ` and `u = 0` on `∂Ω`, and initial data
`φ₀, σ₀, u₀, z₀`. This module defines

* `C2Domain`, its normal field `C2Domain.normal`, its surface measure `C2Domain.surface` and the
  cylinder `Q = (0, T) × Ω` (`C2Domain.cylinder`);
* the function classes used by the solution notion: `MemH2`, `MemNeumannH2`,
  `C2Domain.IsSliceDeriv` (spatial weak derivatives on `Q`), `C2Domain.IsTimePrimitive`
  (time-integral representations from an initial datum) and the seminorms `C2Domain.l2Q` and
  `C2Domain.linftyL2`;
* `Model`, the data of the problem, and `Model.Hypotheses`, the hypotheses (H1)–(H9) of the
  source;
* `Model.ControlBound`, `Model.IsControl`, `AdmissibleData` and `AdmissibleData.admissible`, the
  control space and the admissible set `U_ad`;
* `State`, a quadruple `(φ, σ, u, z)` with its weak derivatives, and `Model.IsWeakSolution`, the
  weak solution of the source's Definition 2.5;
* `CostData` with its hypotheses (H10)–(H12) and `Model.cost`, the tracking functional (1.4);
* `Model.EnergyBound` and `Model.DifferenceBound`, the norms of the source's estimate (2.27) and of
  its continuous-dependence inequality.

## Conventions

* Space is `E d = EuclideanSpace ℝ (Fin d)`; functions on `Q` are curried, `f t x`. Spatial weak
  derivatives are those of `MathlibExt.Analysis.PDE.EllipticRegularityWanted`, taken slice by
  slice in time and always paired with membership in `L²`, so that every integral in the
  definitions has an integrable integrand.
* The space `V = H¹(Ω)` of test functions of the source is replaced by its dense subspace of
  restrictions to `Ω` of `C^∞` compactly supported functions on `ℝᵈ`, and `V₀ = H¹₀(Ω)` by
  `C_c^∞(Ω)`. Testing with functions that need not vanish on `∂Ω` carries the Neumann and Robin
  boundary conditions.
* Tensors are coefficient arrays: `(𝔸 X)ᵢⱼ = ∑ₖₗ aᵢⱼₖₗ Xₖₗ`, `X : Y = ∑ᵢⱼ Xᵢⱼ Yᵢⱼ` and
  `ε(u)ᵢⱼ = (∂ⱼuᵢ + ∂ᵢuⱼ) / 2`. Matrices are functions `Fin d → Fin d → ℝ` with the sup norm.
* `β = β̂'` is used on `(0, 1)`, where the solution's damage lives; there the maximal monotone
  graph `∂β̂` is the single-valued `β`.
* Argument orders: `p, g` take `(σ, z)`; `k₁, k₂, S, 𝔹` take `(φ, z)`; `Ψ` takes
  `(x, φ, ε)`.

## References

* G. Cavalleri, A. Miranville, "Optimal control on a brain tumor growth model with lactate
  metabolism, viscoelastic effects, and tissue damage", *Discrete Contin. Dyn. Syst. Ser. B* 32
  (2026), 219–245, <https://doi.org/10.3934/dcdsb.2025129>. Numbering follows the preprint
  arXiv:2503.17049v1: system (1.1)–(1.4), hypotheses (H1)–(H12) of Section 2.2, Definition 2.5,
  Theorem 2.6, Proposition 2.8 and Theorem 3.1.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.LactateDamageControl

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)

variable {d : ℕ}

/-! ### Matrices and fourth-order tensors -/

/-- **Contraction of a fourth-order tensor with a matrix.** For coefficients `aᵢⱼₖₗ` and a matrix
`X`, `(𝔸 X)ᵢⱼ = ∑ₖ ∑ₗ aᵢⱼₖₗ Xₖₗ`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, hypothesis (H3). -/
def tensorApply (A : Fin d → Fin d → Fin d → Fin d → ℝ) (X : Fin d → Fin d → ℝ) :
    Fin d → Fin d → ℝ :=
  fun i j => ∑ k, ∑ l, A i j k l * X k l

/-- **Frobenius product of matrices.** `X : Y = ∑ᵢ ∑ⱼ Xᵢⱼ Yᵢⱼ`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, equation (2.26c). -/
def frob (X Y : Fin d → Fin d → ℝ) : ℝ := ∑ i, ∑ j, X i j * Y i j

/-- **Symmetric part of a matrix.** `sym(G)ᵢⱼ = (Gᵢⱼ + Gⱼᵢ) / 2`; for the gradient
`Gᵢⱼ = ∂ⱼuᵢ` of a displacement it is the linearized strain `ε(u)`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, system (1.1). -/
noncomputable def symPart (G : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => (G i j + G j i) / 2

/-- **Symmetric fourth-order tensor.** The coefficients satisfy `aᵢⱼₖₗ = aⱼᵢₖₗ` and
`aᵢⱼₖₗ = aₖₗᵢⱼ` for all indices: the symmetries of a linear elasticity tensor.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, hypothesis (H3). -/
def IsSymmetricTensor (A : Fin d → Fin d → Fin d → Fin d → ℝ) : Prop :=
  ∀ i j k l, A i j k l = A j i k l ∧ A i j k l = A k l i j

/-- **Strictly positive definite tensor.** There is `c > 0` with `(𝔸 X) : X ≥ c (X : X)` for every
symmetric matrix `X`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, hypothesis (H3). -/
def IsStrictlyPosDefTensor (A : Fin d → Fin d → Fin d → Fin d → ℝ) : Prop :=
  ∃ c > 0, ∀ X : Fin d → Fin d → ℝ, (∀ i j, X i j = X j i) →
    c * frob X X ≤ frob (tensorApply A X) X

/-- **Positive definite tensor.** `(𝔹 X) : X > 0` for every nonzero symmetric matrix `X`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, hypothesis (H3). -/
def IsPosDefTensor (A : Fin d → Fin d → Fin d → Fin d → ℝ) : Prop :=
  ∀ X : Fin d → Fin d → ℝ, (∀ i j, X i j = X j i) → X ≠ 0 → 0 < frob (tensorApply A X) X

/-! ### The domain, its boundary and the cylinder -/

/-- **Bounded `C²` domain.** A bounded connected set `Ω ⊆ ℝᵈ` given as the sublevel set
`Ω = {x | ρ x < 0}` of a `C²` function `ρ : ℝᵈ → ℝ` whose derivative does not vanish at any point
of the level set `{ρ = 0}`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 1 ("Let `Ω`
be a bounded `C²` domain in `ℝⁿ` with `n = 2, 3`"). -/
structure C2Domain (d : ℕ) where
  /-- The domain `Ω`. -/
  carrier : Set (E d)
  /-- The defining function `ρ`. -/
  ρ : E d → ℝ
  /-- `ρ` is `C²`. -/
  contDiff_ρ : ContDiff ℝ 2 ρ
  /-- `Ω = {ρ < 0}`. -/
  carrier_eq : carrier = {x | ρ x < 0}
  /-- `Ω` is bounded. -/
  isBounded : Bornology.IsBounded carrier
  /-- `Ω` is connected (and nonempty). -/
  isConnected : IsConnected carrier
  /-- `Dρ(x) ≠ 0` when `ρ(x) = 0`. -/
  fderiv_ne_zero : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0

namespace C2Domain

variable (D : C2Domain d)

/-- **Normalized gradient of the defining function.** `ν(x) = ∇ρ(x) / |∇ρ(x)|`, the gradient of
the defining function divided by its Euclidean norm, used as the normal `ν` on `∂Ω` (with Lean's
`0⁻¹ = 0`, the zero vector where `∇ρ(x) = 0`).

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 1 ("`ν` its
outward unit normal to `∂Ω`"). -/
noncomputable def normal (x : E d) : E d := ‖gradient D.ρ x‖⁻¹ • gradient D.ρ x

/-- **Surface measure on `∂Ω`.** The normalized `(d - 1)`-dimensional Hausdorff measure
`ℋ^{d-1}` restricted to the frontier of `Ω`: Mathlib's `hausdorffMeasure (d - 1)` (built from
diameters raised to the power `d - 1`) multiplied by `ω_{d-1} / 2^{d-1}`, where `ω_{d-1}` is the
Lebesgue measure of the unit ball of `ℝ^{d-1}`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, equation (2.26b)
(the boundary integral `dℋ^{d-1}`). -/
noncomputable def surface : Measure (E d) :=
  (volume (Metric.ball (0 : E (d - 1)) 1) / 2 ^ (d - 1)) •
    (Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)).restrict (frontier D.carrier)

/-- **Space–time cylinder.** `Q = (0, T) × Ω ⊆ ℝ × ℝᵈ`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 1. -/
def cylinder (T : ℝ) : Set (ℝ × E d) := Ioo 0 T ×ˢ D.carrier

/-- **`L²(Q)` seminorm.** `‖f‖_{L²(Q)} = (∫_Q |f(t, x)|²)^{1/2}` for `f(t, x)`, as an extended
nonnegative real (Mathlib's `eLpNorm f 2`).

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 2.1. -/
noncomputable def l2Q (T : ℝ) (f : ℝ → E d → ℝ) : ℝ≥0∞ :=
  eLpNorm (Function.uncurry f) 2 (volume.restrict (D.cylinder T))

/-- **`L^∞(0, T; L²(Ω))` seminorm.** The essential supremum over `t ∈ (0, T)` of
`‖f(t, ·)‖_{L²(Ω)}`, as an extended nonnegative real.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 2.1. -/
noncomputable def linftyL2 (T : ℝ) (f : ℝ → E d → ℝ) : ℝ≥0∞ :=
  essSup (fun t => eLpNorm (f t) 2 (volume.restrict D.carrier)) (volume.restrict (Ioo 0 T))

/-- **Spatial weak derivative on the cylinder.** `g` is the weak partial derivative `∂ᵢ f` on `Q`:
`f` and `g` lie in `L²(Q)`, and for almost every `t ∈ (0, T)` the slice `g(t, ·)` is the weak
partial derivative `∂ᵢ f(t, ·)` on `Ω`, that is `∫_Ω f(t) ∂ᵢη = -∫_Ω g(t) η` for every
`η ∈ C_c^∞(Ω)`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 2.1 (the
spaces `L^p(0, T; H^k)`). -/
def IsSliceDeriv (T : ℝ) (i : Fin d) (f g : ℝ → E d → ℝ) : Prop :=
  MemLp (Function.uncurry f) 2 (volume.restrict (D.cylinder T)) ∧
    MemLp (Function.uncurry g) 2 (volume.restrict (D.cylinder T)) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), IsWeakPartialDerivOn D.carrier i (f t) (g t)

/-- **Time-integral representation from an initial datum.** `g ∈ L²(Q)` and
`f(t, x) = f₀(x) + ∫₀ᵗ g(s, x) ds` for every `t ∈ [0, T]` and almost every `x ∈ Ω`: the
time-integrated form of `∂ₜf = g` with `f(0) = f₀`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Definition 2.5
(the space `H¹(0, T; H)` and the initial conditions). -/
def IsTimePrimitive (T : ℝ) (f₀ : E d → ℝ) (g f : ℝ → E d → ℝ) : Prop :=
  MemLp (Function.uncurry g) 2 (volume.restrict (D.cylinder T)) ∧
    ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume.restrict D.carrier), f t x = f₀ x + ∫ s in Ioc 0 t, g s x

end C2Domain

/-- **Sobolev space `H²(Ω)`.** `u ∈ L²(Ω)` has weak first derivatives `∂ᵢu ∈ L²(Ω)` whose weak
derivatives `∂ⱼ∂ᵢu` lie in `L²(Ω)`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 2.1
(`H^k = W^{k,2}(Ω)`). -/
def MemH2 (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧
    ∃ (Du : Fin d → E d → ℝ) (D2u : Fin d → Fin d → E d → ℝ),
      (∀ i, MemLp (Du i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i u (Du i)) ∧
      ∀ i j, MemLp (D2u i j) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω j (Du i) (D2u i j)

/-- **The space `W = {v ∈ H²(Ω) : ∂_ν v = 0 on ∂Ω}`.** `v ∈ H²(Ω)` with weak derivatives `∂ᵢv`,
`∂ⱼ∂ᵢv` in `L²(Ω)` and the Neumann condition in Green's form:
`∫_Ω (Δv) η + ∇v · ∇η = 0` for every `C^∞` compactly supported `η : ℝᵈ → ℝ`, where
`Δv = ∑ᵢ ∂ᵢ∂ᵢv`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 2.1 (the
space `W`). -/
def MemNeumannH2 (Ω : Set (E d)) (v : E d → ℝ) : Prop :=
  MemLp v 2 (volume.restrict Ω) ∧
    ∃ (Dv : Fin d → E d → ℝ) (D2v : Fin d → Fin d → E d → ℝ),
      (∀ i, MemLp (Dv i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i v (Dv i)) ∧
      (∀ i j, MemLp (D2v i j) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω j (Dv i) (D2v i j)) ∧
      ∀ η : E d → ℝ, IsTestFunctionOn univ η →
        ∫ x in Ω, ((∑ i, D2v i i x) * η x + ∑ i, Dv i x * partialDeriv i η x) = 0

/-! ### The model -/

/-- **Data of the lactate–damage tumour model.** The domain `Ω` (`dom`), the horizon `T`, the
carrying capacity `N`, the proliferation and death rates `p(σ, z)`, `g(σ, z)`, the lactate uptake
coefficients `k₁(φ, z)`, `k₂(φ, z)`, the lactate source `S(φ, z)`, the viscosity tensor `𝔸`, the
elasticity tensor `𝔹(φ, z)`, the body force `f(t, x) ∈ ℝᵈ`, the convex potential
`β̂ : ℝ → [0, ∞]`, the concave perturbation `π̂`, the damage source `ι(t, x)`, the damage
production `Ψ(x, φ, ε)`, the boundary lactate `σ_Γ(t, x)` with its bound `M₀`, and the initial
data `φ₀, σ₀, u₀, z₀`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, system
(1.1)–(1.3). -/
structure Model (d : ℕ) where
  /-- The domain `Ω`. -/
  dom : C2Domain d
  /-- The treatment horizon `T`. -/
  T : ℝ
  /-- The carrying capacity `N`. -/
  N : ℝ
  /-- The proliferation rate `p(σ, z)`. -/
  p : ℝ → ℝ → ℝ
  /-- The death rate `g(σ, z)`. -/
  g : ℝ → ℝ → ℝ
  /-- The uptake coefficient `k₁(φ, z)`. -/
  k₁ : ℝ → ℝ → ℝ
  /-- The uptake coefficient `k₂(φ, z)`. -/
  k₂ : ℝ → ℝ → ℝ
  /-- The lactate source `S(φ, z)`. -/
  S : ℝ → ℝ → ℝ
  /-- The viscosity tensor `𝔸`. -/
  A : Fin d → Fin d → Fin d → Fin d → ℝ
  /-- The elasticity tensor `𝔹(φ, z)`. -/
  B : ℝ → ℝ → Fin d → Fin d → Fin d → Fin d → ℝ
  /-- The body force `f(t, x)`. -/
  f : ℝ → E d → Fin d → ℝ
  /-- The convex potential `β̂`. -/
  βhat : ℝ → ℝ≥0∞
  /-- The concave perturbation `π̂`. -/
  πhat : ℝ → ℝ
  /-- The damage source `ι(t, x)`. -/
  ι : ℝ → E d → ℝ
  /-- The damage production `Ψ(x, φ, ε)`. -/
  Ψ : E d × ℝ × (Fin d → Fin d → ℝ) → ℝ
  /-- The boundary lactate concentration `σ_Γ(t, x)`. -/
  σΓ : ℝ → E d → ℝ
  /-- The bound `M₀` of the boundary and initial lactate. -/
  M₀ : ℝ
  /-- The initial tumour density `φ₀`. -/
  φ₀ : E d → ℝ
  /-- The initial lactate concentration `σ₀`. -/
  σ₀ : E d → ℝ
  /-- The initial displacement `u₀`. -/
  u₀ : E d → Fin d → ℝ
  /-- The initial damage `z₀`. -/
  z₀ : E d → ℝ

namespace Model

variable (P : Model d)

/-- **Derivative of the convex potential.** `β(r) = β̂'(r)`, the derivative of `r ↦ β̂(r)` read
as a real number (Lean's `deriv`, `0` where that function is not differentiable).

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, hypothesis (H4). -/
noncomputable def beta (r : ℝ) : ℝ := deriv (fun s => (P.βhat s).toReal) r

/-- **Derivative of the concave perturbation.** `π(r) = π̂'(r)`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, hypothesis (H5). -/
noncomputable def perturb (r : ℝ) : ℝ := deriv P.πhat r

/-- **Lactate uptake.** `K(φ, σ, z) = k₁(φ, z) σ / (k₂(φ, z) + σ)`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 1 (the
notation `K`). -/
noncomputable def uptake (φ σ z : ℝ) : ℝ := P.k₁ φ z * σ / (P.k₂ φ z + σ)

/-- **Tumour mass source.** `U(φ, σ, z, c) = (p(σ, z) - c) φ (1 - φ / N) - φ g(σ, z)`, at the
cytotoxic drug concentration `c`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 1 (the
notation `U`). -/
noncomputable def source (φ σ z c : ℝ) : ℝ := (P.p σ z - c) * φ * (1 - φ / P.N) - φ * P.g σ z

/-- **Hypotheses (H1)–(H9) of the lactate–damage model.**

* (H1) `N > 0`; `p, g ∈ C^{0,1}(ℝ²) ∩ C²(ℝ²)` with `0 ≤ p ≤ p*`, `0 ≤ g ≤ g*` for constants
  `p*, g* > 0`;
* (H2) `k₁, k₂, S ∈ C^{0,1}(ℝ²) ∩ C²(ℝ²)` with `0 ≤ k₁ ≤ k₁*`, `0 < k₂* ≤ k₂ ≤ k₂^*`,
  `0 ≤ S ≤ S*`;
* (H3) `𝔸` constant, symmetric and strictly positive definite; each coefficient of `𝔹` Lipschitz
  and `C²` on `ℝ²`, the coefficients bounded, `𝔹(a, b)` symmetric and positive definite;
  `f ∈ L^∞(0, T; L²(Ω)^d)`;
* (H4) `β̂ : ℝ → [0, ∞]` lower semicontinuous and convex, finite and `C³` on `(0, 1)`, with
  `β = β̂'` tending to `-∞` at `0⁺` and to `+∞` at `1⁻`;
* (H5) `π̂ ∈ C¹(ℝ) ∩ C³(0, 1)` concave with `π = π̂'` Lipschitz;
* (H6) `ι ∈ L^∞(Q) ∩ H¹(0, T; L²(Ω))`;
* (H7) `Ψ ∈ W^{2,∞}(Ω × ℝ × ℝ^{d×d})`, through its `C^{1,1}` representative: `C¹` on
  `Ω × ℝ × ℝ^{d×d}` with bounded values, bounded and Lipschitz derivative; and
  `|Ψ(x, φ₁, ε₁) - Ψ(x, φ₂, ε₂)| ≤ C_Ψ (|φ₁ - φ₂| + |ε₁ - ε₂|)` for `x ∈ Ω`;
* (H8) `σ_Γ ∈ L²(0, T; L²(∂Ω))` with `0 ≤ σ_Γ ≤ M₀`, `M₀ > 0`;
* (H9) `φ₀ ∈ W` with `0 ≤ φ₀ ≤ N`; `σ₀ ∈ L²(Ω)` with `0 ≤ σ₀ ≤ M₀`;
  `u₀ ∈ H²(Ω)^d ∩ H¹₀(Ω)^d`; `z₀ ∈ W` with `0 < ess inf z₀` and `ess sup z₀ < 1`.

Also `T > 0` and `d ∈ {2, 3}`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 2.2,
hypotheses (H1)–(H9). -/
structure Hypotheses : Prop where
  dim : d = 2 ∨ d = 3
  T_pos : 0 < P.T
  N_pos : 0 < P.N
  p_lipschitz : ∃ K, LipschitzWith K (Function.uncurry P.p)
  p_contDiff : ContDiff ℝ 2 (Function.uncurry P.p)
  p_bounds : ∃ c > 0, ∀ a b, 0 ≤ P.p a b ∧ P.p a b ≤ c
  g_lipschitz : ∃ K, LipschitzWith K (Function.uncurry P.g)
  g_contDiff : ContDiff ℝ 2 (Function.uncurry P.g)
  g_bounds : ∃ c > 0, ∀ a b, 0 ≤ P.g a b ∧ P.g a b ≤ c
  k₁_lipschitz : ∃ K, LipschitzWith K (Function.uncurry P.k₁)
  k₁_contDiff : ContDiff ℝ 2 (Function.uncurry P.k₁)
  k₁_bounds : ∃ c, ∀ a b, 0 ≤ P.k₁ a b ∧ P.k₁ a b ≤ c
  k₂_lipschitz : ∃ K, LipschitzWith K (Function.uncurry P.k₂)
  k₂_contDiff : ContDiff ℝ 2 (Function.uncurry P.k₂)
  k₂_bounds : ∃ c₁ c₂, 0 < c₁ ∧ ∀ a b, c₁ ≤ P.k₂ a b ∧ P.k₂ a b ≤ c₂
  S_lipschitz : ∃ K, LipschitzWith K (Function.uncurry P.S)
  S_contDiff : ContDiff ℝ 2 (Function.uncurry P.S)
  S_bounds : ∃ c, ∀ a b, 0 ≤ P.S a b ∧ P.S a b ≤ c
  A_symm : IsSymmetricTensor P.A
  A_posDef : IsStrictlyPosDefTensor P.A
  B_lipschitz : ∀ i j k l, ∃ K, LipschitzWith K (fun y : ℝ × ℝ => P.B y.1 y.2 i j k l)
  B_contDiff : ∀ i j k l, ContDiff ℝ 2 (fun y : ℝ × ℝ => P.B y.1 y.2 i j k l)
  B_bounded : ∃ c, ∀ a b i j k l, |P.B a b i j k l| ≤ c
  B_symm : ∀ a b, IsSymmetricTensor (P.B a b)
  B_posDef : ∀ a b, IsPosDefTensor (P.B a b)
  f_measurable : ∀ i, AEStronglyMeasurable (fun y : ℝ × E d => P.f y.1 y.2 i)
    (volume.restrict (P.dom.cylinder P.T))
  f_bounded : ∀ i, P.dom.linftyL2 P.T (fun t x => P.f t x i) < ⊤
  βhat_lsc : LowerSemicontinuous P.βhat
  βhat_convex : ConvexOn ℝ≥0 univ P.βhat
  βhat_lt_top : ∀ r ∈ Ioo (0 : ℝ) 1, P.βhat r < ⊤
  βhat_contDiffOn : ContDiffOn ℝ 3 (fun r => (P.βhat r).toReal) (Ioo 0 1)
  beta_tendsto_zero : Tendsto P.beta (𝓝[>] 0) atBot
  beta_tendsto_one : Tendsto P.beta (𝓝[<] 1) atTop
  πhat_contDiff : ContDiff ℝ 1 P.πhat
  πhat_contDiffOn : ContDiffOn ℝ 3 P.πhat (Ioo 0 1)
  πhat_concave : ConcaveOn ℝ univ P.πhat
  perturb_lipschitz : ∃ K, LipschitzWith K P.perturb
  ι_memLp_top : MemLp (Function.uncurry P.ι) ⊤ (volume.restrict (P.dom.cylinder P.T))
  ι_H1 : ∃ (ι₀ : E d → ℝ) (ιt : ℝ → E d → ℝ), MemLp ι₀ 2 (volume.restrict P.dom.carrier) ∧
    MemLp (Function.uncurry ιt) 2 (volume.restrict (P.dom.cylinder P.T)) ∧
    ∀ᵐ y ∂(volume.restrict (P.dom.cylinder P.T)), P.ι y.1 y.2 = ι₀ y.2 + ∫ s in Ioc 0 y.1, ιt s y.2
  Ψ_contDiffOn : ContDiffOn ℝ 1 P.Ψ (P.dom.carrier ×ˢ univ)
  Ψ_bounded : ∃ c, ∀ y ∈ P.dom.carrier ×ˢ (univ : Set (ℝ × (Fin d → Fin d → ℝ))), |P.Ψ y| ≤ c
  Ψ_fderiv_bounded : ∃ c,
    ∀ y ∈ P.dom.carrier ×ˢ (univ : Set (ℝ × (Fin d → Fin d → ℝ))), ‖fderiv ℝ P.Ψ y‖ ≤ c
  Ψ_fderiv_lipschitz : ∃ K, LipschitzOnWith K (fderiv ℝ P.Ψ) (P.dom.carrier ×ˢ univ)
  Ψ_lipschitz : ∃ C > 0, ∀ x ∈ P.dom.carrier, ∀ (r₁ r₂ : ℝ) (e₁ e₂ : Fin d → Fin d → ℝ),
    |P.Ψ (x, r₁, e₁) - P.Ψ (x, r₂, e₂)| ≤ C * (|r₁ - r₂| + ‖e₁ - e₂‖)
  M₀_pos : 0 < P.M₀
  σΓ_memLp : MemLp (Function.uncurry P.σΓ) 2 ((volume.restrict (Ioo 0 P.T)).prod P.dom.surface)
  σΓ_bounds : ∀ᵐ y ∂((volume.restrict (Ioo 0 P.T)).prod P.dom.surface),
    0 ≤ P.σΓ y.1 y.2 ∧ P.σΓ y.1 y.2 ≤ P.M₀
  φ₀_mem : MemNeumannH2 P.dom.carrier P.φ₀
  φ₀_bounds : ∀ᵐ x ∂(volume.restrict P.dom.carrier), 0 ≤ P.φ₀ x ∧ P.φ₀ x ≤ P.N
  σ₀_memLp : MemLp P.σ₀ 2 (volume.restrict P.dom.carrier)
  σ₀_bounds : ∀ᵐ x ∂(volume.restrict P.dom.carrier), 0 ≤ P.σ₀ x ∧ P.σ₀ x ≤ P.M₀
  u₀_mem : ∀ i, MemH2 P.dom.carrier (fun x => P.u₀ x i) ∧
    MemH10On P.dom.carrier (fun x => P.u₀ x i)
  z₀_mem : MemNeumannH2 P.dom.carrier P.z₀
  z₀_bounds : ∃ a b : ℝ, 0 < a ∧ b < 1 ∧
    ∀ᵐ x ∂(volume.restrict P.dom.carrier), a ≤ P.z₀ x ∧ P.z₀ x ≤ b

/-! ### Controls -/

/-- **Bounded control.** A pair `χ = (χ₁, χ₂)` of functions on `Q` with
`χ₁ ∈ L²(0, T; H¹(Ω))`, `‖χ₁‖²_{L²(0,T;H¹(Ω))} = ∫_Q (χ₁² + |∇χ₁|²) ≤ R²`, `χ₂` measurable on
`Q`, and `|χ₁| ≤ R`, `|χ₂| ≤ R` almost everywhere in `Q`. A bounded set of
`U = [L²(0, T; H¹(Ω)) ∩ L^∞(Q)] × L^∞(Q)` is encoded as the controls with `ControlBound R` for
one `R`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 1 (the
spaces `U` and `U_R`). -/
def ControlBound (R : ℝ) (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) : Prop :=
  (∃ Dχ : Fin d → ℝ → E d → ℝ, (∀ i, P.dom.IsSliceDeriv P.T i χ.1 (Dχ i)) ∧
      ∫ y in P.dom.cylinder P.T, (χ.1 y.1 y.2 ^ 2 + ∑ i, Dχ i y.1 y.2 ^ 2) ≤ R ^ 2) ∧
    AEStronglyMeasurable (Function.uncurry χ.2) (volume.restrict (P.dom.cylinder P.T)) ∧
    ∀ᵐ y ∂(volume.restrict (P.dom.cylinder P.T)), |χ.1 y.1 y.2| ≤ R ∧ |χ.2 y.1 y.2| ≤ R

/-- **Control space `U`.** `χ ∈ U = [L²(0, T; H¹(Ω)) ∩ L^∞(Q)] × L^∞(Q)`: `ControlBound R χ` for
some `R`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 1 (the
space `U`). -/
def IsControl (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) : Prop := ∃ R, P.ControlBound R χ

/-- **Distance of controls in `L²(Q)`.** `‖χ₁ - χ₁'‖_{L²(Q)} + ‖χ₂ - χ₂'‖_{L²(Q)}`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Theorem 2.6 (iii)
(the norm `‖χ - χ̄‖_{L²(Q)}`). -/
noncomputable def controlDist (χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) : ℝ≥0∞ :=
  P.dom.l2Q P.T (χ.1 - χ'.1) + P.dom.l2Q P.T (χ.2 - χ'.2)

end Model

/-- **Admissible-set data.** The constant `C_ad` and the thresholds
`χ̲₁, χ̄₁, χ̲₂, χ̄₂` of the admissible controls.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 1 (the set
`U_ad`). -/
structure AdmissibleData (d : ℕ) where
  /-- The bound `C_ad` of `‖χ₁‖_{L²(0,T;H¹(Ω))}`. -/
  Cad : ℝ
  /-- The lower threshold `χ̲₁`. -/
  lo₁ : ℝ → E d → ℝ
  /-- The upper threshold `χ̄₁`. -/
  hi₁ : ℝ → E d → ℝ
  /-- The lower threshold `χ̲₂`. -/
  lo₂ : ℝ → E d → ℝ
  /-- The upper threshold `χ̄₂`. -/
  hi₂ : ℝ → E d → ℝ

namespace AdmissibleData

variable (P : Model d) (Ad : AdmissibleData d)

/-- **Admissible controls `U_ad = U¹_ad × U²_ad`.** The pairs `(χ₁, χ₂)` with
`χ₁ ∈ L²(0, T; H¹(Ω)) ∩ L^∞(Q)`, `‖χ₁‖_{L²(0,T;H¹(Ω))} ≤ C_ad` (that is,
`∫_Q (χ₁² + |∇χ₁|²) ≤ C_ad²`), `χ₂ ∈ L^∞(Q)`, `χ̲₁ ≤ χ₁ ≤ χ̄₁` and `χ̲₂ ≤ χ₂ ≤ χ̄₂` almost
everywhere in `Q`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 1 (the sets
`U¹_ad`, `U²_ad`). -/
def admissible : Set ((ℝ → E d → ℝ) × (ℝ → E d → ℝ)) :=
  {χ | (∃ Dχ : Fin d → ℝ → E d → ℝ, (∀ i, P.dom.IsSliceDeriv P.T i χ.1 (Dχ i)) ∧
        ∫ y in P.dom.cylinder P.T, (χ.1 y.1 y.2 ^ 2 + ∑ i, Dχ i y.1 y.2 ^ 2) ≤ Ad.Cad ^ 2) ∧
      MemLp (Function.uncurry χ.1) ⊤ (volume.restrict (P.dom.cylinder P.T)) ∧
      MemLp (Function.uncurry χ.2) ⊤ (volume.restrict (P.dom.cylinder P.T)) ∧
      ∀ᵐ y ∂(volume.restrict (P.dom.cylinder P.T)),
        Ad.lo₁ y.1 y.2 ≤ χ.1 y.1 y.2 ∧ χ.1 y.1 y.2 ≤ Ad.hi₁ y.1 y.2 ∧
        Ad.lo₂ y.1 y.2 ≤ χ.2 y.1 y.2 ∧ χ.2 y.1 y.2 ≤ Ad.hi₂ y.1 y.2}

/-- **Hypotheses on the admissible set.** `C_ad > 0`, the four thresholds lie in `L^∞(Q)`, and
`U_ad` is nonempty.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 1. -/
structure Hypotheses : Prop where
  Cad_pos : 0 < Ad.Cad
  lo₁_mem : MemLp (Function.uncurry Ad.lo₁) ⊤ (volume.restrict (P.dom.cylinder P.T))
  hi₁_mem : MemLp (Function.uncurry Ad.hi₁) ⊤ (volume.restrict (P.dom.cylinder P.T))
  lo₂_mem : MemLp (Function.uncurry Ad.lo₂) ⊤ (volume.restrict (P.dom.cylinder P.T))
  hi₂_mem : MemLp (Function.uncurry Ad.hi₂) ⊤ (volume.restrict (P.dom.cylinder P.T))
  nonempty : (Ad.admissible P).Nonempty

end AdmissibleData

/-! ### States and weak solutions -/

/-- **State with its weak derivatives.** The tumour density `φ` with time derivative `φt`,
gradient `Dφ` and second derivatives `D2φ` (`D2φ i j = ∂ⱼ∂ᵢφ`); the lactate `σ` with gradient
`Dσ` and boundary trace `σb`; the displacement `u` with velocity `w = ∂ₜu` and gradients
`Du i j = ∂ⱼuᵢ`, `Dw i j = ∂ⱼwᵢ`; the damage `z` with `zt`, `Dz`, `D2z`. All are functions of
`(t, x)`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Definition 2.5. -/
structure State (d : ℕ) where
  /-- Tumour cell density `φ`. -/
  φ : ℝ → E d → ℝ
  /-- `∂ₜφ`. -/
  φt : ℝ → E d → ℝ
  /-- `∂ᵢφ`. -/
  Dφ : Fin d → ℝ → E d → ℝ
  /-- `∂ⱼ∂ᵢφ`. -/
  D2φ : Fin d → Fin d → ℝ → E d → ℝ
  /-- Lactate concentration `σ`. -/
  σ : ℝ → E d → ℝ
  /-- `∂ᵢσ`. -/
  Dσ : Fin d → ℝ → E d → ℝ
  /-- Boundary trace of `σ`. -/
  σb : ℝ → E d → ℝ
  /-- Displacement `u`. -/
  u : ℝ → E d → Fin d → ℝ
  /-- Velocity `w = ∂ₜu`. -/
  w : ℝ → E d → Fin d → ℝ
  /-- `∂ⱼuᵢ`. -/
  Du : Fin d → Fin d → ℝ → E d → ℝ
  /-- `∂ⱼwᵢ`. -/
  Dw : Fin d → Fin d → ℝ → E d → ℝ
  /-- Damage `z`. -/
  z : ℝ → E d → ℝ
  /-- `∂ₜz`. -/
  zt : ℝ → E d → ℝ
  /-- `∂ᵢz`. -/
  Dz : Fin d → ℝ → E d → ℝ
  /-- `∂ⱼ∂ᵢz`. -/
  D2z : Fin d → Fin d → ℝ → E d → ℝ

namespace State

variable (s : State d)

/-- **Strain of the displacement.** `ε(u)(t, x)ᵢⱼ = (∂ⱼuᵢ + ∂ᵢuⱼ) / 2`, from the gradient field
`Du`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, system (1.1). -/
noncomputable def strain (t : ℝ) (x : E d) : Fin d → Fin d → ℝ :=
  symPart fun i j => s.Du i j t x

/-- **Strain rate.** `ε(∂ₜu)(t, x)ᵢⱼ = (∂ⱼwᵢ + ∂ᵢwⱼ) / 2`, from the gradient field `Dw` of the
velocity.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, system (1.1). -/
noncomputable def strainRate (t : ℝ) (x : E d) : Fin d → Fin d → ℝ :=
  symPart fun i j => s.Dw i j t x

end State

namespace Model

variable (P : Model d)

/-- **Weak solution of the state system (Definition 2.5).** For a control `χ = (χ₁, χ₂)`, the
state `s` satisfies:

* `φ ∈ H¹(0, T; L²(Ω)) ∩ L^∞(0, T; H¹(Ω)) ∩ L²(0, T; H²(Ω))` with `φ(0) = φ₀`, `0 ≤ φ ≤ N`, and
  `∫_Ω ∂ₜφ η + ∇φ · ∇η = ∫_Ω U(φ, σ, z, χ₁) η` for a.e. `t` and every test `η`;
* `σ ∈ L²(0, T; H¹(Ω))`, every slice `σ(t)` (`t ∈ [0, T]`) in `L²(Ω)`, `0 ≤ σ ≤ M` for some `M`,
  with boundary trace `σb ∈ L²((0, T) × ∂Ω)` (Gauss–Green:
  `∫_Ω σ div Φ + ∇σ · Φ = ∫_{∂Ω} σb Φ · ν` for a.e. `t` and test fields `Φ`), and, for every
  `t ∈ [0, T]` and test `η`, the time-integrated form of (2.26b) with `σ(0) = σ₀`:
  `∫_Ω σ(t) η - ∫_Ω σ₀ η + ∫₀ᵗ (∫_Ω ∇σ · ∇η + K η - χ₂ S η + ∫_{∂Ω} (σb - σ_Γ) η) = 0`;
* `u ∈ W^{1,∞}(0, T; H¹(Ω)^d)` with `u(0) = u₀`, velocity `w(t) ∈ H¹₀(Ω)^d` for a.e. `t`, and
  `∫_Ω [𝔸 ε(w) + 𝔹(φ, z) ε(u)] : ε(θ) = ∫_Ω f · θ` for a.e. `t` and `θ ∈ C_c^∞(Ω)^d`;
* `z ∈ H¹(0, T; L²(Ω)) ∩ L^∞(0, T; H¹(Ω)) ∩ L²(0, T; H²(Ω))` with `z(0) = z₀`, `0 < z < 1`,
  `β(z) ∈ L²(Q)`, and
  `∫_Ω ∂ₜz η + ∇z · ∇η + β(z) η + π(z) η = ∫_Ω (ι - Ψ(x, φ, ε(u))) η` for a.e. `t` and every
  test `η`.

Test functions `η`, `Φᵢ` are `C^∞` compactly supported on `ℝᵈ`; `θᵢ ∈ C_c^∞(Ω)`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Definition 2.5,
equations (2.26a)–(2.26d). -/
structure IsWeakSolution (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d) : Prop where
  φ_time : P.dom.IsTimePrimitive P.T P.φ₀ s.φt s.φ
  φ_grad : ∀ i, P.dom.IsSliceDeriv P.T i s.φ (s.Dφ i)
  φ_grad_bounded : ∀ i, P.dom.linftyL2 P.T (s.Dφ i) < ⊤
  φ_hess : ∀ i j, P.dom.IsSliceDeriv P.T j (s.Dφ i) (s.D2φ i j)
  φ_bounds : ∀ᵐ y ∂(volume.restrict (P.dom.cylinder P.T)), 0 ≤ s.φ y.1 y.2 ∧ s.φ y.1 y.2 ≤ P.N
  φ_eq : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ η : E d → ℝ, IsTestFunctionOn univ η →
    ∫ x in P.dom.carrier, (s.φt t x * η x + ∑ i, s.Dφ i t x * partialDeriv i η x) =
      ∫ x in P.dom.carrier, P.source (s.φ t x) (s.σ t x) (s.z t x) (χ.1 t x) * η x
  σ_grad : ∀ i, P.dom.IsSliceDeriv P.T i s.σ (s.Dσ i)
  σ_slice : ∀ t ∈ Icc 0 P.T, MemLp (s.σ t) 2 (volume.restrict P.dom.carrier)
  σ_bounds : ∃ M : ℝ, ∀ᵐ y ∂(volume.restrict (P.dom.cylinder P.T)),
    0 ≤ s.σ y.1 y.2 ∧ s.σ y.1 y.2 ≤ M
  σb_memLp : MemLp (Function.uncurry s.σb) 2 ((volume.restrict (Ioo 0 P.T)).prod P.dom.surface)
  σb_trace : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ Φ : Fin d → E d → ℝ,
    (∀ i, IsTestFunctionOn univ (Φ i)) →
      ∫ x in P.dom.carrier, (s.σ t x * ∑ i, partialDeriv i (Φ i) x + ∑ i, s.Dσ i t x * Φ i x) =
        ∫ x, s.σb t x * ∑ i, Φ i x * P.dom.normal x i ∂P.dom.surface
  σ_eq : ∀ t ∈ Icc 0 P.T, ∀ η : E d → ℝ, IsTestFunctionOn univ η →
    (∫ x in P.dom.carrier, s.σ t x * η x) - (∫ x in P.dom.carrier, P.σ₀ x * η x) +
      ∫ τ in Ioc 0 t, ((∫ x in P.dom.carrier, (∑ i, s.Dσ i τ x * partialDeriv i η x +
          P.uptake (s.φ τ x) (s.σ τ x) (s.z τ x) * η x -
          χ.2 τ x * P.S (s.φ τ x) (s.z τ x) * η x)) +
        ∫ x, (s.σb τ x - P.σΓ τ x) * η x ∂P.dom.surface) = 0
  u_time : ∀ i, P.dom.IsTimePrimitive P.T (fun x => P.u₀ x i) (fun t x => s.w t x i)
    (fun t x => s.u t x i)
  u_grad : ∀ i j, P.dom.IsSliceDeriv P.T j (fun t x => s.u t x i) (s.Du i j)
  w_grad : ∀ i j, P.dom.IsSliceDeriv P.T j (fun t x => s.w t x i) (s.Dw i j)
  u_bounded : ∀ i, P.dom.linftyL2 P.T (fun t x => s.u t x i) < ⊤ ∧
    P.dom.linftyL2 P.T (fun t x => s.w t x i) < ⊤ ∧
    ∀ j, P.dom.linftyL2 P.T (s.Du i j) < ⊤ ∧ P.dom.linftyL2 P.T (s.Dw i j) < ⊤
  w_dirichlet : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ i,
    MemH10On P.dom.carrier (fun x => s.w t x i)
  u_eq : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ Θ : Fin d → E d → ℝ,
    (∀ i, IsTestFunctionOn P.dom.carrier (Θ i)) →
      ∫ x in P.dom.carrier, frob (tensorApply P.A (s.strainRate t x) +
          tensorApply (P.B (s.φ t x) (s.z t x)) (s.strain t x))
        (symPart fun i j => partialDeriv j (Θ i) x) =
      ∫ x in P.dom.carrier, ∑ i, P.f t x i * Θ i x
  z_time : P.dom.IsTimePrimitive P.T P.z₀ s.zt s.z
  z_grad : ∀ i, P.dom.IsSliceDeriv P.T i s.z (s.Dz i)
  z_grad_bounded : ∀ i, P.dom.linftyL2 P.T (s.Dz i) < ⊤
  z_hess : ∀ i j, P.dom.IsSliceDeriv P.T j (s.Dz i) (s.D2z i j)
  z_bounds : ∀ᵐ y ∂(volume.restrict (P.dom.cylinder P.T)), 0 < s.z y.1 y.2 ∧ s.z y.1 y.2 < 1
  beta_memLp : MemLp (fun y : ℝ × E d => P.beta (s.z y.1 y.2)) 2
    (volume.restrict (P.dom.cylinder P.T))
  z_eq : ∀ᵐ t ∂(volume.restrict (Ioo 0 P.T)), ∀ η : E d → ℝ, IsTestFunctionOn univ η →
    ∫ x in P.dom.carrier, (s.zt t x * η x + ∑ i, s.Dz i t x * partialDeriv i η x +
        P.beta (s.z t x) * η x + P.perturb (s.z t x) * η x) =
      ∫ x in P.dom.carrier, (P.ι t x - P.Ψ (x, s.φ t x, s.strain t x)) * η x

/-- **Norms of the energy estimate (2.27).** With further weak derivatives `∂ᵢ∂ₜφ`, `∂ₖ∂ⱼ∂ᵢφ`,
`∂ᵢ∂ₜz`, `∂ₖ∂ⱼuᵢ`, `∂ₖ∂ⱼwᵢ` in `L²(Q)`, every norm of (2.27) is at most `C`:
`‖φ‖_{H¹(0,T;H¹) ∩ L^∞(0,T;H²) ∩ L²(0,T;H³)}`, `‖σ‖_{L^∞(0,T;L²) ∩ L²(0,T;H¹)}` and
`‖∂ₜσ‖_{L²(0,T;H¹(Ω)')}` (as `|∫_Q σ ∂ₜψ| ≤ C (∫_Q ψ² + |∇ψ|²)^{1/2}` for `C^∞` compactly
supported `ψ` on `(0, T) × ℝᵈ`), `‖u‖_{W^{1,∞}(0,T;H²)}` and `‖z‖_{H¹(0,T;H¹) ∩ L^∞(0,T;H²)}`,
each component norm separately.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Theorem 2.6,
estimate (2.27). -/
def EnergyBound (C : ℝ) (s : State d) : Prop :=
  ∃ (Dφt : Fin d → ℝ → E d → ℝ) (D3φ : Fin d → Fin d → Fin d → ℝ → E d → ℝ)
    (Dzt : Fin d → ℝ → E d → ℝ) (D2u D2w : Fin d → Fin d → Fin d → ℝ → E d → ℝ),
    (∀ i, P.dom.IsSliceDeriv P.T i s.φt (Dφt i)) ∧
    (∀ i j k, P.dom.IsSliceDeriv P.T k (s.D2φ i j) (D3φ i j k)) ∧
    (∀ i, P.dom.IsSliceDeriv P.T i s.zt (Dzt i)) ∧
    (∀ i j k, P.dom.IsSliceDeriv P.T k (s.Du i j) (D2u i j k)) ∧
    (∀ i j k, P.dom.IsSliceDeriv P.T k (s.Dw i j) (D2w i j k)) ∧
    -- `φ ∈ H¹(0, T; H¹) ∩ L^∞(0, T; H²) ∩ L²(0, T; H³)`
    (P.dom.l2Q P.T s.φ ≤ ENNReal.ofReal C ∧ P.dom.l2Q P.T s.φt ≤ ENNReal.ofReal C ∧
      P.dom.linftyL2 P.T s.φ ≤ ENNReal.ofReal C ∧
      ∀ i, P.dom.l2Q P.T (s.Dφ i) ≤ ENNReal.ofReal C ∧ P.dom.l2Q P.T (Dφt i) ≤ ENNReal.ofReal C ∧
        P.dom.linftyL2 P.T (s.Dφ i) ≤ ENNReal.ofReal C ∧
        ∀ j, P.dom.linftyL2 P.T (s.D2φ i j) ≤ ENNReal.ofReal C ∧
          ∀ k, P.dom.l2Q P.T (D3φ i j k) ≤ ENNReal.ofReal C) ∧
    -- `σ ∈ H¹(0, T; V') ∩ L^∞(0, T; L²) ∩ L²(0, T; H¹)`
    (P.dom.linftyL2 P.T s.σ ≤ ENNReal.ofReal C ∧ P.dom.l2Q P.T s.σ ≤ ENNReal.ofReal C ∧
      (∀ i, P.dom.l2Q P.T (s.Dσ i) ≤ ENNReal.ofReal C) ∧
      ∀ ψ : ℝ × E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Ioo 0 P.T ×ˢ univ →
        |∫ y in P.dom.cylinder P.T, s.σ y.1 y.2 * fderiv ℝ ψ y (1, 0)| ≤
          C * Real.sqrt (∫ y in P.dom.cylinder P.T,
            (ψ y ^ 2 + ∑ i, fderiv ℝ ψ y (0, EuclideanSpace.single i 1) ^ 2))) ∧
    -- `u ∈ W^{1,∞}(0, T; H²)`
    (∀ i, P.dom.linftyL2 P.T (fun t x => s.u t x i) ≤ ENNReal.ofReal C ∧
      P.dom.linftyL2 P.T (fun t x => s.w t x i) ≤ ENNReal.ofReal C ∧
      ∀ j, P.dom.linftyL2 P.T (s.Du i j) ≤ ENNReal.ofReal C ∧
        P.dom.linftyL2 P.T (s.Dw i j) ≤ ENNReal.ofReal C ∧
        ∀ k, P.dom.linftyL2 P.T (D2u i j k) ≤ ENNReal.ofReal C ∧
          P.dom.linftyL2 P.T (D2w i j k) ≤ ENNReal.ofReal C) ∧
    -- `z ∈ H¹(0, T; H¹) ∩ L^∞(0, T; H²)`
    (P.dom.l2Q P.T s.z ≤ ENNReal.ofReal C ∧ P.dom.l2Q P.T s.zt ≤ ENNReal.ofReal C ∧
      P.dom.linftyL2 P.T s.z ≤ ENNReal.ofReal C ∧
      ∀ i, P.dom.l2Q P.T (s.Dz i) ≤ ENNReal.ofReal C ∧ P.dom.l2Q P.T (Dzt i) ≤ ENNReal.ofReal C ∧
        P.dom.linftyL2 P.T (s.Dz i) ≤ ENNReal.ofReal C ∧
        ∀ j, P.dom.linftyL2 P.T (s.D2z i j) ≤ ENNReal.ofReal C)

/-- **Norms of the continuous-dependence inequality.** For two states `s, s'` and the bound
`δ = C ‖χ - χ'‖_{L²(Q)}` (`controlDist`): `‖φ - φ'‖_{L^∞(0,T;L²) ∩ L²(0,T;H¹)} ≤ δ`, the same for
`σ - σ'` and `z - z'`, and `‖u - u'‖_{H¹(0,T;H¹)} ≤ δ` (through `u - u'`, `w - w'` and their
gradients in `L²(Q)`), each component norm separately.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Theorem 2.6 (iii). -/
def DifferenceBound (C : ℝ) (χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s s' : State d) : Prop :=
  let δ := ENNReal.ofReal C * P.controlDist χ χ'
  (P.dom.linftyL2 P.T (s.φ - s'.φ) ≤ δ ∧ P.dom.l2Q P.T (s.φ - s'.φ) ≤ δ ∧
      ∀ i, P.dom.l2Q P.T (s.Dφ i - s'.Dφ i) ≤ δ) ∧
    (P.dom.linftyL2 P.T (s.σ - s'.σ) ≤ δ ∧ P.dom.l2Q P.T (s.σ - s'.σ) ≤ δ ∧
      ∀ i, P.dom.l2Q P.T (s.Dσ i - s'.Dσ i) ≤ δ) ∧
    (∀ i, P.dom.l2Q P.T (fun t x => s.u t x i - s'.u t x i) ≤ δ ∧
      P.dom.l2Q P.T (fun t x => s.w t x i - s'.w t x i) ≤ δ ∧
      ∀ j, P.dom.l2Q P.T (s.Du i j - s'.Du i j) ≤ δ ∧ P.dom.l2Q P.T (s.Dw i j - s'.Dw i j) ≤ δ) ∧
    (P.dom.linftyL2 P.T (s.z - s'.z) ≤ δ ∧ P.dom.l2Q P.T (s.z - s'.z) ≤ δ ∧
      ∀ i, P.dom.l2Q P.T (s.Dz i - s'.Dz i) ≤ δ)

end Model

/-! ### The cost functional -/

/-- **Data of the cost functional.** The weights `α₁, …, α₉`, the targets `φ_Q, σ_Q, z_Q` on `Q`
and `φ_Ω, σ_Ω` on `Ω`, and the stress weight `γ(x, φ)`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, equation (1.4). -/
structure CostData (d : ℕ) where
  /-- Weight `α₁`. -/
  α₁ : ℝ
  /-- Weight `α₂`. -/
  α₂ : ℝ
  /-- Weight `α₃`. -/
  α₃ : ℝ
  /-- Weight `α₄`. -/
  α₄ : ℝ
  /-- Weight `α₅`. -/
  α₅ : ℝ
  /-- Weight `α₆`. -/
  α₆ : ℝ
  /-- Weight `α₇`. -/
  α₇ : ℝ
  /-- Weight `α₈`. -/
  α₈ : ℝ
  /-- Weight `α₉`. -/
  α₉ : ℝ
  /-- Target tumour evolution `φ_Q`. -/
  φQ : ℝ → E d → ℝ
  /-- Target lactate evolution `σ_Q`. -/
  σQ : ℝ → E d → ℝ
  /-- Target damage evolution `z_Q`. -/
  zQ : ℝ → E d → ℝ
  /-- Target final tumour `φ_Ω`. -/
  φΩ : E d → ℝ
  /-- Target final lactate `σ_Ω`. -/
  σΩ : E d → ℝ
  /-- Stress weight `γ(x, φ)`. -/
  γ : E d → ℝ → ℝ

/-- **Hypotheses (H10)–(H12) on the cost.** (H10) the weights are nonnegative and not all zero;
(H11) `φ_Q, σ_Q, z_Q ∈ L²(Q)` and `φ_Ω, σ_Ω ∈ L²(Ω)`; (H12) `γ : Ω × ℝ → [0, ∞)` is
Carathéodory (measurable in `x` for each `φ`) with `γ(x, ·) ∈ C¹(ℝ)` for a.e. `x`, and
`|γ(x, φ)| + |∂_φ γ(x, φ)| ≤ C_γ` for a.e. `x ∈ Ω` and `φ ∈ [0, N]`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 2.2,
hypotheses (H10)–(H12). -/
structure CostData.Hypotheses (P : Model d) (Cd : CostData d) : Prop where
  α_nonneg : 0 ≤ Cd.α₁ ∧ 0 ≤ Cd.α₂ ∧ 0 ≤ Cd.α₃ ∧ 0 ≤ Cd.α₄ ∧ 0 ≤ Cd.α₅ ∧ 0 ≤ Cd.α₆ ∧
    0 ≤ Cd.α₇ ∧ 0 ≤ Cd.α₈ ∧ 0 ≤ Cd.α₉
  α_ne_zero : Cd.α₁ ≠ 0 ∨ Cd.α₂ ≠ 0 ∨ Cd.α₃ ≠ 0 ∨ Cd.α₄ ≠ 0 ∨ Cd.α₅ ≠ 0 ∨ Cd.α₆ ≠ 0 ∨
    Cd.α₇ ≠ 0 ∨ Cd.α₈ ≠ 0 ∨ Cd.α₉ ≠ 0
  φQ_mem : MemLp (Function.uncurry Cd.φQ) 2 (volume.restrict (P.dom.cylinder P.T))
  σQ_mem : MemLp (Function.uncurry Cd.σQ) 2 (volume.restrict (P.dom.cylinder P.T))
  zQ_mem : MemLp (Function.uncurry Cd.zQ) 2 (volume.restrict (P.dom.cylinder P.T))
  φΩ_mem : MemLp Cd.φΩ 2 (volume.restrict P.dom.carrier)
  σΩ_mem : MemLp Cd.σΩ 2 (volume.restrict P.dom.carrier)
  γ_nonneg : ∀ x ∈ P.dom.carrier, ∀ r, 0 ≤ Cd.γ x r
  γ_measurable : ∀ r, AEStronglyMeasurable (fun x => Cd.γ x r) (volume.restrict P.dom.carrier)
  γ_contDiff : ∀ᵐ x ∂(volume.restrict P.dom.carrier), ContDiff ℝ 1 (Cd.γ x)
  γ_bound : ∃ c > 0, ∀ᵐ x ∂(volume.restrict P.dom.carrier), ∀ r ∈ Icc 0 P.N,
    |Cd.γ x r| + |deriv (Cd.γ x) r| ≤ c

namespace Model

variable (P : Model d)

/-- **Tracking cost (1.4).** For a state `s` and a control `χ`,
`𝒥 = α₁/2 ‖φ - φ_Q‖²_{L²(Q)} + α₂/2 ‖φ(T) - φ_Ω‖²_{L²(Ω)} + α₃ ∫_Ω φ(T)
  + α₄/2 ‖σ - σ_Q‖²_{L²(Q)} + α₅/2 ‖σ(T) - σ_Ω‖²_{L²(Ω)} + α₆/2 ∫_Q γ(x, φ) ε(u) : ε(u)
  + α₇/2 ‖z - z_Q‖²_{L²(Q)} + α₈ ∫_Ω z(T) + α₉/2 ∫_Q (χ₁² + χ₂²)`,
where `φ(T), σ(T), z(T)` are the slices of the state at `t = T` and
`‖√γ(φ) ε(u)‖² = ∫_Q γ(x, φ) ε(u) : ε(u)`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, equation (1.4). -/
noncomputable def cost (Cd : CostData d) (s : State d)
    (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) : ℝ :=
  Cd.α₁ / 2 * (∫ y in P.dom.cylinder P.T, (s.φ y.1 y.2 - Cd.φQ y.1 y.2) ^ 2) +
    Cd.α₂ / 2 * (∫ x in P.dom.carrier, (s.φ P.T x - Cd.φΩ x) ^ 2) +
    Cd.α₃ * (∫ x in P.dom.carrier, s.φ P.T x) +
    Cd.α₄ / 2 * (∫ y in P.dom.cylinder P.T, (s.σ y.1 y.2 - Cd.σQ y.1 y.2) ^ 2) +
    Cd.α₅ / 2 * (∫ x in P.dom.carrier, (s.σ P.T x - Cd.σΩ x) ^ 2) +
    Cd.α₆ / 2 * (∫ y in P.dom.cylinder P.T,
      Cd.γ y.2 (s.φ y.1 y.2) * frob (s.strain y.1 y.2) (s.strain y.1 y.2)) +
    Cd.α₇ / 2 * (∫ y in P.dom.cylinder P.T, (s.z y.1 y.2 - Cd.zQ y.1 y.2) ^ 2) +
    Cd.α₈ * (∫ x in P.dom.carrier, s.z P.T x) +
    Cd.α₉ / 2 * (∫ y in P.dom.cylinder P.T, (χ.1 y.1 y.2 ^ 2 + χ.2 y.1 y.2 ^ 2))

end Model

/-! ### Elementary properties -/

/-- **The domain is open.** `Ω = {ρ < 0}` is an open subset of `ℝᵈ`, for every `C2Domain`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 1. -/
theorem C2Domain.isOpen (D : C2Domain d) : IsOpen D.carrier := by
  rw [D.carrier_eq]
  exact isOpen_lt D.contDiff_ρ.continuous continuous_const

/-- **The cylinder is measurable.** `Q = (0, T) × Ω` is a measurable subset of `ℝ × ℝᵈ`, for every
`C2Domain` and every `T`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 1. -/
theorem C2Domain.measurableSet_cylinder (D : C2Domain d) (T : ℝ) :
    MeasurableSet (D.cylinder T) :=
  measurableSet_Ioo.prod D.isOpen.measurableSet

/-- **Frobenius square is nonnegative.** `X : X = ∑ᵢⱼ Xᵢⱼ² ≥ 0` for every matrix `X`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, equation (1.4). -/
theorem frob_self_nonneg (X : Fin d → Fin d → ℝ) : 0 ≤ frob X X :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (X i j)

/-- **The strain is symmetric.** `sym(G)ᵢⱼ = sym(G)ⱼᵢ` for every matrix `G`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, system (1.1). -/
theorem symPart_symm (G : Fin d → Fin d → ℝ) (i j : Fin d) : symPart G i j = symPart G j i := by
  simp only [symPart, add_comm]

/-- **Bounds on the lactate uptake.** If `0 ≤ k₁(φ, z) ≤ k₁*`, `k₂(φ, z) > 0` and `σ ≥ 0`, then
`0 ≤ K(φ, σ, z) ≤ k₁*`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, hypothesis (H2). -/
theorem Model.uptake_mem_Icc (P : Model d) {φ σ z k : ℝ} (hk₁ : 0 ≤ P.k₁ φ z)
    (hk₁' : P.k₁ φ z ≤ k) (hk₂ : 0 < P.k₂ φ z) (hσ : 0 ≤ σ) :
    P.uptake φ σ z ∈ Icc 0 k := by
  have hden : 0 < P.k₂ φ z + σ := by linarith
  have hfrac : σ / (P.k₂ φ z + σ) ≤ 1 := (div_le_one hden).2 (by linarith)
  refine ⟨div_nonneg (mul_nonneg hk₁ hσ) hden.le, ?_⟩
  rw [uptake, mul_div_assoc]
  calc P.k₁ φ z * (σ / (P.k₂ φ z + σ)) ≤ P.k₁ φ z * 1 :=
        mul_le_mul_of_nonneg_left hfrac hk₁
    _ ≤ k := by linarith

/-- **The tumour source vanishes at zero density.** `U(0, σ, z, c) = 0` for all `σ, z, c`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 1. -/
theorem Model.source_zero (P : Model d) (σ z c : ℝ) : P.source 0 σ z c = 0 := by
  simp [source]

/-- **The tumour source at the carrying capacity.** `U(N, σ, z, c) = -N g(σ, z)` when `N ≠ 0`, for
all `σ, z, c`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, Section 1. -/
theorem Model.source_carrying (P : Model d) (hN : P.N ≠ 0) (σ z c : ℝ) :
    P.source P.N σ z c = -(P.N * P.g σ z) := by
  simp [source, div_self hN]

/-- **The tracking cost is nonnegative.** If the weights `α₁, …, α₉` are nonnegative,
`γ(x, ·) ≥ 0` for `x ∈ Ω`, and `φ(T) ≥ 0`, `z(T) ≥ 0` almost everywhere in `Ω`, then
`𝒥(s, χ) ≥ 0`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), arXiv:2503.17049v1, proof of
Theorem 3.1 ("the reduced cost functional is proper and non-negative"). -/
theorem Model.cost_nonneg (P : Model d) (Cd : CostData d) (s : State d)
    (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ))
    (hα : 0 ≤ Cd.α₁ ∧ 0 ≤ Cd.α₂ ∧ 0 ≤ Cd.α₃ ∧ 0 ≤ Cd.α₄ ∧ 0 ≤ Cd.α₅ ∧ 0 ≤ Cd.α₆ ∧
      0 ≤ Cd.α₇ ∧ 0 ≤ Cd.α₈ ∧ 0 ≤ Cd.α₉)
    (hγ : ∀ x ∈ P.dom.carrier, ∀ r, 0 ≤ Cd.γ x r)
    (hφT : ∀ᵐ x ∂(volume.restrict P.dom.carrier), 0 ≤ s.φ P.T x)
    (hzT : ∀ᵐ x ∂(volume.restrict P.dom.carrier), 0 ≤ s.z P.T x) :
    0 ≤ P.cost Cd s χ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := hα
  have hQ := P.dom.measurableSet_cylinder P.T
  have hsq : ∀ (F : ℝ × E d → ℝ), 0 ≤ ∫ y in P.dom.cylinder P.T, F y ^ 2 :=
    fun F => integral_nonneg fun y => sq_nonneg (F y)
  have hsqΩ : ∀ (F : E d → ℝ), 0 ≤ ∫ x in P.dom.carrier, F x ^ 2 :=
    fun F => integral_nonneg fun x => sq_nonneg (F x)
  have hγQ : 0 ≤ ∫ y in P.dom.cylinder P.T,
      Cd.γ y.2 (s.φ y.1 y.2) * frob (s.strain y.1 y.2) (s.strain y.1 y.2) := by
    refine setIntegral_nonneg hQ fun y hy => ?_
    exact mul_nonneg (hγ y.2 hy.2 _) (frob_self_nonneg _)
  have hχ : 0 ≤ ∫ y in P.dom.cylinder P.T, (χ.1 y.1 y.2 ^ 2 + χ.2 y.1 y.2 ^ 2) :=
    integral_nonneg fun y => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hφ : 0 ≤ ∫ x in P.dom.carrier, s.φ P.T x := integral_nonneg_of_ae hφT
  have hz : 0 ≤ ∫ x in P.dom.carrier, s.z P.T x := integral_nonneg_of_ae hzT
  have := hsq (fun y => s.φ y.1 y.2 - Cd.φQ y.1 y.2)
  have := hsq (fun y => s.σ y.1 y.2 - Cd.σQ y.1 y.2)
  have := hsq (fun y => s.z y.1 y.2 - Cd.zQ y.1 y.2)
  have := hsqΩ (fun x => s.φ P.T x - Cd.φΩ x)
  have := hsqΩ (fun x => s.σ P.T x - Cd.σΩ x)
  unfold Model.cost
  positivity

end Domains.Biology.CancerGenomics.LactateDamageControl
