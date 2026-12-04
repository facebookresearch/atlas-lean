/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Weak derivatives on space-time cylinders with homogeneous Neumann data

Function-level encodings of the Sobolev regularity used for parabolic systems with homogeneous
Neumann boundary conditions on a cylinder `Q = Ω × (0, T)` over a smooth bounded domain `Ω` of a
real inner product space `E` (in applications `E = ℝ³`). Functions are plain functions; every
condition is either an integrability condition or an integration-by-parts identity against `C¹`
test functions, so it only depends on the function up to a null set.

* `IsSmoothBoundedDomain Ω`: `Ω` is nonempty, connected and bounded and has a smooth boundary,
  given by a smooth defining function `ρ` with `Ω = {ρ < 0}` and `Dρ ≠ 0` on `{ρ = 0}`.
* `IsTestFunction S ψ`: `ψ` is `C¹` with compact support inside `S`.
* `HasWeakGradient Ω f G`: `G ∈ L²(Ω; E)` is the weak gradient of `f ∈ L²(Ω)`, so `f ∈ H¹(Ω)`.
* `MemNeumannH2 Ω f`: `f` has a weak gradient and a Laplacian `L ∈ L²(Ω)` with homogeneous
  Neumann data, `∫_Ω L v = -∫_Ω ∇f · ∇v` for every `C¹` compactly supported `v` on `E`; on a
  smooth bounded domain this is membership in `W₀ = {v ∈ H²(Ω) : ∂ₙv = 0 on ∂Ω}`.
* `cylinder Ω T` and its space-time analogues `HasWeakSpatialGradient`, `HasNeumannLaplacian`
  (membership in `L²(0, T; W₀)` with a named gradient and Laplacian), `HasWeakTimeDerivInitial`
  (membership in `H¹(0, T; L²(Ω))` with a named time derivative and initial value) and
  `HasWeakTimeDerivTerminal` (the same with a terminal value).

## Conventions

* `E × ℝ` carries the product measure `volume`; `t` is the second coordinate. The time derivative
  of a test function `ψ` at `z` is `Dψ(z)(0, 1)` and its spatial derivative in direction `w` is
  `Dψ(z)(w, 0)`; `Dψ(z)(G, 0) = ⟪G, ∇ₓψ(z)⟫`.
* Test functions are `C¹` with compact support. Only first derivatives of test functions occur,
  and `C¹` test functions give the same weak derivatives as smooth ones.
* The Neumann identities use test functions that need not vanish on `∂Ω`; this encodes both the
  weak Laplacian and the boundary condition `∂ₙf = 0`.
* The initial-value identity for `f` with time derivative `g` uses test functions supported in
  `E × (-∞, T)`: `∫_Q f ∂ₜψ + ∫_Q g ψ = -∫_Ω f₀ ψ(·, 0)`, which holds for
  `f ∈ H¹(0, T; L²(Ω))` with `f(0) = f₀` and characterizes `g = ∂ₜf` and `f(0) = f₀`. The
  terminal identity uses test functions supported in `E × (0, ∞)`:
  `∫_Q f ∂ₜψ + ∫_Q g ψ = ∫_Ω f_T ψ(·, T)`.

## References

* P. Colli, A. Signori and J. Sprekels, "Second-order analysis of an optimal control problem in
  a phase field tumor growth model with singular potentials and chemotaxis", arXiv:2009.07574,
  Section 2, (2.1) (the spaces `H = L²(Ω)`, `V = H¹(Ω)` and `W₀`), (2.2) (the space
  `Z = H¹(0, T; H) ∩ L^∞(0, T; V) ∩ L²(0, T; W₀)`), Definition 2.1 (weak formulations with the
  forms `∫_Ω ∇μ · ∇v` that incorporate the Neumann conditions) and Theorem 2.3 (strong solutions
  with equations holding almost everywhere in `Q`).
-/

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace MathlibExt.Analysis.PDE.NeumannCylinder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]

/-- **Smooth bounded domain.** A set `Ω` of a real inner product space `E` is a smooth bounded
domain if it is nonempty, connected and bounded, and has a smooth (`C^∞`) defining function: there
is a `C^∞` function `ρ : E → ℝ` with `Ω = {x | ρ x < 0}` and `Dρ(x) ≠ 0` at every `x` with
`ρ x = 0`. Then `Ω` is open, `∂Ω ⊆ {ρ = 0}` is a smooth hypersurface, and `Ω` lies on one side of
it. This is the standing assumption on `Ω ⊂ ℝ³` ("open and bounded domain having a smooth
boundary") of P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 1.

Source: P. Colli, A. Signori and J. Sprekels, "Second-order analysis of an optimal control
problem in a phase field tumor growth model with singular potentials and chemotaxis",
arXiv:2009.07574, Section 1. -/
structure IsSmoothBoundedDomain (Ω : Set E) : Prop where
  /-- `Ω` is nonempty and connected. -/
  isConnected : IsConnected Ω
  /-- `Ω` is bounded. -/
  isBounded : Bornology.IsBounded Ω
  /-- `Ω = {ρ < 0}` for a `C^∞` function `ρ` whose derivative does not vanish on `{ρ = 0}`. -/
  exists_definingFunction : ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ Ω = {x | ρ x < 0} ∧
    ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0

/-- **Test functions supported in a set.** A function `ψ : X → ℝ` on a real normed space `X` is a
test function supported in `S` if it is continuously differentiable (`C¹`), has compact support,
and its closed support `tsupport ψ` lies in `S`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Definition 2.1 (the variational
equalities (2.8) and (2.10), tested here against `C¹` compactly supported functions). -/
def IsTestFunction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (S : Set X)
    (ψ : X → ℝ) : Prop :=
  ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ S

/-- **Weak gradient on a domain.** `G : E → E` is a weak gradient of `f : E → ℝ` on `Ω ⊆ E` if
`f ∈ L²(Ω)`, `G ∈ L²(Ω; E)`, and for every direction `w ∈ E` and every test function `ψ`
supported in `Ω`,
`∫_Ω f (x) Dψ(x)(w) dx = -∫_Ω ⟪G(x), w⟫ ψ(x) dx`.
So `f ∈ H¹(Ω) = V` with `∇f = G` almost everywhere.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 2, (2.1) (the space
`V = H¹(Ω)`) and (2.33) (initial data in `H¹(Ω)`). -/
def HasWeakGradient (Ω : Set E) (f : E → ℝ) (G : E → E) : Prop :=
  MemLp f 2 (volume.restrict Ω) ∧ MemLp G 2 (volume.restrict Ω) ∧
    ∀ ψ : E → ℝ, IsTestFunction Ω ψ → ∀ w : E,
      ∫ x in Ω, f x * fderiv ℝ ψ x w = -∫ x in Ω, ⟪G x, w⟫ * ψ x

/-- **Membership in `W₀ = {v ∈ H²(Ω) : ∂ₙv = 0}`.** `f : E → ℝ` belongs to `W₀` on `Ω` if it has
a weak gradient `G` on `Ω` and there is `L ∈ L²(Ω)` with
`∫_Ω L(x) v(x) dx = -∫_Ω Dv(x)(G(x)) dx` (that is, `-∫_Ω ∇f · ∇v`) for every `C¹` compactly
supported `v : E → ℝ`, which need not vanish on `∂Ω`. Then `L = Δf` weakly and `∂ₙf = 0` weakly;
on a smooth bounded domain, elliptic regularity gives `f ∈ H²(Ω)` with `∂ₙf = 0` on `∂Ω`, and
conversely every such `f` satisfies the identity with `L = Δf`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 2, (2.1) (the space
`W₀ = {v ∈ H²(Ω) : ∂ₙv = 0 on Γ}`). -/
def MemNeumannH2 (Ω : Set E) (f : E → ℝ) : Prop :=
  ∃ G : E → E, ∃ L : E → ℝ, HasWeakGradient Ω f G ∧ MemLp L 2 (volume.restrict Ω) ∧
    ∀ v : E → ℝ, IsTestFunction univ v → ∫ x in Ω, L x * v x = -∫ x in Ω, fderiv ℝ v x (G x)

/-- **Space-time cylinder.** For `Ω ⊆ E` and `T : ℝ`, the cylinder `Q = Ω × (0, T) ⊆ E × ℝ`
(empty when `T ≤ 0`).

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 1 (`Q = Ω × (0, T)`). -/
def cylinder (Ω : Set E) (T : ℝ) : Set (E × ℝ) := Ω ×ˢ Ioo 0 T

/-- **Weak spatial gradient on a cylinder.** `G : E × ℝ → E` is a weak spatial gradient of
`f : E × ℝ → ℝ` on `Q = Ω × (0, T)` if `f ∈ L²(Q)`, `G ∈ L²(Q; E)`, and for every direction
`w ∈ E` and every test function `ψ` supported in `Q`,
`∫_Q f Dψ(·)(w, 0) = -∫_Q ⟪G, w⟫ ψ`. So `f ∈ L²(0, T; H¹(Ω))` with `∇ₓf = G`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 2, (2.2) (the factor
`L^∞(0, T; V)` of `Z`) and Definition 2.1 (the gradients in (2.8) and (2.10)). -/
def HasWeakSpatialGradient (Ω : Set E) (T : ℝ) (f : E × ℝ → ℝ) (G : E × ℝ → E) : Prop :=
  MemLp f 2 (volume.restrict (cylinder Ω T)) ∧ MemLp G 2 (volume.restrict (cylinder Ω T)) ∧
    ∀ ψ : E × ℝ → ℝ, IsTestFunction (cylinder Ω T) ψ → ∀ w : E,
      ∫ z in cylinder Ω T, f z * fderiv ℝ ψ z (w, 0) = -∫ z in cylinder Ω T, ⟪G z, w⟫ * ψ z

/-- **Neumann Laplacian on a cylinder.** `f : E × ℝ → ℝ` has weak spatial gradient `G` and
Neumann Laplacian `L` on `Q = Ω × (0, T)` if `G` is a weak spatial gradient of `f` on `Q`,
`L ∈ L²(Q)`, and for every `C¹` compactly supported `v : E × ℝ → ℝ`, which need not vanish on
`∂Ω × ℝ`,
`∫_Q L v = -∫_Q Dv(·)(G, 0)` (that is, `-∫_Q ∇ₓf · ∇ₓv`).
Then `L = Δf` and `∂ₙf = 0` on `∂Ω × (0, T)` weakly; on a smooth bounded domain this is
`f ∈ L²(0, T; W₀)` with `W₀ = {v ∈ H²(Ω) : ∂ₙv = 0}` and `L = Δf`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 2, (2.1) and
Definition 2.1 (the Neumann conditions incorporated in the forms `∫_Ω ∇μ · ∇v`). -/
def HasNeumannLaplacian (Ω : Set E) (T : ℝ) (f : E × ℝ → ℝ) (G : E × ℝ → E)
    (L : E × ℝ → ℝ) : Prop :=
  HasWeakSpatialGradient Ω T f G ∧ MemLp L 2 (volume.restrict (cylinder Ω T)) ∧
    ∀ v : E × ℝ → ℝ, IsTestFunction univ v →
      ∫ z in cylinder Ω T, L z * v z = -∫ z in cylinder Ω T, fderiv ℝ v z (G z, 0)

/-- **Weak time derivative with an initial value.** `g` is the weak time derivative of `f` on
`Q = Ω × (0, T)` and `f` takes the initial value `f₀` if `f, g ∈ L²(Q)` and for every test
function `ψ` supported in `E × (-∞, T)`,
`∫_Q f ∂ₜψ + ∫_Q g ψ = -∫_Ω f₀ ψ(·, 0)`, with `∂ₜψ(z) = Dψ(z)(0, 1)`.
This holds exactly when `f ∈ H¹(0, T; L²(Ω))`, `∂ₜf = g` and `f(0) = f₀` in `L²(Ω)` (for
`f₀ ∈ L²(Ω)`).

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, (1.6) (initial conditions),
(2.2) (the factor `H¹(0, T; H)` of `Z`) and Definition 2.1, (2.11). -/
def HasWeakTimeDerivInitial (Ω : Set E) (T : ℝ) (f g : E × ℝ → ℝ) (f₀ : E → ℝ) : Prop :=
  MemLp f 2 (volume.restrict (cylinder Ω T)) ∧ MemLp g 2 (volume.restrict (cylinder Ω T)) ∧
    ∀ ψ : E × ℝ → ℝ, IsTestFunction (univ ×ˢ Iio T) ψ →
      (∫ z in cylinder Ω T, f z * fderiv ℝ ψ z (0, 1)) + ∫ z in cylinder Ω T, g z * ψ z =
        -∫ x in Ω, f₀ x * ψ (x, 0)

/-- **Weak time derivative with a terminal value.** `g` is the weak time derivative of `f` on
`Q = Ω × (0, T)` and `f` takes the terminal value `f_T` at `t = T` if `f, g ∈ L²(Q)` and for
every test function `ψ` supported in `E × (0, ∞)`,
`∫_Q f ∂ₜψ + ∫_Q g ψ = ∫_Ω f_T ψ(·, T)`, with `∂ₜψ(z) = Dψ(z)(0, 1)`.
This holds exactly when `f ∈ H¹(0, T; L²(Ω))`, `∂ₜf = g` and `f(T) = f_T` in `L²(Ω)` (for
`f_T ∈ L²(Ω)`).

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 5, (5.8) (terminal
conditions of the adjoint system) and Theorem 5.2 (adjoint states in `H¹(0, T; H)`). -/
def HasWeakTimeDerivTerminal (Ω : Set E) (T : ℝ) (f g : E × ℝ → ℝ) (fT : E → ℝ) : Prop :=
  MemLp f 2 (volume.restrict (cylinder Ω T)) ∧ MemLp g 2 (volume.restrict (cylinder Ω T)) ∧
    ∀ ψ : E × ℝ → ℝ, IsTestFunction (univ ×ˢ Ioi 0) ψ →
      (∫ z in cylinder Ω T, f z * fderiv ℝ ψ z (0, 1)) + ∫ z in cylinder Ω T, g z * ψ z =
        ∫ x in Ω, fT x * ψ (x, T)

/-- **The zero function has zero weak gradient.** For every `Ω`, `HasWeakGradient Ω 0 0`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 2, (2.1). -/
theorem hasWeakGradient_zero (Ω : Set E) : HasWeakGradient Ω (0 : E → ℝ) (0 : E → E) :=
  ⟨MemLp.zero, MemLp.zero, fun ψ _ w => by simp⟩

/-- **The zero function belongs to `W₀`.** For every `Ω`, the zero function satisfies
`MemNeumannH2 Ω 0`, with zero gradient and zero Laplacian.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 2, (2.1). -/
theorem memNeumannH2_zero (Ω : Set E) : MemNeumannH2 Ω (0 : E → ℝ) :=
  ⟨0, 0, hasWeakGradient_zero Ω, MemLp.zero, fun v _ => by simp⟩

/-- **The zero function has zero Neumann Laplacian.** On every cylinder,
`HasNeumannLaplacian Ω T 0 0 0`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 2, (2.1)–(2.2). -/
theorem hasNeumannLaplacian_zero (Ω : Set E) (T : ℝ) :
    HasNeumannLaplacian Ω T (0 : E × ℝ → ℝ) (0 : E × ℝ → E) 0 :=
  ⟨⟨MemLp.zero, MemLp.zero, fun ψ _ w => by simp⟩, MemLp.zero, fun v _ => by
    simp [Prod.mk_zero_zero]⟩

/-- **The zero function has zero time derivative and zero initial value.** On every cylinder,
`HasWeakTimeDerivInitial Ω T 0 0 0`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, (1.6) and (2.2). -/
theorem hasWeakTimeDerivInitial_zero (Ω : Set E) (T : ℝ) :
    HasWeakTimeDerivInitial Ω T (0 : E × ℝ → ℝ) 0 0 :=
  ⟨MemLp.zero, MemLp.zero, fun ψ _ => by simp⟩

/-- **The zero function has zero time derivative and zero terminal value.** On every cylinder,
`HasWeakTimeDerivTerminal Ω T 0 0 0`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, (5.8). -/
theorem hasWeakTimeDerivTerminal_zero (Ω : Set E) (T : ℝ) :
    HasWeakTimeDerivTerminal Ω T (0 : E × ℝ → ℝ) 0 0 :=
  ⟨MemLp.zero, MemLp.zero, fun ψ _ => by simp⟩

omit [InnerProductSpace ℝ E] in
/-- **Bounded cylinders have finite measure.** If `Ω` is bounded in a proper space `E` whose
`volume` is finite on compact sets, then `Q = Ω × (0, T)` has finite measure.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 1 (`Ω` bounded,
`Q = Ω × (0, T)`). -/
theorem volume_cylinder_lt_top [ProperSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω) (T : ℝ) : volume (cylinder Ω T) < ⊤ :=
  (hΩ.prod (Metric.isBounded_Ioo 0 T)).measure_lt_top

omit [MeasureSpace E] in
/-- **The open unit ball is a smooth bounded domain.** In a nontrivial real inner product space,
`ball 0 1` satisfies `IsSmoothBoundedDomain`, with defining function `ρ(x) = ‖x‖² - 1`, whose
derivative `2⟪x, ·⟫` does not vanish on the unit sphere.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 1 (the standing
assumption that `Ω` is a bounded domain with smooth boundary). -/
theorem isSmoothBoundedDomain_ball [Nontrivial E] :
    IsSmoothBoundedDomain (Metric.ball (0 : E) 1) := by
  refine ⟨(convex_ball 0 1).isConnected (Metric.nonempty_ball.2 one_pos), Metric.isBounded_ball,
    fun x => ‖x‖ ^ 2 - 1, (contDiff_norm_sq ℝ).sub contDiff_const, ?_, ?_⟩
  · ext x
    simp only [mem_ball_zero_iff, mem_ofPred_eq, sub_neg]
    constructor
    · intro h
      nlinarith [norm_nonneg x]
    · intro h
      nlinarith [norm_nonneg x]
  · intro x hx
    have hd : HasFDerivAt (fun x : E => ‖x‖ ^ 2 - 1) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
    rw [hd.fderiv]
    intro h0
    have h1 : (2 • innerSL ℝ x : E →L[ℝ] ℝ) x = (0 : E →L[ℝ] ℝ) x := by rw [h0]
    have h2 : (2 • innerSL ℝ x : E →L[ℝ] ℝ) x = 2 * ‖x‖ ^ 2 := by
      simp
    have hx1 : ‖x‖ ^ 2 = 1 := by linarith
    rw [h2, hx1] at h1
    norm_num at h1

end MathlibExt.Analysis.PDE.NeumannCylinder
