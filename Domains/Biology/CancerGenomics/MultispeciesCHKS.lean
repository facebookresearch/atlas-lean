/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The multi-species Cahn–Hilliard–Keller–Segel tumour model

Colli, Gilardi, Signori and Sprekels study, on a bounded domain `Ω ⊆ ℝ²` with smooth boundary and
on `Q = Ω × (0, T)`, a tumour phase `φ` with chemical potential `μ`, the volume fraction `a` of
tumour-induced vasculature, a nutrient `n` and an angiogenic signal `σ`, driven by a distributed
control `u` of the vasculature:

* `∂ₜφ - Δμ + χ_φ Δn = -m φ + h(φ)` and `-Δφ + F'(φ) = μ`;
* `∂ₜa - Δa + χ_a ∇·(a ∇σ) = a - a² + u`;
* `∂ₜn - Δn - χ_φ φ = c_φ φ + c_n n + c_σ σ + c₀` and `∂ₜσ - Δσ - χ_a a = 1 - σ - a σ`;

with homogeneous Neumann conditions and initial data `φ₀, a₀, n₀, σ₀`. This module gives their
variational problem (2.22)–(2.27) and its solution classes (2.17)–(2.21) in Lean:

* `IsSmoothBoundedDomain`: bounded planar sets with a global `C^∞` defining function;
* `IsWeakDerivOn` and `IsWeakSpaceDerivOn`: spatial weak derivatives on a planar set and on a
  space–time set, both requiring the function and its derivative to be locally integrable;
* `IsSobolevFamily`, `MemSobolev`, `IsNeumannFamily` and `MemW`: the spaces `W^{k,p}(Ω)` and
  `W = {v ∈ H²(Ω) : ∂ₙv = 0}`, the boundary condition written through Green's identity;
* `CylField`: a function on `ℝ × ℝ²` with witnesses for its spatial derivatives, its time
  derivative and the spatial derivatives of that; `CylField.InY1`, …, `CylField.InY4` are the
  source's classes `𝒴₁`, …, `𝒴₄` with a common norm bound `K` (`K = ⊤`: membership only);
* `Params.IsAdmissible`, `IsAdmissibleControl` and `InitialData.IsAdmissible`: hypotheses (2.3)–
  (2.8), (2.10)–(2.11) and (2.13)–(2.16);
* `SolvesSystem` and `IsSolution`: the variational equations and the solution notion;
* `ContDepBound`: the norms of the continuous-dependence estimate (2.32).

Time derivatives carry their initial values: `CylField.HasTimeDeriv` asks for
`w(t, x) = w₀(x) + ∫₀ᵗ ∂ₜw(s, x) ds` for almost every `(t, x) ∈ Q`, with `∂ₜw ∈ L²(Q)`.
Points of the cylinder are written `(t, x)`, time first.

Proved here: balls are smooth bounded domains (`isSmoothBoundedDomain_ball`), constants have the
weak derivatives `c` (order `0`) and `0` (`isWeakSpaceDerivOn_const`, `isWeakDerivOn_const`), and a
constant field lies in every solution class (`CylField.const_inY1`, …).

## References

* P. Colli, G. Gilardi, A. Signori, J. Sprekels, *Solvability and optimal control of a
  multi-species Cahn–Hilliard–Keller–Segel tumor growth model*, ESAIM: Control, Optimisation and
  Calculus of Variations 31 (2025), 85, <https://doi.org/10.1051/cocv/2025070>. Equation
  numbers refer to the preprint, arXiv:2407.18162v1 (2024), Section 2: the spaces (2.1)–(2.2),
  the hypotheses (2.3)–(2.16), the solution classes (2.17)–(2.21), the variational problem
  (2.22)–(2.27) and the estimates (2.30)–(2.32) of Theorems 2.2 and 2.3.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.MultispeciesCHKS

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)

/-! ### Domains and weak derivatives -/

/-- **Smooth bounded planar domain.** A set `Ω ⊆ ℝ²` is a smooth bounded domain when it is
bounded and has a global smooth defining function: some `ρ : ℝ² → ℝ` of class `C^∞` with
`Ω = {x | ρ x < 0}` whose derivative `Dρ(x)` is nonzero at every zero `x` of `ρ`. This is the
form used here for the source's standing assumption that `Ω` is a bounded open subset of `ℝ²`
with smooth boundary `Γ = ∂Ω`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), Section 2,
first paragraph. -/
def IsSmoothBoundedDomain (Ω : Set (E 2)) : Prop :=
  Bornology.IsBounded Ω ∧
    ∃ ρ : E 2 → ℝ, ContDiff ℝ ∞ ρ ∧ Ω = {x | ρ x < 0} ∧ ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0

/-- **Space–time cylinder.** For `Ω ⊆ ℝ²` and `T : ℝ`, `cyl Ω T = (0, T) × Ω ⊆ ℝ × ℝ²`, with
points `(t, x)` written time first; the source writes `Q = Ω × (0, T)`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.1). -/
def cyl (Ω : Set (E 2)) (T : ℝ) : Set (ℝ × E 2) := Ioo 0 T ×ˢ Ω

/-- **Spatial partial derivative on space–time.** For `i ∈ {0, 1}` and `ψ : ℝ × ℝ² → ℝ`,
`spaceDeriv i ψ (t, x) = Dψ(t, x)(0, eᵢ)`, the Fréchet derivative of `ψ` at `(t, x)` applied to
the `i`-th spatial unit vector; its value is `0` where `ψ` is not differentiable.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), Section 2
(the spatial gradient `∇` in (2.22)–(2.26)). -/
noncomputable def spaceDeriv (i : Fin 2) (ψ : ℝ × E 2 → ℝ) : ℝ × E 2 → ℝ :=
  fun z => fderiv ℝ ψ z (0, EuclideanSpace.single i 1)

/-- **Mixed spatial derivative on space–time.** For a multi-index `m = (m₀, m₁)`,
`spaceDerivMulti m ψ = ∂₀^{m₀} ∂₁^{m₁} ψ`, the iterates of `spaceDeriv`, with `∂₁` applied
first.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), Section 2
(spatial derivatives in the solution classes (2.17)–(2.21)). -/
noncomputable def spaceDerivMulti (m : Fin 2 → ℕ) (ψ : ℝ × E 2 → ℝ) : ℝ × E 2 → ℝ :=
  (spaceDeriv 0)^[m 0] ((spaceDeriv 1)^[m 1] ψ)

/-- **Space–time test function.** A function `ψ : ℝ × ℝ² → ℝ` that is `C^∞`, compactly supported,
with `tsupport ψ ⊆ U`. Smoothness is `ContDiff ℝ ∞`, not the analytic `ContDiff ℝ ⊤`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), Section 2
(the weak derivatives behind the spaces (2.17)–(2.21)). -/
def IsSpaceTimeTestFunctionOn (U : Set (ℝ × E 2)) (ψ : ℝ × E 2 → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U

/-- **Weak spatial derivative on a space–time set.** For a multi-index `m = (m₀, m₁)`, `g` is the
weak spatial derivative `∂₀^{m₀} ∂₁^{m₁} w` of `w` on `U` when `w` and `g` are locally integrable
on `U` and `∫_U w · ∂₀^{m₀} ∂₁^{m₁} ψ = (-1)^{m₀ + m₁} ∫_U g ψ` for every space–time test
function `ψ` with `tsupport ψ ⊆ U`. Integrals are Lebesgue integrals on `ℝ × ℝ²`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), Section 2
(spatial regularity in the classes (2.17)–(2.21)). -/
def IsWeakSpaceDerivOn (U : Set (ℝ × E 2)) (m : Fin 2 → ℕ) (w g : ℝ × E 2 → ℝ) : Prop :=
  LocallyIntegrableOn w U ∧ LocallyIntegrableOn g U ∧
    ∀ ψ, IsSpaceTimeTestFunctionOn U ψ →
      ∫ z in U, w z * spaceDerivMulti m ψ z = (-1) ^ (m 0 + m 1) * ∫ z in U, g z * ψ z

/-- **Weak derivative on a planar set.** For a multi-index `m = (m₀, m₁)`, `g` is the weak
derivative `D^m f = ∂₀^{m₀} ∂₁^{m₁} f` of `f` on `Ω ⊆ ℝ²` when `f` and `g` are locally integrable
on `Ω` and `∫_Ω f · D^m φ = (-1)^{m₀ + m₁} ∫_Ω g φ` for every `φ ∈ C_c^∞(Ω)` (`IsTestFunctionOn`),
with `D^m φ` the classical derivative `mixedDeriv m φ`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.2) and
(2.13)–(2.16) (the Sobolev spaces `H^k(Ω)` and `W^{2,4}(Ω)`). -/
def IsWeakDerivOn (Ω : Set (E 2)) (m : Fin 2 → ℕ) (f g : E 2 → ℝ) : Prop :=
  LocallyIntegrableOn f Ω ∧ LocallyIntegrableOn g Ω ∧
    ∀ φ, IsTestFunctionOn Ω φ →
      ∫ x in Ω, f x * mixedDeriv m φ x = (-1) ^ (m 0 + m 1) * ∫ x in Ω, g x * φ x

/-- **Sobolev family on a planar set.** `D` is a family of weak derivatives of order at most `k`
of `f` in `L^p(Ω)`: `f ∈ L^p(Ω)` and, for every multi-index `m` with `m₀ + m₁ ≤ k`,
`D m ∈ L^p(Ω)` is the weak derivative `D^m f` on `Ω` (`IsWeakDerivOn`).

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.2) and
(2.13)–(2.16). -/
def IsSobolevFamily (Ω : Set (E 2)) (k : ℕ) (p : ℝ≥0∞) (f : E 2 → ℝ)
    (D : (Fin 2 → ℕ) → E 2 → ℝ) : Prop :=
  MemLp f p (volume.restrict Ω) ∧
    ∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ k → MemLp (D m) p (volume.restrict Ω) ∧ IsWeakDerivOn Ω m f (D m)

/-- **Sobolev space `W^{k,p}(Ω)`.** `f ∈ W^{k,p}(Ω)` when it has a Sobolev family of order `k`
in `L^p(Ω)` (`IsSobolevFamily`); `H^k(Ω)` is the case `p = 2`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.2) and
(2.13)–(2.16). -/
def MemSobolev (Ω : Set (E 2)) (k : ℕ) (p : ℝ≥0∞) (f : E 2 → ℝ) : Prop :=
  ∃ D, IsSobolevFamily Ω k p f D

/-- **Homogeneous Neumann condition in Green form.** A family `D` of weak derivatives on `Ω` (with
`Δ = D(2,0) + D(0,2)` and `∇ = (D(1,0), D(0,1))`) satisfies
`∫_Ω (Δf · w + ∇f · ∇w) = 0` for every compactly supported `C^∞` function `w : ℝ² → ℝ`, whose
support may meet the boundary. It is the form used here for the boundary condition `∂ₙf = 0` on
`Γ` in the source's space `W`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.2). -/
def IsNeumannFamily (Ω : Set (E 2)) (D : (Fin 2 → ℕ) → E 2 → ℝ) : Prop :=
  ∀ w : E 2 → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
    ∫ x in Ω, ((D ![2, 0] x + D ![0, 2] x) * w x +
      (D ![1, 0] x * partialDeriv 0 w x + D ![0, 1] x * partialDeriv 1 w x)) = 0

/-- **The space `W`.** `f ∈ W` when `f` has a Sobolev family `D` of order `2` in `L²(Ω)` that
satisfies the Neumann condition in Green form (`IsNeumannFamily`). It is the form used here for
the source's `W = {v ∈ H²(Ω) : ∂ₙv = 0 a.e. on Γ}`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.2). -/
def MemW (Ω : Set (E 2)) (f : E 2 → ℝ) : Prop :=
  ∃ D, IsSobolevFamily Ω 2 2 f D ∧ IsNeumannFamily Ω D

/-- **The norm of `L^∞(0, T; L²(Ω))`.** For `f : ℝ × ℝ² → ℝ`, the essential supremum over
`t ∈ (0, T)` of `‖f(t, ·)‖_{L²(Ω)}`, a value in `[0, ∞]`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.17)–(2.21)
and (2.32). -/
noncomputable def linfL2Norm (Ω : Set (E 2)) (T : ℝ) (f : ℝ × E 2 → ℝ) : ℝ≥0∞ :=
  essSup (fun t => eLpNorm (fun x => f (t, x)) 2 (volume.restrict Ω)) (volume.restrict (Ioo 0 T))

/-! ### Space–time fields and the solution classes -/

/-- **Space–time field with derivative witnesses.** A function `val` on `ℝ × ℝ²` together with
candidate spatial weak derivatives `dx m` for multi-indices `m`, a candidate time derivative `dt`,
and candidate spatial weak derivatives `dtdx m` of `dt`. The predicates on `CylField` say which
of them are the derivatives of which, and in which spaces.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.17)–(2.21). -/
structure CylField where
  /-- The field `w(t, x)`. -/
  val : ℝ × E 2 → ℝ
  /-- Candidate spatial weak derivatives `∂₀^{m₀} ∂₁^{m₁} w`. -/
  dx : (Fin 2 → ℕ) → ℝ × E 2 → ℝ
  /-- Candidate time derivative `∂ₜ w`. -/
  dt : ℝ × E 2 → ℝ
  /-- Candidate spatial weak derivatives `∂₀^{m₀} ∂₁^{m₁} ∂ₜ w`. -/
  dtdx : (Fin 2 → ℕ) → ℝ × E 2 → ℝ

namespace CylField

/-- **Spatial weak derivatives up to order `k`.** For every multi-index `m` with `m₀ + m₁ ≤ k`,
`w.dx m` is the weak spatial derivative `∂₀^{m₀} ∂₁^{m₁} w.val` on `cyl Ω T`
(`IsWeakSpaceDerivOn`).

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.17)–(2.21). -/
def HasSpaceDerivs (Ω : Set (E 2)) (T : ℝ) (k : ℕ) (w : CylField) : Prop :=
  ∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ k → IsWeakSpaceDerivOn (cyl Ω T) m w.val (w.dx m)

/-- **`L^p(Q)` bound on spatial derivatives.** For every multi-index `m` with `m₀ + m₁ ≤ k`,
`w.dx m ∈ L^p(cyl Ω T)` with `‖w.dx m‖_{L^p(cyl Ω T)} ≤ K`. For `p = 2, 4` it is the form used
here for a bound `K` in `L^p(0, T; W^{k,p}(Ω))`, normed by the maximum of these norms.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.17)–(2.21). -/
def SpaceLp (Ω : Set (E 2)) (T : ℝ) (p : ℝ≥0∞) (k : ℕ) (K : ℝ≥0∞) (w : CylField) : Prop :=
  ∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ k →
    MemLp (w.dx m) p (volume.restrict (cyl Ω T)) ∧
      eLpNorm (w.dx m) p (volume.restrict (cyl Ω T)) ≤ K

/-- **`L^∞(0, T; L²(Ω))` bound on spatial derivatives.** For every multi-index `m` with
`m₀ + m₁ ≤ k`, `w.dx m` is a.e. strongly measurable on `cyl Ω T`, and its `L^∞(0, T; L²(Ω))`
norm (`linfL2Norm`) is finite and at most `K`. It is the form used here for a bound `K` in
`L^∞(0, T; H^k(Ω))`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.17)–(2.21). -/
def SpaceLinfL2 (Ω : Set (E 2)) (T : ℝ) (k : ℕ) (K : ℝ≥0∞) (w : CylField) : Prop :=
  ∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ k →
    AEStronglyMeasurable (w.dx m) (volume.restrict (cyl Ω T)) ∧
      linfL2Norm Ω T (w.dx m) < ⊤ ∧ linfL2Norm Ω T (w.dx m) ≤ K

/-- **Time derivative with initial value.** `w.dt ∈ L²(cyl Ω T)` and
`w(t, x) = w₀(x) + ∫₀ᵗ w.dt(s, x) ds` for almost every `(t, x) ∈ cyl Ω T` (interval integral in
`s`). It is the form used here for `∂ₜw = w.dt` together with the initial condition `w(0) = w₀`
of (2.27).

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.17)–(2.21)
and (2.27). -/
def HasTimeDeriv (Ω : Set (E 2)) (T : ℝ) (w₀ : E 2 → ℝ) (w : CylField) : Prop :=
  MemLp w.dt 2 (volume.restrict (cyl Ω T)) ∧
    ∀ᵐ z ∂(volume.restrict (cyl Ω T)), w.val z = w₀ z.2 + ∫ s in (0 : ℝ)..z.1, w.dt (s, z.2)

/-- **Spatial derivatives of the time derivative in `L²(Q)`.** For every multi-index `m` with
`m₀ + m₁ ≤ k`, `w.dtdx m` is the weak spatial derivative `∂₀^{m₀} ∂₁^{m₁} w.dt` on `cyl Ω T`,
lies in `L²(cyl Ω T)` and has norm at most `K`. With `k = 1` it is the form used here for
`∂ₜw ∈ L²(0, T; V)`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.17) and
(2.20). -/
def TimeSpaceL2 (Ω : Set (E 2)) (T : ℝ) (k : ℕ) (K : ℝ≥0∞) (w : CylField) : Prop :=
  ∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ k →
    IsWeakSpaceDerivOn (cyl Ω T) m w.dt (w.dtdx m) ∧
      MemLp (w.dtdx m) 2 (volume.restrict (cyl Ω T)) ∧
        eLpNorm (w.dtdx m) 2 (volume.restrict (cyl Ω T)) ≤ K

/-- **Neumann condition on the cylinder.** With `Δw = w.dx (2,0) + w.dx (0,2)` and
`∇w = (w.dx (1,0), w.dx (0,1))`, `∫_{cyl Ω T} (Δw · ψ + ∇w · ∇ψ) = 0` for every space–time test
function `ψ` with `tsupport ψ ⊆ (0, T) × ℝ²`, whose support may meet `(0, T) × Γ`. It is the form
used here for `w(t) ∈ W` for almost every `t`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.2) and
(2.17)–(2.21). -/
def NeumannOn (Ω : Set (E 2)) (T : ℝ) (w : CylField) : Prop :=
  ∀ ψ, IsSpaceTimeTestFunctionOn (Ioo 0 T ×ˢ univ) ψ →
    ∫ z in cyl Ω T, ((w.dx ![2, 0] z + w.dx ![0, 2] z) * ψ z +
      (w.dx ![1, 0] z * spaceDeriv 0 ψ z + w.dx ![0, 1] z * spaceDeriv 1 ψ z)) = 0

/-- **The class `𝒴₁` of the tumour phase, with bound `K`.** `w.val ∈ L²(Q)`; spatial weak
derivatives up to order `3` with each of them bounded by `K` in `L^∞(0, T; L²(Ω))`, and the
Neumann condition (`L^∞(0, T; W ∩ H³(Ω))`); a time derivative with initial value `φ₀`, bounded by
`K` in `L²(Q)`, whose spatial derivatives up to order `1` are bounded by `K` in `L²(Q)`
(`H¹(0, T; V)`); and `w.val` continuous on the closure `Q̄` with `|w.val| ≤ K` there (`C⁰(Q̄)`).
The norm of `𝒴₁` is taken as the maximum of these norms.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.17). -/
def InY1 (Ω : Set (E 2)) (T : ℝ) (φ₀ : E 2 → ℝ) (K : ℝ≥0∞) (w : CylField) : Prop :=
  MemLp w.val 2 (volume.restrict (cyl Ω T)) ∧ w.HasSpaceDerivs Ω T 3 ∧ w.SpaceLinfL2 Ω T 3 K ∧
    w.NeumannOn Ω T ∧ w.HasTimeDeriv Ω T φ₀ ∧ eLpNorm w.dt 2 (volume.restrict (cyl Ω T)) ≤ K ∧
    w.TimeSpaceL2 Ω T 1 K ∧ ContinuousOn w.val (closure (cyl Ω T)) ∧
    ∀ z ∈ closure (cyl Ω T), ENNReal.ofReal |w.val z| ≤ K

/-- **The class `𝒴₂` of the chemical potential, with bound `K`.** `w.val ∈ L²(Q)`; spatial weak
derivatives up to order `3`, those up to order `1` bounded by `K` in `L^∞(0, T; L²(Ω))`
(`L^∞(0, T; V)`) and all of them bounded by `K` in `L²(Q)`, with the Neumann condition
(`L²(0, T; W ∩ H³(Ω))`). The norm of `𝒴₂` is taken as the maximum of these norms.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.18). -/
def InY2 (Ω : Set (E 2)) (T : ℝ) (K : ℝ≥0∞) (w : CylField) : Prop :=
  MemLp w.val 2 (volume.restrict (cyl Ω T)) ∧ w.HasSpaceDerivs Ω T 3 ∧ w.SpaceLinfL2 Ω T 1 K ∧
    w.SpaceLp Ω T 2 3 K ∧ w.NeumannOn Ω T

/-- **The class `𝒴₃` of the vasculature, with bound `K`.** `w.val ∈ L²(Q)`; spatial weak
derivatives up to order `2`, those up to order `1` bounded by `K` in `L^∞(0, T; L²(Ω))`
(`L^∞(0, T; V)`) and all of them bounded by `K` in `L²(Q)`, with the Neumann condition
(`L²(0, T; W)`); and a time derivative with initial value `a₀`, bounded by `K` in `L²(Q)`
(`H¹(0, T; H)`). The norm of `𝒴₃` is taken as the maximum of these norms.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.19). -/
def InY3 (Ω : Set (E 2)) (T : ℝ) (a₀ : E 2 → ℝ) (K : ℝ≥0∞) (w : CylField) : Prop :=
  MemLp w.val 2 (volume.restrict (cyl Ω T)) ∧ w.HasSpaceDerivs Ω T 2 ∧ w.SpaceLinfL2 Ω T 1 K ∧
    w.SpaceLp Ω T 2 2 K ∧ w.NeumannOn Ω T ∧ w.HasTimeDeriv Ω T a₀ ∧
    eLpNorm w.dt 2 (volume.restrict (cyl Ω T)) ≤ K

/-- **The class `𝒴₄` of the nutrient and the signal, with bound `K`.** `w.val ∈ L²(Q)`; spatial
weak derivatives up to order `3`, those up to order `2` bounded by `K` in `L^∞(0, T; L²(Ω))`
(`L^∞(0, T; W)`, with the Neumann condition), all of them bounded by `K` in `L²(Q)`
(`L²(0, T; H³(Ω))`) and those up to order `2` bounded by `K` in `L⁴(Q)` (`L⁴(0, T; W^{2,4}(Ω))`);
a time derivative with initial value `w₀`, bounded by `K` in `L²(Q)`, whose spatial derivatives up
to order `1` are bounded by `K` in `L²(Q)` (`H¹(0, T; V)`); and `w.val` and `w.dt` bounded by `K`
in `L⁴(Q)` (`W^{1,4}(0, T; L⁴(Ω))`). The norm of `𝒴₄` is taken as the maximum of these norms.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.20) and
(2.21). -/
def InY4 (Ω : Set (E 2)) (T : ℝ) (w₀ : E 2 → ℝ) (K : ℝ≥0∞) (w : CylField) : Prop :=
  MemLp w.val 2 (volume.restrict (cyl Ω T)) ∧ w.HasSpaceDerivs Ω T 3 ∧ w.SpaceLinfL2 Ω T 2 K ∧
    w.SpaceLp Ω T 2 3 K ∧ w.NeumannOn Ω T ∧ w.HasTimeDeriv Ω T w₀ ∧
    eLpNorm w.dt 2 (volume.restrict (cyl Ω T)) ≤ K ∧ w.TimeSpaceL2 Ω T 1 K ∧
    MemLp w.val 4 (volume.restrict (cyl Ω T)) ∧ eLpNorm w.val 4 (volume.restrict (cyl Ω T)) ≤ K ∧
    MemLp w.dt 4 (volume.restrict (cyl Ω T)) ∧ eLpNorm w.dt 4 (volume.restrict (cyl Ω T)) ≤ K ∧
    w.SpaceLp Ω T 4 2 K

/-- **Gradient pairing.** For a field `w` and functions `Dv = (Dv 0, Dv 1)` on `ℝ²`,
`gradDot w Dv t x = w.dx (1,0) (t, x) · Dv 0 x + w.dx (0,1) (t, x) · Dv 1 x`, that is
`∇w(t, x) · Dv(x)`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.22)–(2.26). -/
def gradDot (w : CylField) (Dv : Fin 2 → E 2 → ℝ) (t : ℝ) (x : E 2) : ℝ :=
  w.dx ![1, 0] (t, x) * Dv 0 x + w.dx ![0, 1] (t, x) * Dv 1 x

/-- **Constant field.** For `c : ℝ`, the field with value `c`, spatial derivative witnesses `c`
for the multi-index `0` and `0` for every other one, and zero time derivative witnesses.

Source: the fields of the solution classes (2.17)–(2.21) of P. Colli, G. Gilardi, A. Signori, J.
Sprekels, arXiv:2407.18162v1 (2024). -/
def const (c : ℝ) : CylField where
  val := fun _ => c
  dx := fun m _ => if m = 0 then c else 0
  dt := fun _ => 0
  dtdx := fun _ _ => 0

end CylField

/-- **State of the multi-species Cahn–Hilliard–Keller–Segel model.** The quintuple
`(φ, μ, a, n, σ)` of tumour phase, chemical potential, vasculature fraction, nutrient and
angiogenic signal, each a `CylField`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), Section 1 and
(2.17)–(2.21). -/
structure State where
  /-- The tumour phase `φ`. -/
  φ : CylField
  /-- The chemical potential `μ`. -/
  μ : CylField
  /-- The volume fraction `a` of tumour-induced vasculature. -/
  a : CylField
  /-- The nutrient `n`. -/
  n : CylField
  /-- The angiogenic signal `σ`. -/
  σ : CylField

/-! ### Structural hypotheses, controls and initial data -/

/-- **Structure data of the model.** The constants `m`, `χ_φ`, `χ_a`, `c_φ`, `c_n`, `c_σ`, `c₀`,
the source function `h`, and the potential `F = F₁ + F₂` with domain `domF`; outside `domF` the
functions `F₁`, `F₂` carry no meaning.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.3)–(2.6). -/
structure Params where
  /-- The death rate `m` of the tumour phase. -/
  m : ℝ
  /-- The chemotactic coefficient `χ_φ` of the tumour phase toward the nutrient. -/
  χφ : ℝ
  /-- The chemotactic coefficient `χ_a` of the vasculature toward the signal. -/
  χa : ℝ
  /-- The coefficient `c_φ` of `φ` in the nutrient source `S_n`. -/
  cφ : ℝ
  /-- The coefficient `c_n` of `n` in the nutrient source `S_n`. -/
  cn : ℝ
  /-- The coefficient `c_σ` of `σ` in the nutrient source `S_n`. -/
  cσ : ℝ
  /-- The constant term `c₀` of the nutrient source `S_n`. -/
  c₀ : ℝ
  /-- The source function `h` of the tumour phase. -/
  h : ℝ → ℝ
  /-- The domain `D(F)` of the potential. -/
  domF : Set ℝ
  /-- The convex part `F₁` of the potential. -/
  F₁ : ℝ → ℝ
  /-- The part `F₂` of the potential with Lipschitz derivative. -/
  F₂ : ℝ → ℝ

/-- **Derivative of the potential.** `P.dF r = F₁'(r) + F₂'(r)`, the derivative `F'(r)` of
`F = F₁ + F₂` (each `deriv` is `0` where its function is not differentiable).

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.6) and
(2.23). -/
noncomputable def Params.dF (P : Params) (r : ℝ) : ℝ := deriv P.F₁ r + deriv P.F₂ r

/-- **The condition `h ∈ W^{2,∞}(ℝ)` on its `C¹` representative.** `h` is continuously
differentiable, `h` and `h'` are bounded, and `h'` is Lipschitz. It is the form used here for
the source's `h ∈ W^{2,∞}(ℝ)`, read on the `C¹` representative of `h`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.4). -/
def IsW2InftyFunction (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 h ∧ (∃ C, ∀ r, |h r| ≤ C) ∧ (∃ C, ∀ r, |deriv h r| ≤ C) ∧
    ∃ L, LipschitzWith L (deriv h)

/-- **Admissible potential.** The domain `D(F)` is `ℝ` or `(0, 1)`; `F₁` and `F₂` are `C⁴` on
`D(F)`, `F₁` is convex on `D(F)` and `F₂'` is Lipschitz on `D(F)`; if `D(F) = ℝ` then
`F(r)/r² → +∞` as `|r| → ∞` (along `cocompact ℝ`); and if `D(F) = (0, 1)` then `F'(r) → -∞` as
`r → 0⁺`, `F'(r) → +∞` as `r → 1⁻`, and `|F₁''(r)| ≤ exp(C_F (|F₁'(r)| + 1))` on `(0, 1)` for
some `C_F`. Here `F = F₁ + F₂` and `F' = F₁' + F₂'`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.6)–(2.8). -/
def IsAdmissiblePotential (domF : Set ℝ) (F₁ F₂ : ℝ → ℝ) : Prop :=
  (domF = univ ∨ domF = Ioo 0 1) ∧ ContDiffOn ℝ 4 F₁ domF ∧ ContDiffOn ℝ 4 F₂ domF ∧
    ConvexOn ℝ domF F₁ ∧ (∃ L, LipschitzOnWith L (deriv F₂) domF) ∧
    (domF = univ → Tendsto (fun r => (F₁ r + F₂ r) / r ^ 2) (cocompact ℝ) atTop) ∧
    (domF = Ioo 0 1 →
      Tendsto (fun r => deriv F₁ r + deriv F₂ r) (𝓝[>] 0) atBot ∧
        Tendsto (fun r => deriv F₁ r + deriv F₂ r) (𝓝[<] 1) atTop ∧
          ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, |deriv (deriv F₁) r| ≤ Real.exp (C * (|deriv F₁ r| + 1)))

/-- **Admissible structure.** `m > 0`, `χ_φ, χ_a ∈ (0, 1)`, `h ∈ W^{2,∞}(ℝ)`
(`IsW2InftyFunction`) and an admissible potential (`IsAdmissiblePotential`); the constants
`c_φ, c_n, c_σ, c₀` are arbitrary reals.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.3)–(2.8). -/
def Params.IsAdmissible (P : Params) : Prop :=
  0 < P.m ∧ P.χφ ∈ Ioo (0 : ℝ) 1 ∧ P.χa ∈ Ioo (0 : ℝ) 1 ∧ IsW2InftyFunction P.h ∧
    IsAdmissiblePotential P.domF P.F₁ P.F₂

/-- **Control bound.** `u_max ∈ L^∞(cyl Ω T)` and `u_max ≥ 0` almost everywhere on `cyl Ω T`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.11). -/
def IsControlBound (Ω : Set (E 2)) (T : ℝ) (umax : ℝ × E 2 → ℝ) : Prop :=
  MemLp umax ∞ (volume.restrict (cyl Ω T)) ∧ ∀ᵐ z ∂(volume.restrict (cyl Ω T)), 0 ≤ umax z

/-- **Admissible control.** `u ∈ L^∞(cyl Ω T)` and `0 ≤ u ≤ u_max` almost everywhere on
`cyl Ω T`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.10). -/
def IsAdmissibleControl (Ω : Set (E 2)) (T : ℝ) (umax u : ℝ × E 2 → ℝ) : Prop :=
  MemLp u ∞ (volume.restrict (cyl Ω T)) ∧
    ∀ᵐ z ∂(volume.restrict (cyl Ω T)), 0 ≤ u z ∧ u z ≤ umax z

/-- **Initial data.** The initial tumour phase `φ₀`, vasculature `a₀`, nutrient `n₀` and signal
`σ₀` on `ℝ²`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.13)–(2.16)
and (2.27). -/
structure InitialData where
  /-- The initial tumour phase `φ₀`. -/
  φ₀ : E 2 → ℝ
  /-- The initial vasculature fraction `a₀`. -/
  a₀ : E 2 → ℝ
  /-- The initial nutrient `n₀`. -/
  n₀ : E 2 → ℝ
  /-- The initial signal `σ₀`. -/
  σ₀ : E 2 → ℝ

/-- **The constant `R` of the initial-mean condition.** For `r₀ : ℝ`,
`P.radius r₀ = (1/m) · sup_{r ∈ ℝ} |h(r) - m r₀|` (the supremum of a set that is not bounded
above is `0` here).

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.14). -/
noncomputable def Params.radius (P : Params) (r₀ : ℝ) : ℝ :=
  (1 / P.m) * ⨆ r : ℝ, |P.h r - P.m * r₀|

/-- **Admissible initial data for `r₀`.** With `φ̄₀ = ⨍_Ω φ₀` the mean value:
* `φ₀ ∈ W` with `φ₀ ∈ D(F)` a.e. in `Ω`; moreover `φ₀ ∈ H³(Ω)` if `D(F) = ℝ`, and if
  `D(F) = (0, 1)` then `φ₀ ∈ H⁴(Ω)` with a family `D` of weak derivatives for which
  `μ₀ = -(D(2,0) + D(0,2)) + F'(φ₀) = -Δφ₀ + F'(φ₀)` lies in `W`;
* `r₀ - (φ̄₀ - r₀)⁻ - R` and `r₀ + (φ̄₀ - r₀)⁺ + R` lie in `D(F)`, with `R = P.radius r₀`,
  `x⁺ = max x 0` and `x⁻ = max (-x) 0`;
* `a₀ ∈ V = H¹(Ω)` and `a₀ > 0` a.e. in `Ω`;
* `n₀, σ₀ ∈ W` and `0 ≤ σ₀ ≤ 1` a.e. in `Ω`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.12)–(2.16). -/
def InitialData.IsAdmissible (P : Params) (Ω : Set (E 2)) (r₀ : ℝ) (d : InitialData) : Prop :=
  MemW Ω d.φ₀ ∧ (∀ᵐ x ∂(volume.restrict Ω), d.φ₀ x ∈ P.domF) ∧
    (P.domF = univ → MemSobolev Ω 3 2 d.φ₀) ∧
    (P.domF = Ioo 0 1 → ∃ D, IsSobolevFamily Ω 4 2 d.φ₀ D ∧
      MemW Ω (fun x => -(D ![2, 0] x + D ![0, 2] x) + P.dF (d.φ₀ x))) ∧
    r₀ - max (r₀ - ⨍ x in Ω, d.φ₀ x) 0 - P.radius r₀ ∈ P.domF ∧
    r₀ + max ((⨍ x in Ω, d.φ₀ x) - r₀) 0 + P.radius r₀ ∈ P.domF ∧
    MemSobolev Ω 1 2 d.a₀ ∧ (∀ᵐ x ∂(volume.restrict Ω), 0 < d.a₀ x) ∧
    MemW Ω d.n₀ ∧ MemW Ω d.σ₀ ∧ ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ d.σ₀ x ∧ d.σ₀ x ≤ 1

/-! ### The variational problem -/

/-- **Test pair of `V = H¹(Ω)`.** `v ∈ L²(Ω)` and, for `i ∈ {0, 1}`, `Dv i ∈ L²(Ω)` is the weak
partial derivative `∂ᵢ v` on `Ω` (`IsWeakPartialDerivOn`).

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.2) and
(2.22)–(2.26). -/
def IsH1Pair (Ω : Set (E 2)) (v : E 2 → ℝ) (Dv : Fin 2 → E 2 → ℝ) : Prop :=
  MemLp v 2 (volume.restrict Ω) ∧
    ∀ i, MemLp (Dv i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i v (Dv i)

/-- **The variational equations.** For every `v ∈ V` with weak gradient `Dv` (`IsH1Pair`) and
almost every `t ∈ (0, T)`, with all integrals over `Ω`, `∇` the witnesses `dx (1,0)`, `dx (0,1)`
(`CylField.gradDot`) and `∂ₜ` the witnesses `dt`:
* `∫ ∂ₜφ v + ∫ ∇μ · ∇v - χ_φ ∫ ∇n · ∇v = -m ∫ φ v + ∫ h(φ) v`;
* `∫ ∇φ · ∇v + ∫ F'(φ) v = ∫ μ v`;
* `∫ ∂ₜa v + ∫ ∇a · ∇v - χ_a ∫ a ∇σ · ∇v = ∫ (a - a² + u) v`;
* `∫ ∂ₜn v + ∫ ∇n · ∇v - χ_φ ∫ φ v = ∫ (c_φ φ + c_n n + c_σ σ + c₀) v`;
* `∫ ∂ₜσ v + ∫ ∇σ · ∇v = ∫ ((1 - σ) + a (χ_a - σ)) v`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.22)–(2.26). -/
def SolvesSystem (P : Params) (Ω : Set (E 2)) (T : ℝ) (u : ℝ × E 2 → ℝ) (S : State) : Prop :=
  ∀ v Dv, IsH1Pair Ω v Dv → ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
    (∫ x in Ω, S.φ.dt (t, x) * v x) + (∫ x in Ω, S.μ.gradDot Dv t x) -
        P.χφ * (∫ x in Ω, S.n.gradDot Dv t x) =
      -P.m * (∫ x in Ω, S.φ.val (t, x) * v x) + (∫ x in Ω, P.h (S.φ.val (t, x)) * v x) ∧
    (∫ x in Ω, S.φ.gradDot Dv t x) + (∫ x in Ω, P.dF (S.φ.val (t, x)) * v x) =
      (∫ x in Ω, S.μ.val (t, x) * v x) ∧
    (∫ x in Ω, S.a.dt (t, x) * v x) + (∫ x in Ω, S.a.gradDot Dv t x) -
        P.χa * (∫ x in Ω, S.a.val (t, x) * S.σ.gradDot Dv t x) =
      (∫ x in Ω, (S.a.val (t, x) - S.a.val (t, x) ^ 2 + u (t, x)) * v x) ∧
    (∫ x in Ω, S.n.dt (t, x) * v x) + (∫ x in Ω, S.n.gradDot Dv t x) -
        P.χφ * (∫ x in Ω, S.φ.val (t, x) * v x) =
      (∫ x in Ω, (P.cφ * S.φ.val (t, x) + P.cn * S.n.val (t, x) + P.cσ * S.σ.val (t, x) + P.c₀) *
        v x) ∧
    (∫ x in Ω, S.σ.dt (t, x) * v x) + (∫ x in Ω, S.σ.gradDot Dv t x) =
      (∫ x in Ω, ((1 - S.σ.val (t, x)) + S.a.val (t, x) * (P.χa - S.σ.val (t, x))) * v x)

/-- **Solution with norm bound `K`.** `S` solves the variational equations (`SolvesSystem`) for
the control `u`, with `S.φ ∈ 𝒴₁` (initial value `φ₀`) and `φ ∈ D(F)` a.e. in `Q`, `S.μ ∈ 𝒴₂`,
`S.a ∈ 𝒴₃` (initial value `a₀`) and `a > 0` a.e. in `Q`, `S.n ∈ 𝒴₄` (initial value `n₀`) and
`S.σ ∈ 𝒴₄` (initial value `σ₀`) with `0 ≤ σ ≤ 1` a.e. in `Q`, each class with norm bound `K`
(`CylField.InY1`, …, `CylField.InY4`). With `K = ⊤` every clause `… ≤ K` holds, and the
other clauses (membership in `L^p`, finiteness of `linfL2Norm`, continuity on `Q̄`) remain.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.17)–(2.27),
(2.29) and (2.30). -/
def IsSolution (P : Params) (Ω : Set (E 2)) (T : ℝ) (d : InitialData) (u : ℝ × E 2 → ℝ)
    (K : ℝ≥0∞) (S : State) : Prop :=
  S.φ.InY1 Ω T d.φ₀ K ∧ (∀ᵐ z ∂(volume.restrict (cyl Ω T)), S.φ.val z ∈ P.domF) ∧
    S.μ.InY2 Ω T K ∧
    S.a.InY3 Ω T d.a₀ K ∧ (∀ᵐ z ∂(volume.restrict (cyl Ω T)), 0 < S.a.val z) ∧
    S.n.InY4 Ω T d.n₀ K ∧
    S.σ.InY4 Ω T d.σ₀ K ∧
      (∀ᵐ z ∂(volume.restrict (cyl Ω T)), 0 ≤ S.σ.val z ∧ S.σ.val z ≤ 1) ∧
    SolvesSystem P Ω T u S

/-! ### Continuous-dependence norms -/

/-- **`L²(0, T; V)`-type norm of a test function.** For `ψ : ℝ × ℝ² → ℝ`,
`testNormH1 Ω T ψ = ‖ψ‖_{L²(Q)} + ‖∂₀ψ‖_{L²(Q)} + ‖∂₁ψ‖_{L²(Q)}` with `Q = cyl Ω T` and the
spatial derivatives `spaceDeriv`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.2) and
(2.32). -/
noncomputable def testNormH1 (Ω : Set (E 2)) (T : ℝ) (ψ : ℝ × E 2 → ℝ) : ℝ≥0∞ :=
  eLpNorm ψ 2 (volume.restrict (cyl Ω T)) + eLpNorm (spaceDeriv 0 ψ) 2 (volume.restrict (cyl Ω T)) +
    eLpNorm (spaceDeriv 1 ψ) 2 (volume.restrict (cyl Ω T))

/-- **`L²(0, T; V*)` bound.** `g` satisfies `|∫_{cyl Ω T} g ψ| ≤ c · testNormH1 Ω T ψ` for every
space–time test function `ψ` with `tsupport ψ ⊆ (0, T) × ℝ²`. It is the form used here for
`‖g‖_{L²(0, T; V*)} ≤ c`, where `V*` is the dual of `V = H¹(Ω)`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.32). -/
def DualH1Bound (Ω : Set (E 2)) (T : ℝ) (c : ℝ≥0∞) (g : ℝ × E 2 → ℝ) : Prop :=
  ∀ ψ, IsSpaceTimeTestFunctionOn (Ioo 0 T ×ˢ univ) ψ →
    ENNReal.ofReal |∫ z in cyl Ω T, g z * ψ z| ≤ c * testNormH1 Ω T ψ

/-- **Bound `c` on the continuous-dependence norms.** For two states `S₁`, `S₂`, with all
differences taken between the witnesses of `S₁` and `S₂` and `Q = cyl Ω T`:
* for `φ₁ - φ₂` (the source's `H¹(0, T; V*) ∩ L^∞(0, T; V) ∩ L²(0, T; W)`): the difference of
  the time derivatives satisfies `DualH1Bound` with `c`, the spatial derivatives up to order `1`
  have `L^∞(0, T; L²(Ω))` norm at most `c`, and those up to order `2` have `L²(Q)` norm at most
  `c`;
* for `μ₁ - μ₂` (the source's `L²(0, T; V)`): the spatial derivatives up to order `1` have `L²(Q)`
  norm at most `c`;
* for `a₁ - a₂` (the source's `H¹(0, T; V*) ∩ L^∞(0, T; H) ∩ L²(0, T; V)`): the time derivatives
  satisfy `DualH1Bound` with `c`, the order-`0` witness has `L^∞(0, T; L²(Ω))` norm at most `c`,
  and the spatial derivatives up to order `1` have `L²(Q)` norm at most `c`;
* for `n₁ - n₂` and `σ₁ - σ₂` (the source's `H¹(0, T; H) ∩ L^∞(0, T; V) ∩ L²(0, T; W)`): the
  time derivatives have `L²(Q)` norm at most `c`, the spatial derivatives up to order `1` have
  `L^∞(0, T; L²(Ω))` norm at most `c`, and those up to order `2` have `L²(Q)` norm at most `c`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.32). -/
def ContDepBound (Ω : Set (E 2)) (T : ℝ) (c : ℝ≥0∞) (S₁ S₂ : State) : Prop :=
  DualH1Bound Ω T c (S₁.φ.dt - S₂.φ.dt) ∧
    (∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ 1 → linfL2Norm Ω T (S₁.φ.dx m - S₂.φ.dx m) ≤ c) ∧
    (∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ 2 →
      eLpNorm (S₁.φ.dx m - S₂.φ.dx m) 2 (volume.restrict (cyl Ω T)) ≤ c) ∧
    (∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ 1 →
      eLpNorm (S₁.μ.dx m - S₂.μ.dx m) 2 (volume.restrict (cyl Ω T)) ≤ c) ∧
    DualH1Bound Ω T c (S₁.a.dt - S₂.a.dt) ∧ linfL2Norm Ω T (S₁.a.dx 0 - S₂.a.dx 0) ≤ c ∧
    (∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ 1 →
      eLpNorm (S₁.a.dx m - S₂.a.dx m) 2 (volume.restrict (cyl Ω T)) ≤ c) ∧
    eLpNorm (S₁.n.dt - S₂.n.dt) 2 (volume.restrict (cyl Ω T)) ≤ c ∧
    (∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ 1 → linfL2Norm Ω T (S₁.n.dx m - S₂.n.dx m) ≤ c) ∧
    (∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ 2 →
      eLpNorm (S₁.n.dx m - S₂.n.dx m) 2 (volume.restrict (cyl Ω T)) ≤ c) ∧
    eLpNorm (S₁.σ.dt - S₂.σ.dt) 2 (volume.restrict (cyl Ω T)) ≤ c ∧
    (∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ 1 → linfL2Norm Ω T (S₁.σ.dx m - S₂.σ.dx m) ≤ c) ∧
    (∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ 2 →
      eLpNorm (S₁.σ.dx m - S₂.σ.dx m) 2 (volume.restrict (cyl Ω T)) ≤ c)

/-! ### Proved properties -/

/-- **Smooth bounded domains are open.** If `Ω` is a smooth bounded domain
(`IsSmoothBoundedDomain`), then `Ω` is open.

Source: direct check from the definition; the domains are those of P. Colli, G. Gilardi, A. Signori,
J. Sprekels, arXiv:2407.18162v1 (2024),
Section 2, first paragraph. -/
theorem IsSmoothBoundedDomain.isOpen {Ω : Set (E 2)} (h : IsSmoothBoundedDomain Ω) :
    IsOpen Ω := by
  obtain ⟨-, ρ, hρ, rfl, -⟩ := h
  exact isOpen_lt hρ.continuous continuous_const

/-- **Discs are smooth bounded domains.** For every centre `c ∈ ℝ²` and radius `r > 0`, the open
disc `B(c, r)` is a smooth bounded domain, with defining function `ρ(x) = ‖x - c‖² - r²`.

Source: direct check with the defining function `‖x - c‖² - r²`; the domains are those of
P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), Section 2, first
paragraph. -/
theorem isSmoothBoundedDomain_ball (c : E 2) {r : ℝ} (hr : 0 < r) :
    IsSmoothBoundedDomain (Metric.ball c r) := by
  refine ⟨Metric.isBounded_ball, fun x => ‖x - c‖ ^ 2 - r ^ 2, ?_, ?_, ?_⟩
  · exact ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const
  · ext x
    simp only [Metric.mem_ball, dist_eq_norm, mem_ofPred_eq, sub_neg]
    exact (sq_lt_sq₀ (norm_nonneg _) hr.le).symm
  · intro x hx hd
    have hfd : HasFDerivAt (fun x : E 2 => ‖x - c‖ ^ 2 - r ^ 2)
        ((2 • (innerSL ℝ (x - c))).comp (ContinuousLinearMap.id ℝ (E 2))) x := by
      have h1 := ((hasFDerivAt_id x).sub_const c).norm_sq
      exact h1.sub_const (r ^ 2)
    have h0 := congrArg (fun L : E 2 →L[ℝ] ℝ => L (x - c)) (hfd.fderiv.symm.trans hd)
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_id', Function.comp_apply,
      id_eq, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      zero_apply] at h0
    rw [two_nsmul] at h0
    have hx' : ‖x - c‖ ^ 2 - r ^ 2 = 0 := hx
    have hr2 := pow_pos hr 2
    linarith

/-- **Cylinders over bounded sets have finite measure.** If `Ω ⊆ ℝ²` is bounded, then
`cyl Ω T = (0, T) × Ω` has finite Lebesgue measure for every `T`.

Source: product of the measures of `(0, T)` and `Ω`; the cylinder is `Q` of P. Colli, G. Gilardi, A.
Signori, J. Sprekels, arXiv:2407.18162v1 (2024),
(2.1). -/
theorem volume_cyl_lt_top {Ω : Set (E 2)} (hΩ : Bornology.IsBounded Ω) (T : ℝ) :
    volume (cyl Ω T) < ⊤ := by
  rw [cyl, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ioo_lt_top hΩ.measure_lt_top

private theorem iterate_dir_test {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (v : G)
    (k : ℕ) {f : G → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ ((fun g : G → ℝ => fun x => fderiv ℝ g x v)^[k] f) ∧
      HasCompactSupport ((fun g : G → ℝ => fun x => fderiv ℝ g x v)^[k] f) ∧
      tsupport ((fun g : G → ℝ => fun x => fderiv ℝ g x v)^[k] f) ⊆ tsupport f := by
  induction k with
  | zero => exact ⟨hf, hc, subset_rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    exact ⟨(contDiff_infty_iff_fderiv.1 h1).2.clm_apply contDiff_const, h2.fderiv_apply (𝕜 := ℝ) v,
      (tsupport_fderiv_apply_subset ℝ v).trans h3⟩

private theorem integral_fderiv_apply_eq_zero {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ G] (μ : Measure G)
    [μ.IsAddHaarMeasure] {f : G → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : G) :
    ∫ x, fderiv ℝ f x v ∂μ = 0 := by
  have hcont : Continuous fun x => fderiv ℝ f x v :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
    (f := fun _ : G => (1 : ℝ)) (g := f) (v := v) (by simp)
    (by simpa using hcont.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v))
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => (hf.differentiable (by simp)) x)
  simpa using h

private theorem integral_iterate_two_eq_zero {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ G] (μ : Measure G)
    [μ.IsAddHaarMeasure] (v₀ v₁ : G) {ψ : G → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {k₀ k₁ : ℕ} (hk : k₀ + k₁ ≠ 0) :
    ∫ x, (fun g : G → ℝ => fun x => fderiv ℝ g x v₀)^[k₀]
      ((fun g : G → ℝ => fun x => fderiv ℝ g x v₁)^[k₁] ψ) x ∂μ = 0 := by
  obtain ⟨h1, h2, -⟩ := iterate_dir_test v₁ k₁ hψ hc
  rcases k₀ with _ | j
  · rcases k₁ with _ | i
    · exact absurd rfl hk
    · obtain ⟨g1, g2, -⟩ := iterate_dir_test v₁ i hψ hc
      simp only [Function.iterate_zero, id_eq]
      rw [Function.iterate_succ_apply']
      exact integral_fderiv_apply_eq_zero μ g1 g2 v₁
  · obtain ⟨g1, g2, -⟩ := iterate_dir_test v₀ j h1 h2
    rw [Function.iterate_succ_apply']
    exact integral_fderiv_apply_eq_zero μ g1 g2 v₀

private theorem tsupport_iterate_two_subset {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v₀ v₁ : G) {ψ : G → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (k₀ k₁ : ℕ) :
    tsupport ((fun g : G → ℝ => fun x => fderiv ℝ g x v₀)^[k₀]
      ((fun g : G → ℝ => fun x => fderiv ℝ g x v₁)^[k₁] ψ)) ⊆ tsupport ψ := by
  obtain ⟨h1, h2, h3⟩ := iterate_dir_test v₁ k₁ hψ hc
  exact (iterate_dir_test v₀ k₀ h1 h2).2.2.trans h3

private theorem ne_zero_of_vec {m : Fin 2 → ℕ} (hm : m ≠ 0) : m 0 + m 1 ≠ 0 := by
  intro h
  apply hm
  funext i
  fin_cases i <;> simp <;> omega

/-- **Weak spatial derivatives of a constant.** On every space–time set `U`, the constant
function `c` has the weak spatial derivative `c` for the multi-index `m = 0` and `0` for every
other multi-index `m` (`IsWeakSpaceDerivOn`).

Source: integration by parts against a compactly supported smooth function; the weak
derivatives are those of the classes (2.17)–(2.21) of P. Colli, G. Gilardi, A. Signori, J. Sprekels,
arXiv:2407.18162v1 (2024). -/
theorem isWeakSpaceDerivOn_const (U : Set (ℝ × E 2)) (m : Fin 2 → ℕ) (c : ℝ) :
    IsWeakSpaceDerivOn U m (fun _ => c) (fun _ => if m = 0 then c else 0) := by
  refine ⟨locallyIntegrableOn_const c, locallyIntegrableOn_const _, fun ψ hψ => ?_⟩
  by_cases hm : m = 0
  · subst hm
    simp [spaceDerivMulti]
  · have hk := ne_zero_of_vec hm
    simp only [hm, ↓reduceIte, zero_mul, integral_zero, mul_zero]
    rw [integral_const_mul]
    have hsupp : ∀ z, z ∉ U → spaceDerivMulti m ψ z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun hz' =>
        hz (hψ.2.2 (tsupport_iterate_two_subset _ _ hψ.1 hψ.2.1 _ _ hz'))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    have h0 : ∫ z, spaceDerivMulti m ψ z = 0 := by
      rw [Measure.volume_eq_prod]
      exact integral_iterate_two_eq_zero _ _ _ hψ.1 hψ.2.1 hk
    rw [h0, mul_zero]

private theorem mixedDeriv_fin_two (m : Fin 2 → ℕ) (φ : E 2 → ℝ) :
    mixedDeriv m φ = (partialDeriv 0)^[m 0] ((partialDeriv 1)^[m 1] φ) := rfl

/-- **Weak derivatives of a constant on a planar set.** On every set `Ω ⊆ ℝ²`, the constant
function `c` has the weak derivative `c` for the multi-index `m = 0` and `0` for every other
multi-index `m` (`IsWeakDerivOn`).

Source: integration by parts against a compactly supported smooth function; the weak
derivatives are those of the data spaces in (2.13)–(2.16) of P. Colli, G. Gilardi, A. Signori, J.
Sprekels, arXiv:2407.18162v1 (2024). -/
theorem isWeakDerivOn_const (Ω : Set (E 2)) (m : Fin 2 → ℕ) (c : ℝ) :
    IsWeakDerivOn Ω m (fun _ => c) (fun _ => if m = 0 then c else 0) := by
  refine ⟨locallyIntegrableOn_const c, locallyIntegrableOn_const _, fun φ hφ => ?_⟩
  by_cases hm : m = 0
  · subst hm
    simp [mixedDeriv_fin_two]
  · have hk := ne_zero_of_vec hm
    simp only [hm, ↓reduceIte, zero_mul, integral_zero, mul_zero]
    rw [integral_const_mul]
    have hsupp : ∀ x, x ∉ Ω → mixedDeriv m φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun hx' =>
        hx (hφ.2.2 (tsupport_iterate_two_subset _ _ hφ.1 hφ.2.1 _ _ hx'))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    have h0 : ∫ x, mixedDeriv m φ x = 0 :=
      integral_iterate_two_eq_zero volume _ _ hφ.1 hφ.2.1 hk
    rw [h0, mul_zero]

/-! ### Constant fields and constant data -/

section Constants

variable {Ω : Set (E 2)} {T : ℝ}

private theorem isFiniteMeasure_cyl (hΩ : Bornology.IsBounded Ω) (T : ℝ) :
    IsFiniteMeasure (volume.restrict (cyl Ω T)) :=
  isFiniteMeasure_restrict.2 (volume_cyl_lt_top hΩ T).ne

private theorem isFiniteMeasure_restrict_of_isBounded (hΩ : Bornology.IsBounded Ω) :
    IsFiniteMeasure (volume.restrict Ω) :=
  isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne

private theorem linfL2Norm_const_lt_top (hΩ : Bornology.IsBounded Ω) (T c : ℝ) :
    linfL2Norm Ω T (fun _ => c) < ⊤ := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  have h : eLpNorm (fun _ : E 2 => c) 2 (volume.restrict Ω) < ⊤ := (memLp_const c).eLpNorm_lt_top
  exact lt_of_le_of_lt (essSup_le_of_ae_le _ (ae_of_all _ fun _ => le_rfl)) h

private theorem vec_ne_zero_of_left {i j : ℕ} (hi : i ≠ 0) : (![i, j] : Fin 2 → ℕ) ≠ 0 :=
  fun h => hi (by simpa using congrFun h 0)

private theorem vec_ne_zero_of_right {i j : ℕ} (hj : j ≠ 0) : (![i, j] : Fin 2 → ℕ) ≠ 0 :=
  fun h => hj (by simpa using congrFun h 1)

namespace CylField

/-- **Constant fields have their spatial derivatives.** For every `c`, `k`, `Ω` and `T`, the
witnesses of `CylField.const c` are its weak spatial derivatives up to order `k` on `cyl Ω T`.

Source: direct check from the definitions, for the classes of P. Colli, G. Gilardi, A. Signori, J.
Sprekels, arXiv:2407.18162v1 (2024), (2.17)–(2.21). -/
theorem const_hasSpaceDerivs (k : ℕ) (c : ℝ) : (const c).HasSpaceDerivs Ω T k :=
  fun m _ => isWeakSpaceDerivOn_const _ m c

/-- **Constant fields are in `L^p(0, T; W^{k,p}(Ω))`.** If `Ω` is bounded, then for every `p`, `k`
and `c` the field `CylField.const c` satisfies `SpaceLp Ω T p k ⊤`.

Source: direct check from the definitions, for the classes of P. Colli, G. Gilardi, A. Signori, J.
Sprekels, arXiv:2407.18162v1 (2024), (2.17)–(2.21). -/
theorem const_spaceLp (hΩ : Bornology.IsBounded Ω) (p : ℝ≥0∞) (k : ℕ) (c : ℝ) :
    (const c).SpaceLp Ω T p k ⊤ := fun _ _ => by
  have := isFiniteMeasure_cyl hΩ T
  exact ⟨memLp_const _, le_top⟩

/-- **Constant fields are in `L^∞(0, T; H^k(Ω))`.** If `Ω` is bounded, then for every `k` and `c`
the field `CylField.const c` satisfies `SpaceLinfL2 Ω T k ⊤`.

Source: direct check from the definitions, for the classes of P. Colli, G. Gilardi, A. Signori, J.
Sprekels, arXiv:2407.18162v1 (2024), (2.17)–(2.21). -/
theorem const_spaceLinfL2 (hΩ : Bornology.IsBounded Ω) (k : ℕ) (c : ℝ) :
    (const c).SpaceLinfL2 Ω T k ⊤ := fun _ _ =>
  ⟨aestronglyMeasurable_const, linfL2Norm_const_lt_top hΩ T _, le_top⟩

/-- **Constant fields have zero time derivative.** If `Ω` is bounded, then `CylField.const c` has
the time derivative witness `0` with initial value the constant `c` (`HasTimeDeriv`).

Source: direct check from the definitions, for the classes of P. Colli, G. Gilardi, A. Signori, J.
Sprekels, arXiv:2407.18162v1 (2024), (2.17)–(2.21)
and (2.27). -/
theorem const_hasTimeDeriv (hΩ : Bornology.IsBounded Ω) (c : ℝ) :
    (const c).HasTimeDeriv Ω T (fun _ => c) := by
  have := isFiniteMeasure_cyl hΩ T
  refine ⟨memLp_const 0, ae_of_all _ fun z => ?_⟩
  simp [const]

/-- **Spatial derivatives of the zero time derivative.** If `Ω` is bounded, then for every `k` and
`c` the field `CylField.const c` satisfies `TimeSpaceL2 Ω T k ⊤`.

Source: direct check from the definitions, for the classes of P. Colli, G. Gilardi, A. Signori, J.
Sprekels, arXiv:2407.18162v1 (2024), (2.17) and
(2.20). -/
theorem const_timeSpaceL2 (hΩ : Bornology.IsBounded Ω) (k : ℕ) (c : ℝ) :
    (const c).TimeSpaceL2 Ω T k ⊤ := fun m _ => by
  have := isFiniteMeasure_cyl hΩ T
  refine ⟨?_, memLp_const 0, le_top⟩
  change IsWeakSpaceDerivOn (cyl Ω T) m (fun _ => 0) (fun _ => 0)
  simpa using isWeakSpaceDerivOn_const (cyl Ω T) m 0

/-- **Constant fields satisfy the Neumann condition.** For every `c`, `Ω` and `T`, the field
`CylField.const c` satisfies `NeumannOn Ω T`.

Source: direct check from the definitions, for the classes of P. Colli, G. Gilardi, A. Signori, J.
Sprekels, arXiv:2407.18162v1 (2024), (2.2) and
(2.17)–(2.21). -/
theorem const_neumannOn (c : ℝ) : (const c).NeumannOn Ω T := fun ψ _ => by
  simp [const, vec_ne_zero_of_left (i := 2) (j := 0) two_ne_zero,
    vec_ne_zero_of_right (i := 0) (j := 2) two_ne_zero,
    vec_ne_zero_of_left (i := 1) (j := 0) one_ne_zero,
    vec_ne_zero_of_right (i := 0) (j := 1) one_ne_zero]

/-- **Constant fields lie in `𝒴₁`.** If `Ω` is bounded, then `CylField.const c` lies in the class
`𝒴₁` with initial value the constant `c` and bound `⊤` (`InY1`).

Source: direct check from the definitions, for the classes of P. Colli, G. Gilardi, A. Signori, J.
Sprekels, arXiv:2407.18162v1 (2024), (2.17). -/
theorem const_inY1 (hΩ : Bornology.IsBounded Ω) (c : ℝ) :
    (const c).InY1 Ω T (fun _ => c) ⊤ := by
  have := isFiniteMeasure_cyl hΩ T
  exact ⟨memLp_const c, const_hasSpaceDerivs 3 c, const_spaceLinfL2 hΩ 3 c, const_neumannOn c,
    const_hasTimeDeriv hΩ c, le_top, const_timeSpaceL2 hΩ 1 c, continuousOn_const,
    fun _ _ => le_top⟩

/-- **Constant fields lie in `𝒴₂`.** If `Ω` is bounded, then `CylField.const c` lies in the class
`𝒴₂` with bound `⊤` (`InY2`).

Source: direct check from the definitions, for the classes of P. Colli, G. Gilardi, A. Signori, J.
Sprekels, arXiv:2407.18162v1 (2024), (2.18). -/
theorem const_inY2 (hΩ : Bornology.IsBounded Ω) (c : ℝ) : (const c).InY2 Ω T ⊤ := by
  have := isFiniteMeasure_cyl hΩ T
  exact ⟨memLp_const c, const_hasSpaceDerivs 3 c, const_spaceLinfL2 hΩ 1 c,
    const_spaceLp hΩ 2 3 c, const_neumannOn c⟩

/-- **Constant fields lie in `𝒴₃`.** If `Ω` is bounded, then `CylField.const c` lies in the class
`𝒴₃` with initial value the constant `c` and bound `⊤` (`InY3`).

Source: direct check from the definitions, for the classes of P. Colli, G. Gilardi, A. Signori, J.
Sprekels, arXiv:2407.18162v1 (2024), (2.19). -/
theorem const_inY3 (hΩ : Bornology.IsBounded Ω) (c : ℝ) :
    (const c).InY3 Ω T (fun _ => c) ⊤ := by
  have := isFiniteMeasure_cyl hΩ T
  exact ⟨memLp_const c, const_hasSpaceDerivs 2 c, const_spaceLinfL2 hΩ 1 c,
    const_spaceLp hΩ 2 2 c, const_neumannOn c, const_hasTimeDeriv hΩ c, le_top⟩

/-- **Constant fields lie in `𝒴₄`.** If `Ω` is bounded, then `CylField.const c` lies in the class
`𝒴₄` with initial value the constant `c` and bound `⊤` (`InY4`).

Source: direct check from the definitions, for the classes of P. Colli, G. Gilardi, A. Signori, J.
Sprekels, arXiv:2407.18162v1 (2024), (2.20) and
(2.21). -/
theorem const_inY4 (hΩ : Bornology.IsBounded Ω) (c : ℝ) :
    (const c).InY4 Ω T (fun _ => c) ⊤ := by
  have := isFiniteMeasure_cyl hΩ T
  exact ⟨memLp_const c, const_hasSpaceDerivs 3 c, const_spaceLinfL2 hΩ 2 c,
    const_spaceLp hΩ 2 3 c, const_neumannOn c, const_hasTimeDeriv hΩ c, le_top,
    const_timeSpaceL2 hΩ 1 c, memLp_const c, le_top, memLp_const 0, le_top,
    const_spaceLp hΩ 4 2 c⟩

end CylField

/-- **Constants have a Sobolev family.** If `Ω ⊆ ℝ²` is bounded, then for every `k`, `p` and `c`
the constant `c` has the Sobolev family `m ↦ (if m = 0 then c else 0)` of order `k` in
`L^p(Ω)` (`IsSobolevFamily`).

Source: direct check from the definitions, for the classes of P. Colli, G. Gilardi, A. Signori, J.
Sprekels, arXiv:2407.18162v1 (2024), (2.13)–(2.16). -/
theorem isSobolevFamily_const (hΩ : Bornology.IsBounded Ω) (k : ℕ) (p : ℝ≥0∞) (c : ℝ) :
    IsSobolevFamily Ω k p (fun _ => c) (fun m _ => if m = 0 then c else 0) := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  exact ⟨memLp_const c, fun m _ => ⟨memLp_const _, isWeakDerivOn_const Ω m c⟩⟩

/-- **The Sobolev family of a constant satisfies the Neumann condition.** For every `Ω ⊆ ℝ²` and
`c`, the family `m ↦ (if m = 0 then c else 0)` satisfies `IsNeumannFamily Ω`.

Source: direct check from the definitions, for the classes of P. Colli, G. Gilardi, A. Signori, J.
Sprekels, arXiv:2407.18162v1 (2024), (2.2). -/
theorem isNeumannFamily_const (c : ℝ) :
    IsNeumannFamily Ω (fun m (_ : E 2) => if m = 0 then c else 0) := fun w _ _ => by
  simp [vec_ne_zero_of_left (i := 2) (j := 0) two_ne_zero,
    vec_ne_zero_of_right (i := 0) (j := 2) two_ne_zero,
    vec_ne_zero_of_left (i := 1) (j := 0) one_ne_zero,
    vec_ne_zero_of_right (i := 0) (j := 1) one_ne_zero]

/-- **Constants lie in `W^{k,p}(Ω)`.** If `Ω ⊆ ℝ²` is bounded, then every constant lies in
`W^{k,p}(Ω)` (`MemSobolev`).

Source: direct check from the definitions, for the classes of P. Colli, G. Gilardi, A. Signori, J.
Sprekels, arXiv:2407.18162v1 (2024), (2.13)–(2.16). -/
theorem memSobolev_const (hΩ : Bornology.IsBounded Ω) (k : ℕ) (p : ℝ≥0∞) (c : ℝ) :
    MemSobolev Ω k p (fun _ => c) :=
  ⟨_, isSobolevFamily_const hΩ k p c⟩

/-- **Constants lie in `W`.** If `Ω ⊆ ℝ²` is bounded, then every constant lies in the space `W`
(`MemW`).

Source: direct check from the definitions, for the classes of P. Colli, G. Gilardi, A. Signori, J.
Sprekels, arXiv:2407.18162v1 (2024), (2.2). -/
theorem memW_const (hΩ : Bornology.IsBounded Ω) (c : ℝ) : MemW Ω (fun _ => c) :=
  ⟨_, isSobolevFamily_const hΩ 2 2 c, isNeumannFamily_const c⟩

end Constants

end Domains.Biology.CancerGenomics.MultispeciesCHKS
