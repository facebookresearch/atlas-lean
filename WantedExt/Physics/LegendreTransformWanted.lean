/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Legendre transforms and hyperregular Lagrangians -/

open Bundle
open scoped Manifold ContDiff

namespace WantedExt.Physics

/-- A differential form expressed in an extended chart of a manifold without boundary. -/
@[expose] public noncomputable def legendreFormInChart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
    (α : (x : M) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k))
    (x : M) (y : E) : ContinuousAlternatingMap ℝ E ℝ (Fin k) :=
  (α ((extChartAt I x).symm y)).compContinuousLinearMap
    ((mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y).comp
      (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap)

/-- Smoothness of a differential form in the charts of a manifold without boundary. -/
@[expose] public def legendreSmoothForm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
    (α : (x : M) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k)) : Prop :=
  ∀ x : M, ContDiffOn ℝ ∞ (legendreFormInChart I α x) (extChartAt I x).target

/-- Exterior differentiation on a manifold without boundary, transported from a chart back to
its tangent space. The boundaryless model gives open chart targets for ambient differentiation. -/
@[expose] public noncomputable def legendreExteriorDerivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
    (α : (x : M) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k))
    (x : M) : ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin (k + 1)) :=
  (extDeriv (legendreFormInChart I α x) (extChartAt I x x)).compContinuousLinearMap
    ((NormedSpace.fromTangentSpace (extChartAt I x x)).toContinuousLinearMap.comp
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x))

/-- A smooth, closed, nondegenerate two-form on a manifold without boundary. -/
public def legendreSymplecticForm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (form : (x : M) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin 2)) : Prop :=
  legendreSmoothForm I form ∧ (∀ x, legendreExteriorDerivative I form x = 0) ∧
    ∀ (x : M) (u : TangentSpace I x), (∀ v, form x ![u, v] = 0) → u = 0

/-- For a smooth, time-independent Lagrangian on the tangent bundle of a finite-dimensional
smooth configuration manifold without boundary, the fiber derivative is a smooth bundle map
to the cotangent bundle, characterized by differentiation along each velocity fiber. Its local
expression is `(q, v) ↦ (q, ∂ᵥL(q, v))`, and its energy is smooth.

The tautological form is `θ₀(p)(u) = p(dπ(u))`. In induced bundle coordinates it is `pᵢ dqⁱ`,
and `ω₀ = -dθ₀ = dqⁱ ∧ dpᵢ`. Pullback defines `θL` and `ωL`, with `ωL = -dθL`.
Regularity means that the fiber derivative is a local diffeomorphism; equivalently, the fiber
Hessian is nonsingular everywhere, in which case `ωL` is symplectic. Here nonsingularity is
expressed as bijectivity of the Hessian map from a tangent fiber to its continuous dual.

Hyperregularity means that the fiber derivative is a global smooth diffeomorphism. For every
diffeomorphism `d` witnessing this definition, the Hamiltonian `H = energy ∘ d.symm` is smooth,
its fiber derivative is `d.symm` (characterized by evaluation against all momentum variations),
and the inverse Legendre formula recovers `L`. The model space has dimension `n ≥ 1`; `Q` is
Hausdorff and second countable, as in the standard definition of a smooth manifold. Differential
forms and exterior differentiation are represented exactly in charts, using Mathlib's
normed-space API.

Sources: R. Abraham and J. E. Marsden, *Foundations of Mechanics*, 2nd ed., 1978,
Chapter 3, §§3.5–3.6, Definitions 3.5.1 and 3.6.1, https://doi.org/10.1090/chel/364;
V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Springer, 1989,
Chapter 3, §§14–15, https://doi.org/10.1007/978-1-4757-2063-1. -/
public theorem_wanted legendreTransform_hyperregular
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (hn : 1 ≤ n) (hdim : Module.finrank ℝ E = n)
    (Q : Type*) [TopologicalSpace Q] [ChartedSpace E Q]
    [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [SecondCountableTopology Q]
    (L : TangentBundle 𝓘(ℝ, E) Q → ℝ)
    (hL : ContMDiff ((𝓘(ℝ, E)).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ L) :
    let IQ := 𝓘(ℝ, E)
    let IT := IQ.prod 𝓘(ℝ, E)
    let IC := IQ.prod 𝓘(ℝ, E →L[ℝ] ℝ)
    let TQ := TangentBundle IQ Q
    let CQ := TotalSpace (E →L[ℝ] ℝ)
      (fun q : Q => TangentSpace IQ q →L[ℝ] Trivial Q ℝ q)
    let FL : TQ → CQ := fun v =>
      ⟨v.proj, fderiv ℝ (fun w : TangentSpace IQ v.proj => L ⟨v.proj, w⟩) v.2⟩
    let energy : TQ → ℝ := fun v => (FL v).2 v.2 - L v
    let θ₀ : (p : CQ) → ContinuousAlternatingMap ℝ (TangentSpace IC p) ℝ (Fin 1) :=
      fun p => ContinuousAlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)
        (p.2.comp (mfderiv IC IQ (fun z : CQ => z.proj) p))
    let ω₀ := fun p : CQ => -legendreExteriorDerivative IC θ₀ p
    let θL := fun v : TQ => (θ₀ (FL v)).compContinuousLinearMap (mfderiv IT IC FL v)
    let ωL := fun v : TQ => (ω₀ (FL v)).compContinuousLinearMap (mfderiv IT IC FL v)
    let regular := IsLocalDiffeomorph IT IC ∞ FL
    let hyperregular := ∃ d : Diffeomorph IT IC TQ CQ ∞, (d : TQ → CQ) = FL
    ContMDiff IT IC ∞ FL ∧
    (∀ v : TQ, (FL v).proj = v.proj) ∧
    (∀ (q : Q) (v w : TangentSpace IQ q),
      HasDerivAt (fun s : ℝ => L ⟨q, v + s • w⟩) ((FL ⟨q, v⟩).2 w) 0) ∧
    (∀ (v : TQ) (y : E × E), y ∈ (extChartAt IT v).target →
      extChartAt IC (FL v) (FL ((extChartAt IT v).symm y)) =
        (y.1, fderiv ℝ (fun w : E => L ((extChartAt IT v).symm (y.1, w))) y.2)) ∧
    ContMDiff IT 𝓘(ℝ, ℝ) ∞ energy ∧
    legendreSmoothForm IC θ₀ ∧ legendreSymplecticForm IC ω₀ ∧
    (∀ (p : CQ) (y : E × (E →L[ℝ] ℝ)), y ∈ (extChartAt IC p).target →
      (∀ u : E × (E →L[ℝ] ℝ), legendreFormInChart IC θ₀ p y ![u] = y.2 u.1) ∧
      ∀ u v : E × (E →L[ℝ] ℝ),
        legendreFormInChart IC ω₀ p y ![u, v] = v.2 u.1 - u.2 v.1) ∧
    legendreSmoothForm IT θL ∧ legendreSmoothForm IT ωL ∧
    (∀ v : TQ, ωL v = -legendreExteriorDerivative IT θL v) ∧
    (regular ↔ ∀ (q : Q) (v : TangentSpace IQ q),
      Function.Bijective (fderiv ℝ
        (fun u : TangentSpace IQ q => fderiv ℝ (fun w : TangentSpace IQ q => L ⟨q, w⟩) u) v)) ∧
    (regular → legendreSymplecticForm IT ωL) ∧
    ∀ (d : Diffeomorph IT IC TQ CQ ∞), (d : TQ → CQ) = FL →
      let H : CQ → ℝ := energy ∘ d.symm
      ContMDiff IC 𝓘(ℝ, ℝ) ∞ H ∧
      (∃ FH : CQ → TQ,
        ContMDiff IC IT ∞ FH ∧
        (∀ p : CQ, (FH p).proj = p.proj) ∧
        (∀ (q : Q) (p δp : TangentSpace IQ q →L[ℝ] ℝ),
          HasDerivAt (fun s : ℝ => H ⟨q, p + s • δp⟩) (δp (FH ⟨q, p⟩).2) 0) ∧
        FH = (d.symm : CQ → TQ)) ∧
      ∀ v : TQ, L v = (FL v).2 v.2 - H (FL v)

end WantedExt.Physics
