/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import MathlibExt.Analysis.FunctionalAnalysis.AubinLionsSimon.Finite

/-!
# Aubin–Lions–Simon compactness theorem

Bounded families of Bochner-measurable trajectories in a compactly embedded
Banach space with uniformly controlled time derivatives are strongly precompact
in space-time Lebesgue or continuous-function norms.
-/

public section

namespace WantedExt.Analysis.AubinLionsSimonWanted

open MeasureTheory

/-- Distributional time derivative of a Bochner trajectory on `(0, T)`.

For `1 ≤ p` and `1 ≤ q`, `HasDistributionalTimeDeriv i0 i1 T p q u v` says that
`v` is the distributional time derivative of `t ↦ i1 (i0 (u t))` on `(0, T)`.
For every smooth scalar function `φ` on ℝ with compact support in ℝ that
vanishes outside `(0, T)`, the integral of `φ′(t) • i1 (i0 (u t))` over `(0, T)`
equals the negative of the integral of `φ(t) • v(t)` there. -/
noncomputable def HasDistributionalTimeDeriv
    {X0 X X1 : Type*}
    [NormedAddCommGroup X0] [NormedSpace ℝ X0]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X1] [NormedSpace ℝ X1] [CompleteSpace X1]
    (i0 : X0 →L[ℝ] X) (i1 : X →L[ℝ] X1)
    (T : ℝ) (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : ↥(MeasureTheory.Lp X0 p (volume.restrict (Set.Ioo 0 T))))
    (v : ↥(MeasureTheory.Lp X1 q (volume.restrict (Set.Ioo 0 T)))) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    Function.support φ ⊆ Set.Ioo 0 T →
    ∫ t, (deriv φ t) • (i1 (i0 (u t))) ∂(volume.restrict (Set.Ioo 0 T)) =
      - ∫ t, (φ t) • (v t) ∂(volume.restrict (Set.Ioo 0 T))

/-- Continuous representative of a Bochner trajectory on `[0, T]`.

`IsContinuousRepresentative i0 T p u c` says the continuous map `c : C([0, T], X)`
agrees almost everywhere on `(0, T)` with `t ↦ i0 (u t)`. -/
noncomputable def IsContinuousRepresentative
    {X0 X : Type*}
    [NormedAddCommGroup X0] [NormedSpace ℝ X0]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (i0 : X0 →L[ℝ] X) (T : ℝ) (p : ENNReal)
    (u : ↥(MeasureTheory.Lp X0 p (volume.restrict (Set.Ioo 0 T))))
    (c : C(Set.Icc 0 T, X)) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), ∀ h : t ∈ Set.Icc 0 T, c ⟨t, h⟩ = i0 (u t)

/-- **Aubin–Lions–Simon compactness theorem.** Let `X0`, `X`, `X1` be real Banach
spaces with continuous embeddings `X0 ↪ X ↪ X1` such that `X0 ↪↪ X` is compact,
and let `T > 0`. Let `F` be a bounded subset of `L^p(0, T; X0)` whose
distributional time derivatives form a bounded subset of `L^q(0, T; X1)`. Then
`F` is relatively compact in `L^p(0, T; X)` when `1 ≤ p < ∞` and `1 ≤ q ≤ ∞`,
and relatively compact in `C([0, T]; X)` (via continuous representatives) when
`p = ∞` and `1 < q ≤ ∞`.

Relative compactness is stated as compactness of the closure. The bounds
`q ≤ ∞` are automatic for `ENNReal`; `1 ≤ p` and `1 ≤ q` are `Fact` binders
supplying the `L^p` normed-space instances.

Sources: J. Simon, Compact sets in the space `L^p(0, T; B)`,
_Ann. Mat. Pura Appl._ 146 (1987), 65–96, Section 8, Corollary 4, p. 85
(https://doi.org/10.1007/BF01762360); R. Temam, _Navier–Stokes Equations:
Theory and Numerical Analysis_, AMS Chelsea, 2001, Chapter III, Section 2.2,
Theorem 2.1, p. 271 (https://doi.org/10.1090/chel/343). -/
theorem aubin_lions_simon
    {X0 X X1 : Type*}
    [NormedAddCommGroup X0] [NormedSpace ℝ X0] [CompleteSpace X0]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup X1] [NormedSpace ℝ X1] [CompleteSpace X1]
    (i0 : X0 →L[ℝ] X) (i1 : X →L[ℝ] X1)
    (h0_compact : IsCompactOperator (i0 : X0 → X))
    (h0_inj : Function.Injective i0)
    (h1_inj : Function.Injective i1)
    (T : ℝ) (hT : 0 < T)
    (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (F : Set ↥(MeasureTheory.Lp X0 p (volume.restrict (Set.Ioo 0 T))))
    (D : ↥(MeasureTheory.Lp X0 p (volume.restrict (Set.Ioo 0 T))) →
      ↥(MeasureTheory.Lp X1 q (volume.restrict (Set.Ioo 0 T))))
    (hF_bdd : Bornology.IsBounded F)
    (hD : ∀ u ∈ F, HasDistributionalTimeDeriv i0 i1 T p q u (D u))
    (hD_bdd : Bornology.IsBounded (D '' F)) :
    (p < ⊤ → IsCompact (closure (ContinuousLinearMap.compLp i0 '' F))) ∧
    (p = ⊤ → 1 < q → ∃ toCont : ↥(MeasureTheory.Lp X0 p (volume.restrict (Set.Ioo 0 T))) →
      C(Set.Icc 0 T, X),
      (∀ u ∈ F, IsContinuousRepresentative i0 T p u (toCont u)) ∧
      IsCompact (closure (toCont '' F))) := by
  constructor
  · intro hp
    exact AubinLionsSimon.compactness_finite_exponent i0 i1 h0_compact h0_inj h1_inj
      hT hp.ne hF_bdd hD_bdd hD
  · intro hp hq
    subst p
    exact AubinLionsSimon.compactness_continuous_representatives i0 i1 h0_compact h1_inj
      hT hq hF_bdd hD_bdd hD

end WantedExt.Analysis.AubinLionsSimonWanted
