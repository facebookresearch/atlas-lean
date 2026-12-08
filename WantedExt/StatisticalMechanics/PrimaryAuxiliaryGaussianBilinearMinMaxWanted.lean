/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Order.Compact

/-! # Primary and auxiliary Gaussian bilinear min-max problems -/

@[expose] public section

open InnerProductSpace Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace WantedExt.StatisticalMechanics

noncomputable def primaryBilinearObjective {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ i : Fin m, (u : Fin m → ℝ) i * ((G *ᵥ (w : Fin n → ℝ)) i)) + ψ (w, u)

noncomputable def auxiliaryCoupledObjective {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖w‖ * ⟪g, u⟫_ℝ + ‖u‖ * ⟪h, w⟫_ℝ + ψ (w, u)

noncomputable def primaryMinMaxValue {m n : ℕ}
    (Sw : Set (EuclideanSpace ℝ (Fin n))) (Su : Set (EuclideanSpace ℝ (Fin m)))
    (ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sInf ((fun w => sSup ((fun u => primaryBilinearObjective ψ G w u) '' Su)) '' Sw)

noncomputable def auxiliaryMinMaxValue {m n : ℕ}
    (Sw : Set (EuclideanSpace ℝ (Fin n))) (Su : Set (EuclideanSpace ℝ (Fin m)))
    (ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf ((fun w => sSup ((fun u => auxiliaryCoupledObjective ψ g h w u) '' Su)) '' Sw)

/-- **Primary and auxiliary Gaussian bilinear min-max problems.**

Let `m, n ≥ 1`, let `Sw ⊆ ℝⁿ` and `Su ⊆ ℝᵐ` be nonempty compact sets, and let
`ψ : ℝⁿ × ℝᵐ → ℝ` be deterministic and continuous on `Sw × Su`. On a probability space
`(Ω, μ)`, let `G`, `g`, `h`, and `γ` be measurable. Each entry of `G`, coordinate of `g`
and `h`, and scalar `γ` has law `N(0, 1)`. All entries of `G` together with `γ` are
mutually independent, and all coordinates of `(g, h)` are mutually independent.

The pair `p = (Φ, φ)` has, for every `ω`, the defining equations
`Φ(ω) = min_{w ∈ Sw} max_{u ∈ Su} (uᵀ G(ω) w + ψ(w, u))` and
`φ(ω) = min_{w ∈ Sw} max_{u ∈ Su} (‖w‖₂ ⟪g(ω), u⟫ + ‖u‖₂ ⟪h(ω), w⟫ + ψ(w, u))`.
Here the extrema are represented by image-based `sInf` and `sSup`, `uᵀ G w` is
`∑ i, u i * (G *ᵥ w) i`, and all norms and inner products are Euclidean.

Set `X(ω, w, u) = uᵀ G(ω) w + γ(ω) ‖w‖ ‖u‖` and
`Y(ω, w, u) = ‖w‖ ⟪g(ω), u⟫ + ‖u‖ ⟪h(ω), w⟫`. For `w ∈ Sw` and `u ∈ Su`,
both second moments equal `2 ‖w‖² ‖u‖²`. For `w, w' ∈ Sw` and `u, u' ∈ Su`,
`E[X(w,u) X(w',u')] - E[Y(w,u) Y(w',u')]` equals
`(‖w‖ ‖w'‖ - ⟪w, w'⟫) (‖u‖ ‖u'‖ - ⟪u, u'⟫)`, is nonnegative, and is zero
whenever `w = w'` or `u = u'`. Expectations are integrals against `μ`; the centered
Gaussian fields' second moments are their variances. No independence between
`G` and `(g, h)` is assumed.

Sources: C. Thrampoulidis, S. Oymak, and B. Hassibi, "Regularized Linear Regression: A
Precise Analysis of the Estimation Error", Proceedings of Machine Learning Research (COLT)
40 (2015), 1683–1709, §2–3, https://proceedings.mlr.press/v40/Thrampoulidis15.html;
C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized
M-Estimators in High Dimensions", IEEE Transactions on Information Theory 64 (2018),
5592–5628, §II, https://doi.org/10.1109/TIT.2018.2840720. -/
public def_wanted primaryAuxiliaryGaussianBilinearMinMax
    (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (Sw : Set (EuclideanSpace ℝ (Fin n)))
    (Su : Set (EuclideanSpace ℝ (Fin m)))
    (hSw_nonempty : Sw.Nonempty) (hSu_nonempty : Su.Nonempty)
    (hSw_compact : IsCompact Sw) (hSu_compact : IsCompact Su)
    (ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (hψ : ContinuousOn ψ (Sw ×ˢ Su))
    (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → Matrix (Fin m) (Fin n) ℝ)
    (g : Ω → EuclideanSpace ℝ (Fin m))
    (h : Ω → EuclideanSpace ℝ (Fin n))
    (γ : Ω → ℝ)
    (hG_meas : Measurable G)
    (hg_meas : Measurable g)
    (hh_meas : Measurable h)
    (hγ_meas : Measurable γ)
    (hG_law : ∀ i j, HasLaw (fun ω => G ω i j) (gaussianReal 0 1) μ)
    (hγ_law : HasLaw γ (gaussianReal 0 1) μ)
    (hGγ_indep : iIndepFun
      (fun s : Option (Fin m × Fin n) => fun ω =>
        match s with
        | none => γ ω
        | some ij => G ω ij.1 ij.2) μ)
    (hg_law : ∀ i, HasLaw (fun ω => ((g ω : Fin m → ℝ) i)) (gaussianReal 0 1) μ)
    (hh_law : ∀ j, HasLaw (fun ω => ((h ω : Fin n → ℝ) j)) (gaussianReal 0 1) μ)
    (hgh_indep : iIndepFun
      (fun s : Fin m ⊕ Fin n => fun ω =>
        match s with
        | .inl i => ((g ω : Fin m → ℝ) i)
        | .inr j => ((h ω : Fin n → ℝ) j)) μ) :
    let X := fun (ω : Ω) (w : EuclideanSpace ℝ (Fin n))
      (u : EuclideanSpace ℝ (Fin m)) =>
        (∑ i : Fin m, (u : Fin m → ℝ) i * ((G ω *ᵥ (w : Fin n → ℝ)) i)) +
          γ ω * ‖w‖ * ‖u‖
    let Y := fun (ω : Ω) (w : EuclideanSpace ℝ (Fin n))
      (u : EuclideanSpace ℝ (Fin m)) =>
        ‖w‖ * ⟪g ω, u⟫_ℝ + ‖u‖ * ⟪h ω, w⟫_ℝ
    { p : (Ω → ℝ) × (Ω → ℝ) //
      (∀ ω, p.1 ω = primaryMinMaxValue Sw Su ψ (G ω) ∧
        p.2 ω = auxiliaryMinMaxValue Sw Su ψ (g ω) (h ω)) ∧
      (∀ w ∈ Sw, ∀ u ∈ Su,
        (∫ ω, (X ω w u) ^ 2 ∂μ) = 2 * ‖w‖ ^ 2 * ‖u‖ ^ 2 ∧
        (∫ ω, (Y ω w u) ^ 2 ∂μ) = 2 * ‖w‖ ^ 2 * ‖u‖ ^ 2) ∧
      (∀ w ∈ Sw, ∀ w' ∈ Sw, ∀ u ∈ Su, ∀ u' ∈ Su,
        let gap := (∫ ω, X ω w u * X ω w' u' ∂μ) -
          (∫ ω, Y ω w u * Y ω w' u' ∂μ)
        gap = (‖w‖ * ‖w'‖ - ⟪w, w'⟫_ℝ) * (‖u‖ * ‖u'‖ - ⟪u, u'⟫_ℝ) ∧
          0 ≤ gap) ∧
      (∀ w ∈ Sw, ∀ w' ∈ Sw, ∀ u ∈ Su, ∀ u' ∈ Su,
        w = w' ∨ u = u' →
          (∫ ω, X ω w u * X ω w' u' ∂μ) -
            (∫ ω, Y ω w u * Y ω w' u' ∂μ) = 0) }

end WantedExt.StatisticalMechanics
