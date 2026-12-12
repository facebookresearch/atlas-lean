/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.PhylogeneticTreeSpaceDefs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Confidence sets for the Fréchet mean phylogenetic tree in BHV space

In the space of metric phylogenetic trees of Billera, Holmes and Vogtmann, the Fréchet mean of a
distribution of trees is estimated by the Fréchet mean of a sample. Away from the boundaries of
the maximal cells the modified log map turns a neighbourhood of the mean into a Euclidean chart,
the sample mean satisfies a central limit theorem in that chart, and Hotelling's `T²` pivot
gives an asymptotic confidence set for the mean tree, pulled back to tree space.

The space, its distance and the common-orthant relation are the repository's `TreeSpace`,
`bhvDist` and `SameOrthant`. The modified log map is not defined here from the geodesics: the
page fixes the ordering of its components by the convention of Barden, Le and Owen, which the
page does not reproduce, so `IsModifiedLogMap` carries the properties the page gives it —
`Φ_{T°}(T°)` is the vector of internal edge lengths of `T°`, the displacement from it has the
length of the geodesic, and inside the orthant of `T°` the map returns the edge lengths.

## Source

A. Willis, "Confidence sets for phylogenetic trees", *Journal of the American Statistical
Association* 114 (2019), 235–244, doi:10.1080/01621459.2017.1395342; read in arXiv:1607.08288,
Theorem 1 (due to Barden, Le and Owen), Proposition 1 and Section 4.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace WantedExt.Biology.Phylogenetics.BHVFrechetConfidenceWanted

open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted

variable {n m : ℕ}

/-- The Fréchet function `G(u) = ∫ d(q, u)² F(dq)` of a distribution of trees. -/
noncomputable def frechetFunction [MeasurableSpace (TreeSpace n)] (F : Measure (TreeSpace n))
    (u : TreeSpace n) : ℝ :=
  ∫ q, bhvDist q u ^ 2 ∂F

/-- `T` is a Fréchet mean of `F`: it minimizes the Fréchet function. -/
def IsFrechetMean [MeasurableSpace (TreeSpace n)] (F : Measure (TreeSpace n))
    (T : TreeSpace n) : Prop :=
  ∀ u, frechetFunction F T ≤ frechetFunction F u

/-- `T` is a Fréchet mean of the sample `pts`. -/
def IsSampleFrechetMean {N : ℕ} (pts : Fin N → TreeSpace n) (T : TreeSpace n) : Prop :=
  ∀ u, ∑ i, bhvDist (pts i) T ^ 2 ≤ ∑ i, bhvDist (pts i) u ^ 2

/-- The modified log map `Φ` of the page, in the coordinates named by `idx`: at the base tree it
returns the vector of internal edge lengths, the displacement from that vector has the length of
the geodesic, and on the orthant of the base tree it returns the edge lengths of its argument. -/
structure IsModifiedLogMap (idx : Fin m → Finset (Fin (n + 1)))
    (Φ : TreeSpace n → TreeSpace n → EuclideanSpace ℝ (Fin m)) : Prop where
  idx_injective : Function.Injective idx
  base : ∀ (T₀ : TreeSpace n) (j : Fin m), Φ T₀ T₀ j = T₀.1 (idx j)
  length : ∀ T₀ T : TreeSpace n, ‖Φ T₀ T - Φ T₀ T₀‖ = bhvDist T₀ T
  orthant : ∀ T₀ T : TreeSpace n, SameOrthant T₀ T → ∀ j : Fin m, Φ T₀ T j = T.1 (idx j)

/-- The tree `T` lies in a top-dimensional stratum: all `m` coordinates of its length function
are positive. -/
def IsTopDimensional (idx : Fin m → Finset (Fin (n + 1))) (T : TreeSpace n) : Prop :=
  ∀ j : Fin m, 0 < T.1 (idx j)

/-- The set `D_T` of trees on the boundaries of the maximal cells of `T`: the trees sharing an
orthant with `T` that have a vanishing coordinate. -/
def cellBoundary (idx : Fin m → Finset (Fin (n + 1))) (T : TreeSpace n) : Set (TreeSpace n) :=
  {q | SameOrthant T q ∧ ∃ j : Fin m, q.1 (idx j) = 0}

/-- The sample mean of the chart values `Φ_{T̂}(T_i)`. -/
noncomputable def chartMean {N : ℕ} (Φ : TreeSpace n → TreeSpace n → EuclideanSpace ℝ (Fin m))
    (That : TreeSpace n) (pts : Fin N → TreeSpace n) (j : Fin m) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, Φ That (pts i) j

/-- The sample covariance of the chart values. -/
noncomputable def chartCovariance {N : ℕ}
    (Φ : TreeSpace n → TreeSpace n → EuclideanSpace ℝ (Fin m)) (That : TreeSpace n)
    (pts : Fin N → TreeSpace n) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k => ((N : ℝ) - 1)⁻¹ * ∑ i,
    (Φ That (pts i) j - chartMean Φ That pts j) * (Φ That (pts i) k - chartMean Φ That pts k)

/-- `q` is the `1 - α` quantile of the `F` distribution with `d₁` and `d₂` degrees of freedom:
for independent chi-squared variables with those degrees of freedom, the ratio of their averages
is at most `q` with probability `1 - α`. -/
def IsFQuantile (d₁ d₂ : ℕ) (α q : ℝ) : Prop :=
  ((gammaMeasure (d₁ / 2 : ℝ) (1 / 2)).prod (gammaMeasure (d₂ / 2 : ℝ) (1 / 2)))
      {p : ℝ × ℝ | p.1 / d₁ / (p.2 / d₂) ≤ q} = ENNReal.ofReal (1 - α)

/-- The confidence set of the page: the trees whose chart value is within the Hotelling ellipsoid
around the sample mean of the chart values. -/
def confidenceSet {N : ℕ} (Φ : TreeSpace n → TreeSpace n → EuclideanSpace ℝ (Fin m))
    (That : TreeSpace n) (pts : Fin N → TreeSpace n) (q : ℝ) : Set (TreeSpace n) :=
  {T₀ | (fun j => chartMean Φ That pts j - Φ That T₀ j) ⬝ᵥ
      ((chartCovariance Φ That pts)⁻¹ *ᵥ fun j => chartMean Φ That pts j - Φ That T₀ j) <
    (m : ℝ) * ((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - m)) * q}

/-- **A central limit theorem for the sample Fréchet mean** (Theorem 1 of the source, due to
Barden, Le and Owen).

Let `T₁, T₂, …` be independent trees with law `F` whose Fréchet function is finite, let `T*` be a
Fréchet mean of `F` lying in a top-dimensional stratum with `F (D_{T*}) = 0`, and let `T̂_N` be a
Fréchet mean of the first `N` of the sample. Then in the chart of the modified log map

`√N (Φ_{T̂_N}(T̂_N) - Φ_{T*}(T*))`

converges in distribution to a centred Gaussian on `ℝ^m` whose covariance is determined by `F`.

Source: A. Willis, arXiv:1607.08288, Theorem 1. -/
theorem_wanted sample_frechet_mean_clt
    (n m : ℕ) [MeasurableSpace (TreeSpace n)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Measure (TreeSpace n)) [IsProbabilityMeasure F]
    (idx : Fin m → Finset (Fin (n + 1)))
    (Φ : TreeSpace n → TreeSpace n → EuclideanSpace ℝ (Fin m)) (hΦ : IsModifiedLogMap idx Φ)
    (T : ℕ → Ω → TreeSpace n) (hmeas : ∀ i, Measurable (T i))
    (hindep : iIndepFun T P) (hlaw : ∀ i, Measure.map (T i) P = F)
    (That : ℕ → Ω → TreeSpace n)
    (hThat : ∀ N ω, IsSampleFrechetMean (fun i : Fin N => T i ω) (That N ω))
    (Tstar : TreeSpace n) (hTstar : IsFrechetMean F Tstar)
    (hfinite : ∀ u : TreeSpace n, Integrable (fun q => bhvDist q u ^ 2) F)
    (htop : IsTopDimensional idx Tstar) (hD : F (cellBoundary idx Tstar) = 0) :
    ∃ Sig : Matrix (Fin m) (Fin m) ℝ,
      ∀ g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin m)) ℝ,
        Tendsto (fun N : ℕ => ∫ ω, g (Real.sqrt N • (Φ (That N ω) (That N ω) - Φ Tstar Tstar)) ∂P)
          atTop (𝓝 (∫ x, g x ∂(multivariateGaussian 0 Sig)))

/-- **The estimated log map is consistent** (Proposition 1 of the source). If the Fréchet mean
`T*` is not on an orthant boundary and `∫ d(0, T)² dF(T) < ∞`, where `0` is the star tree, then
for every fixed tree `t` the chart at the sample Fréchet mean converges almost surely to the
chart at the mean: `Φ_{T̂_N}(t) → Φ_{T*}(t)`.

Source: A. Willis, arXiv:1607.08288, Proposition 1. -/
theorem_wanted estimated_log_map_consistent
    (n m : ℕ) [MeasurableSpace (TreeSpace n)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Measure (TreeSpace n)) [IsProbabilityMeasure F]
    (idx : Fin m → Finset (Fin (n + 1)))
    (Φ : TreeSpace n → TreeSpace n → EuclideanSpace ℝ (Fin m)) (hΦ : IsModifiedLogMap idx Φ)
    (T : ℕ → Ω → TreeSpace n) (hmeas : ∀ i, Measurable (T i))
    (hindep : iIndepFun T P) (hlaw : ∀ i, Measure.map (T i) P = F)
    (That : ℕ → Ω → TreeSpace n)
    (hThat : ∀ N ω, IsSampleFrechetMean (fun i : Fin N => T i ω) (That N ω))
    (star : TreeSpace n) (hstar : ∀ C, star.1 C = 0)
    (Tstar : TreeSpace n) (hTstar : IsFrechetMean F Tstar) (htop : IsTopDimensional idx Tstar)
    (hfinite : Integrable (fun q => bhvDist star q ^ 2) F) :
    ∀ t : TreeSpace n, ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => Φ (That N ω) t) atTop (𝓝 (Φ Tstar t))

/-- **An asymptotic confidence set for the Fréchet mean tree** (Section 4 of the source). Under
the hypotheses of the central limit theorem, with `q` the `1 - α` quantile of the `F`
distribution with `m` and `N - m` degrees of freedom, the Hotelling ellipsoid pulled back
through the estimated log map covers the Fréchet mean with asymptotic probability `1 - α`. It
may contain trees of several topologies near the mean.

Source: A. Willis, arXiv:1607.08288, Section 4. -/
theorem_wanted bhv_frechet_mean_confidence_set
    (n m : ℕ) [MeasurableSpace (TreeSpace n)] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Measure (TreeSpace n)) [IsProbabilityMeasure F]
    (idx : Fin m → Finset (Fin (n + 1)))
    (Φ : TreeSpace n → TreeSpace n → EuclideanSpace ℝ (Fin m)) (hΦ : IsModifiedLogMap idx Φ)
    (T : ℕ → Ω → TreeSpace n) (hmeas : ∀ i, Measurable (T i))
    (hindep : iIndepFun T P) (hlaw : ∀ i, Measure.map (T i) P = F)
    (That : ℕ → Ω → TreeSpace n)
    (hThat : ∀ N ω, IsSampleFrechetMean (fun i : Fin N => T i ω) (That N ω))
    (Tstar : TreeSpace n) (hTstar : IsFrechetMean F Tstar)
    (hfinite : ∀ u : TreeSpace n, Integrable (fun q => bhvDist q u ^ 2) F)
    (htop : IsTopDimensional idx Tstar) (hD : F (cellBoundary idx Tstar) = 0)
    (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (quant : ℕ → ℝ)
    (hquant : ∀ N, m < N → IsFQuantile m (N - m) α (quant N)) :
    Tendsto (fun N : ℕ => (P {ω | Tstar ∈
        confidenceSet Φ (That N ω) (fun i : Fin N => T i ω) (quant N)}).toReal)
      atTop (𝓝 (1 - α))

end WantedExt.Biology.Phylogenetics.BHVFrechetConfidenceWanted
