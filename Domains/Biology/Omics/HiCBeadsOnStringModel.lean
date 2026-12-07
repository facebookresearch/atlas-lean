/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.HiCBeadsOnString
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Poisson.Basic
import MathlibExt.Probability.Distributions.PoissonKernel

/-!
# Poisson beads-on-a-string model of Hi-C contact counts

In the BACH model of Hu et al. (2013), the loci `i : Fin n` of a genomic region are beads at
positions `x i ∈ ℝ³`, and the off-diagonal Hi-C counts `u i j`, `i < j`, are independent with
`u i j ~ Poisson(θ i j)`, where

`log θ i j = β₀ + β₁ log d i j + βenz log (e i e j) + βgcc log (g i g j) + βmap log (m i m j)`

for the spatial distances `d i j = ‖x i - x j‖` and the local features `e`, `g`, `m` of the loci
(`Domains.Biology.Omics.HiCBeadsOnString.contactRate`). `contactCountLaw F β x` is the joint law
of the counts, the product over the pairs `i < j` of the Poisson laws.

## Main definitions

* `contactCountLaw F β x`: the joint law of the off-diagonal counts.

## Main results

* `contactCountLaw_real_singleton`: the law gives the counts `u` the probability
  `L(x, β) = ∏_{i<j} θ i j ^ u i j e^{-θ i j} / u i j!` (`likelihood`).
* `integral_contactCount`, `integral_contactCount_lt_of_dist_lt`: the mean of `u i j` is
  `θ i j`; for `β₁ < 0` it strictly decreases as the spatial distance of the two loci grows.
* `contactCountLaw_eq_of_congruent`: the law depends on the configuration only through its
  pairwise distances, so it is unchanged by rigid motions and reflections.
* `contactCountLaw_of_dist_eq_mul`: for pairwise distinct bead positions, multiplying every
  distance by `r > 0` and replacing `β₀` by `β₀ - β₁ log r` leaves the law unchanged, so the counts
  determine the configuration at most up to similarity transformations.
* `not_exists_dist_of_contactCountLaw`: for `n ≥ 2` loci and every coefficient vector `β`, no map
  from laws of the counts to distance matrices recovers the pairwise distances of every
  configuration with pairwise distinct bead positions from its law under `β.rescale c` for every
  `c > 0`: even with `β₁` and the feature coefficients known, the intercept and the absolute scale
  are not determined by the law.

## References

* M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
  inference of spatial organizations of chromosomes", *PLoS Computational Biology* 9 (2013)
  e1002893, <https://doi.org/10.1371/journal.pcbi.1002893>, Methods, "The BACH algorithm", Text
  S1, Sections 1.2.1 and 1.4, and Figure S2C–D.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open MathlibExt.Probability.Statistics.PoissonLikelihood

namespace Domains.Biology.Omics.HiCBeadsOnString

variable {n : ℕ}

/-- **Poisson beads-on-a-string model of Hi-C contact counts.** For features `F`, coefficients
`β` and a configuration `x`, the joint law on `LocusPair n → ℕ` of the off-diagonal counts:
the product measure `Measure.pi` over the pairs `i < j` of the Poisson laws
`poissonMeasure (θ i j)` with rates `θ i j = contactRate F β x i j` (positive, passed to
`poissonMeasure` through `Real.toNNReal`).

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the Poisson model display and the joint likelihood display. -/
noncomputable def contactCountLaw (F : LocusFeatures n) (β : Coefficients)
    (x : Configuration n) : Measure (LocusPair n → ℕ) :=
  Measure.pi fun p : LocusPair n =>
    poissonMeasure (contactRate F β x p.1.1 p.1.2).toNNReal

/-- **The Hi-C count law is a probability measure.** For all features, coefficients and
configurations, `contactCountLaw F β x` is a probability measure.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the Poisson model display. -/
instance (F : LocusFeatures n) (β : Coefficients) (x : Configuration n) :
    IsProbabilityMeasure (contactCountLaw F β x) := by
  unfold contactCountLaw
  infer_instance

/-- **The likelihood of the Hi-C counts.** For all features `F`, coefficients `β`,
configurations `x` and counts `u`, the law of the counts gives `u` the probability
`likelihood F β x u = ∏_{i<j} e^{-θ i j} θ i j ^ u i j / u i j!`.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the joint likelihood display. -/
theorem contactCountLaw_real_singleton (F : LocusFeatures n) (β : Coefficients)
    (x : Configuration n) (u : LocusPair n → ℕ) :
    (contactCountLaw F β x).real {u} = likelihood F β x u := by
  rw [contactCountLaw, pi_poissonMeasure_real_singleton, likelihood]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Real.coe_toNNReal _ (contactRate_pos F β x _ _).le, poissonLik]

/-- **The mean Hi-C count is the contact rate.** For all features `F`, coefficients `β`,
configurations `x` and pairs `p = (i, j)` with `i < j`, the mean of the count `u i j` under the
law of the counts is `θ i j = contactRate F β x i j`.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the Poisson model display and the sentence after it on the link
function (the linear predictors give the mean of the Poisson distribution). -/
theorem integral_contactCount (F : LocusFeatures n) (β : Coefficients) (x : Configuration n)
    (p : LocusPair n) :
    ∫ u, (u p : ℝ) ∂(contactCountLaw F β x) = contactRate F β x p.1.1 p.1.2 := by
  set μ : LocusPair n → Measure ℕ := fun q =>
    poissonMeasure (contactRate F β x q.1.1 q.1.2).toNNReal with hμ
  have hmap : (Measure.pi μ).map (Function.eval p) = μ p :=
    (measurePreserving_eval μ p).map_eq
  calc ∫ u, (u p : ℝ) ∂(contactCountLaw F β x)
      = ∫ k, (k : ℝ) ∂((Measure.pi μ).map (Function.eval p)) :=
        (integral_map (measurable_pi_apply p).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable).symm
    _ = ∫ k, (k : ℝ) ∂(μ p) := by rw [hmap]
    _ = contactRate F β x p.1.1 p.1.2 := by
        rw [hμ, integral_natCast_poissonMeasure, Real.coe_toNNReal _ (contactRate_pos F β x _ _).le]

/-- **Mean Hi-C counts fall with spatial distance.** For all features `F`, coefficients with
`β₁ < 0`, configurations `x`, `y` and pairs `p = (i, j)` with `i < j` such that
`0 < dist (x i) (x j) < dist (y i) (y j)`, the mean of the count `u i j` under the law of `y` is
smaller than under the law of `x`.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the sentence after the Poisson model display (`β₁ < 0`). -/
theorem integral_contactCount_lt_of_dist_lt (F : LocusFeatures n) {β : Coefficients}
    (hβ : β.β₁ < 0) {x y : Configuration n} (p : LocusPair n)
    (hx : 0 < dist (x p.1.1) (x p.1.2))
    (hxy : dist (x p.1.1) (x p.1.2) < dist (y p.1.1) (y p.1.2)) :
    ∫ u, (u p : ℝ) ∂(contactCountLaw F β y) < ∫ u, (u p : ℝ) ∂(contactCountLaw F β x) := by
  rw [integral_contactCount, integral_contactCount]
  exact strictAntiOn_exp_logRate F hβ p.1.1 p.1.2 hx (hx.trans hxy) hxy

/-- **The Hi-C count law depends only on pairwise distances.** For all features `F`,
coefficients `β` and configurations `x`, `y` with `y` congruent to `x` (all pairwise distances
equal), `contactCountLaw F β y = contactCountLaw F β x`; in particular the law is unchanged by
rigid motions and reflections of the configuration.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the Poisson model display, and Text S1, Section 1.2.1 (the
coordinates of the first four loci are constrained without loss of generality). -/
theorem contactCountLaw_eq_of_congruent (F : LocusFeatures n) (β : Coefficients)
    {x y : Configuration n} (h : Congruent y x) :
    contactCountLaw F β y = contactCountLaw F β x := by
  simp only [contactCountLaw, contactRate_eq_of_congruent F β h]

/-- **The Hi-C count law under scaled distances.** For all features `F` and coefficients `β`,
every `r > 0`, every configuration `x` with pairwise distinct bead positions and every
configuration `y` with `dist (y i) (y j) = r * dist (x i) (x j)` for all loci,
`contactCountLaw F (β.rescale r) y = contactCountLaw F β x`: the counts cannot distinguish `x`
from the configurations similar to it.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the Poisson model display, and Text S1, Section 1.4,
"Normalization of the scale" (the scale parameter `β₀` is not identifiable with the structure
under any similarity transformation). -/
theorem contactCountLaw_of_dist_eq_mul (F : LocusFeatures n) (β : Coefficients)
    {x y : Configuration n} {r : ℝ} (hr : 0 < r) (hx : Function.Injective x)
    (h : ∀ i j, dist (y i) (y j) = r * dist (x i) (x j)) :
    contactCountLaw F (β.rescale r) y = contactCountLaw F β x := by
  unfold contactCountLaw
  congr 1
  funext p
  rw [contactRate_of_dist_eq_mul F β hr h (hx.ne (ne_of_lt p.2))]

/-- **The Hi-C counts do not determine the absolute scale.** For `n ≥ 2` loci, all features `F`
and every coefficient vector `β`, there is no map `D` from laws on `LocusPair n → ℕ` to distance
matrices with `D (contactCountLaw F (β.rescale c) x) i j = dist (x i) (x j)` for every `c > 0`,
every configuration `x` with pairwise distinct bead positions and all loci `i`, `j`: even with
`β₁`, `βenz`, `βgcc` and `βmap` known, the counts cannot tell the intercept from the scale.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Text S1, Section 1.4, "Normalization of the scale", and Figure S2C–D (the scale is adjusted
against FISH distances). -/
theorem not_exists_dist_of_contactCountLaw (hn : 2 ≤ n) (F : LocusFeatures n) (β : Coefficients) :
    ¬ ∃ D : Measure (LocusPair n → ℕ) → Fin n → Fin n → ℝ,
      ∀ c : ℝ, 0 < c → ∀ x : Configuration n, Function.Injective x →
        D (contactCountLaw F (β.rescale c) x) = fun i j => dist (x i) (x j) := by
  rintro ⟨D, hD⟩
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 with he_def
  have he : ‖e‖ = 1 := by simp [he_def]
  have hdist (a b : ℝ) : dist (a • e) (b • e) = |a - b| := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
  set x : Configuration n := fun i => ((i : ℕ) : ℝ) • e with hx_def
  have hx : Function.Injective x := by
    intro a b hab
    have h0 : dist (x a) (x b) = 0 := by rw [hab, dist_self]
    rw [hx_def, hdist] at h0
    exact Fin.ext (by exact_mod_cast sub_eq_zero.mp (abs_eq_zero.mp h0))
  set y : Configuration n := fun i => (2 : ℝ) • x i with hy_def
  have hy : Function.Injective y :=
    (smul_right_injective (EuclideanSpace ℝ (Fin 3)) two_ne_zero).comp hx
  have hxy : ∀ i j, dist (y i) (y j) = 2 * dist (x i) (x j) := fun i j => by
    rw [hy_def, dist_smul₀, Real.norm_two]
  have hone : β.rescale 1 = β := by
    cases β
    simp [Coefficients.rescale]
  have h1 := hD 2 two_pos y hy
  have h0 := hD 1 one_pos x hx
  rw [hone] at h0
  rw [contactCountLaw_of_dist_eq_mul F β two_pos hx hxy, h0] at h1
  have h01 := congrFun (congrFun h1 ⟨0, by omega⟩) ⟨1, by omega⟩
  rw [hxy] at h01
  have hd : dist (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) = 1 := by
    rw [hx_def, hdist]
    norm_num
  rw [hd] at h01
  norm_num at h01

end Domains.Biology.Omics.HiCBeadsOnString
