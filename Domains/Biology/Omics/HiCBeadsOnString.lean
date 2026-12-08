/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Probability.Statistics.PoissonLikelihood
public import MathlibExt.Topology.MetricSpace.SimilarityTransformation

/-!
# Bead configurations and contact rates of Hi-C loci

A genomic region is divided into `n` consecutive loci of equal size, and locus `i` is a bead at
`x i ∈ ℝ³` (`EuclideanSpace ℝ (Fin 3)`), so that the spatial distance between loci `i` and `j` is
`d i j = ‖x i - x j‖`. With `e i`, `g i` and `m i` the number of restriction fragment ends, the
mean GC content and the mean mappability of the fragment ends in locus `i`, the BACH model of
Hu et al. (2013) gives the Hi-C count `u i j` of paired-end reads joining loci `i < j` the Poisson
rate `θ i j` with

`log θ i j = β₀ + β₁ log d i j + βenz log (e i e j) + βgcc log (g i g j) + βmap log (m i m j)`,

and the off-diagonal counts the likelihood `L(x, β) = ∏_{i<j} θ i j ^ u i j e^{-θ i j} / u i j!`.
With a flat prior on the configuration and a prior density `π` on the coefficients, the posterior
density is proportional to `L(x, β) π(β)`. This file defines these objects; the joint law of the
counts is `Domains.Biology.Omics.HiCBeadsOnString.contactCountLaw`, in
`Domains.Biology.Omics.HiCBeadsOnStringModel`.

## Main definitions

* `LocusPair n`: the pairs `(i, j)` of loci with `i < j`, which index the off-diagonal entries of a
  symmetric `n × n` contact matrix.
* `Configuration n`: bead positions `Fin n → EuclideanSpace ℝ (Fin 3)`.
* `LocusFeatures n`: the fragment-end counts, GC contents and mappabilities of the loci.
* `Coefficients`: the coefficients `β₀`, `β₁`, `βenz`, `βgcc`, `βmap`, and
  `Coefficients.rescale β c`, the coefficients with `β₀` replaced by `β₀ - β₁ log c`.
* `logRate F β i j d`: the linear predictor of loci `i`, `j` at spatial distance `d`.
* `contactRate F β x i j`: the rate `θ i j` of the configuration `x`.
* `likelihood F β x u`: the likelihood `L(x, β)` of the off-diagonal counts `u`.
* `posteriorDensity F π β x u`: the unnormalized posterior density `L(x, β) π(β)`.

## Main results

* `dist_eq_sqrt`: the spatial distance is
  `√((x i 0 - x j 0)² + (x i 1 - x j 1)² + (x i 2 - x j 2)²)`.
* `strictAntiOn_exp_logRate`: for `β₁ < 0` the rate strictly decreases in the spatial distance on
  `(0, ∞)`.
* `contactRate_eq_of_congruent`, `likelihood_eq_of_congruent`: the rates and the likelihood depend
  on the configuration only through its pairwise distances, so they are unchanged by rigid motions
  and reflections.
* `contactRate_of_dist_eq_mul`, `likelihood_of_dist_eq_mul`: for pairwise distinct bead positions,
  multiplying every distance by `r > 0` and replacing `β₀` by `β₀ - β₁ log r` leaves the rates and
  the likelihood unchanged.
* `likelihood_smul_linearIsometry_add`: for pairwise distinct bead positions, every `c > 0`,
  linear isometry `Q` of `ℝ³` and translation `t`,
  `L(x, β) = L(i ↦ c • Q (x i) + t, β')` with `β' = β.rescale c`.
* `posteriorDensity_smul_linearIsometry_add`: the same holds for the unnormalized posterior
  density when the prior density takes the same value at `β` and at `β.rescale c`.

## Implementation notes

The definitions take every real argument. At a zero distance or a nonpositive feature product,
Lean's `log 0 = 0` and `log (-a) = log a` give junk values of the linear predictor. The rescaling
results assume pairwise distinct bead positions, so that every distance between two loci is
positive.

## References

* M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
  inference of spatial organizations of chromosomes", *PLoS Computational Biology* 9 (2013)
  e1002893, <https://doi.org/10.1371/journal.pcbi.1002893>, Methods, "The BACH algorithm", and
  Text S1, Sections 1.1, 1.2.1 and 1.4.
-/

@[expose] public section

open Real
open MathlibExt.Probability.Statistics.PoissonLikelihood

namespace Domains.Biology.Omics.HiCBeadsOnString

/-- **Pairs of loci of a Hi-C contact matrix.** The pairs `(i, j)` of loci `i j : Fin n` with
`i < j`; they index the off-diagonal entries `u i j` of a symmetric `n × n` contact matrix.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", second paragraph (the symmetric contact matrix `U`) and the joint
likelihood display (the product over `1 ≤ i < j ≤ n`). -/
abbrev LocusPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- **Bead configuration of the loci.** The positions `x i ∈ ℝ³` of the beads representing the
loci `i : Fin n`, as points of `EuclideanSpace ℝ (Fin 3)`.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", first paragraph. -/
abbrev Configuration (n : ℕ) : Type := Fin n → EuclideanSpace ℝ (Fin 3)

/-- **Local genomic features of the loci.** For each locus `i`, `fragmentEnds i` is the number
`e i` of restriction fragment ends in it, `gcContent i` the mean GC content `g i` and
`mappability i` the mean mappability score `m i` of those fragment ends.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", third paragraph. -/
structure LocusFeatures (n : ℕ) where
  /-- The number `e i` of restriction fragment ends in locus `i`. -/
  fragmentEnds : Fin n → ℝ
  /-- The mean GC content `g i` of the fragment ends in locus `i`. -/
  gcContent : Fin n → ℝ
  /-- The mean mappability score `m i` of the fragment ends in locus `i`. -/
  mappability : Fin n → ℝ

/-- **Coefficients of the Hi-C contact-rate model.** The intercept `β₀`, the distance coefficient
`β₁` and the coefficients `βenz`, `βgcc` and `βmap` of the enzyme, GC-content and mappability
effects.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the Poisson model display, and Text S1, Section 1.1 (the nuisance
parameters `β = (β₀, β₁, βenz, βgcc, βmap)`). -/
structure Coefficients where
  /-- The intercept `β₀`. -/
  β₀ : ℝ
  /-- The coefficient `β₁` of the log spatial distance. -/
  β₁ : ℝ
  /-- The coefficient `βenz` of the enzyme effect. -/
  βenz : ℝ
  /-- The coefficient `βgcc` of the GC-content effect. -/
  βgcc : ℝ
  /-- The coefficient `βmap` of the mappability effect. -/
  βmap : ℝ

/-- **Coefficients with a rescaled intercept.** `β.rescale c` has the coefficients of `β` except
the intercept, which is `β₀ - β₁ log c`.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Text S1, Section 1.4, "Normalization of the scale". -/
noncomputable def Coefficients.rescale (β : Coefficients) (c : ℝ) : Coefficients :=
  { β with β₀ := β.β₀ - β.β₁ * log c }

variable {n : ℕ}

/-- **Linear predictor of a pair of loci at a spatial distance.** For loci `i`, `j` with features
`F` at spatial distance `d`, the value
`β₀ + β₁ log d + βenz log (e i e j) + βgcc log (g i g j) + βmap log (m i m j)`. It is defined for
every real `d`; at `d = 0` Lean's `log 0 = 0` makes the distance term `0`.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the Poisson model display. -/
noncomputable def logRate (F : LocusFeatures n) (β : Coefficients) (i j : Fin n) (d : ℝ) : ℝ :=
  β.β₀ + β.β₁ * log d + β.βenz * log (F.fragmentEnds i * F.fragmentEnds j) +
    β.βgcc * log (F.gcContent i * F.gcContent j) +
    β.βmap * log (F.mappability i * F.mappability j)

/-- **Hi-C contact rate of a pair of loci.** For the configuration `x`, the Poisson rate
`θ i j = exp (logRate F β i j (dist (x i) (x j)))` of the count of paired-end reads joining loci
`i` and `j`.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the Poisson model display. -/
noncomputable def contactRate (F : LocusFeatures n) (β : Coefficients) (x : Configuration n)
    (i j : Fin n) : ℝ :=
  exp (logRate F β i j (dist (x i) (x j)))

/-- **Likelihood of the off-diagonal Hi-C counts.** For counts `u p` on the pairs `p = (i, j)`
with `i < j`, the product `∏_{i<j} e^{-θ i j} θ i j ^ u i j / u i j!` of the Poisson
probabilities, written with `poissonLik`.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the joint likelihood display. -/
noncomputable def likelihood (F : LocusFeatures n) (β : Coefficients) (x : Configuration n)
    (u : LocusPair n → ℕ) : ℝ :=
  ∏ p : LocusPair n, poissonLik (contactRate F β x p.1.1 p.1.2) (u p)

/-- **Unnormalized posterior density of the configuration and the coefficients.** For a prior
density `prior` on the coefficients, the value `likelihood F β x u * prior β`: the right side of
`π(x, β | u) ∝ L(x, β) π(β)` for the flat prior on the configuration.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the joint posterior display (non-informative priors). -/
noncomputable def posteriorDensity (F : LocusFeatures n) (prior : Coefficients → ℝ)
    (β : Coefficients) (x : Configuration n) (u : LocusPair n → ℕ) : ℝ :=
  likelihood F β x u * prior β

/-- **Spatial distance of two loci in coordinates.** For every configuration `x` and loci `i`,
`j`, the spatial distance is
`dist (x i) (x j) = √((x i 0 - x j 0)² + (x i 1 - x j 1)² + (x i 2 - x j 2)²)`.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the display defining `d_ij`. -/
theorem dist_eq_sqrt (x : Configuration n) (i j : Fin n) :
    dist (x i) (x j) =
      √((x i 0 - x j 0) ^ 2 + (x i 1 - x j 1) ^ 2 + (x i 2 - x j 2) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]

/-- **Hi-C contact rates are positive.** For all features, coefficients, configurations and loci,
`0 < contactRate F β x i j`.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the Poisson model display. -/
theorem contactRate_pos (F : LocusFeatures n) (β : Coefficients) (x : Configuration n)
    (i j : Fin n) : 0 < contactRate F β x i j :=
  exp_pos _

/-- **The contact rate falls with spatial distance.** For all features `F`, loci `i`, `j` and
coefficients with `β₁ < 0`, the rate `d ↦ exp (logRate F β i j d)` is strictly decreasing on
`(0, ∞)`.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the sentence after the Poisson model display (`β₁` measures the
negative association, `β₁ < 0`, between the count and the spatial distance). -/
theorem strictAntiOn_exp_logRate (F : LocusFeatures n) {β : Coefficients} (hβ : β.β₁ < 0)
    (i j : Fin n) : StrictAntiOn (fun d => exp (logRate F β i j d)) (Set.Ioi 0) := by
  intro a ha b _ hab
  have hlog : log a < log b := log_lt_log (Set.mem_Ioi.mp ha) hab
  have hmul : β.β₁ * log b < β.β₁ * log a := mul_lt_mul_of_neg_left hlog hβ
  refine exp_lt_exp.mpr ?_
  simp only [logRate]
  linarith

/-- **The linear predictor under a change of scale.** For all features `F`, coefficients `β`,
loci `i`, `j`, every `c > 0` and every nonzero `d`,
`logRate F (β.rescale c) i j (c * d) = logRate F β i j d`.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the Poisson model display, and Text S1, Section 1.4,
"Normalization of the scale". -/
theorem logRate_rescale_mul (F : LocusFeatures n) (β : Coefficients) (i j : Fin n) {c d : ℝ}
    (hc : 0 < c) (hd : d ≠ 0) : logRate F (β.rescale c) i j (c * d) = logRate F β i j d := by
  simp only [logRate, Coefficients.rescale]
  rw [log_mul hc.ne' hd]
  ring

/-- **Contact rates depend only on pairwise distances.** For all features `F`, coefficients `β`
and configurations `x`, `y` with `y` congruent to `x` (all pairwise distances equal), every
contact rate of `y` equals that of `x`.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the Poisson model display, and Text S1, Section 1.2.1 (the
coordinates of the first four loci are constrained without loss of generality). -/
theorem contactRate_eq_of_congruent (F : LocusFeatures n) (β : Coefficients)
    {x y : Configuration n} (h : Congruent y x) (i j : Fin n) :
    contactRate F β y i j = contactRate F β x i j := by
  rw [contactRate, contactRate, h.dist_eq i j]

/-- **Contact rates under scaled distances.** For all features `F` and coefficients `β`, every
`r > 0` and configurations `x`, `y` with `dist (y i) (y j) = r * dist (x i) (x j)` for all loci,
and loci `i`, `j` with distinct positions `x i ≠ x j`, the rate of `y` with coefficients
`β.rescale r` equals the rate of `x` with coefficients `β`.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the Poisson model display, and Text S1, Section 1.4,
"Normalization of the scale". -/
theorem contactRate_of_dist_eq_mul (F : LocusFeatures n) (β : Coefficients)
    {x y : Configuration n} {r : ℝ} (hr : 0 < r)
    (h : ∀ i j, dist (y i) (y j) = r * dist (x i) (x j)) {i j : Fin n} (hij : x i ≠ x j) :
    contactRate F (β.rescale r) y i j = contactRate F β x i j := by
  rw [contactRate, contactRate, h i j, logRate_rescale_mul F β i j hr (dist_ne_zero.mpr hij)]

/-- **The likelihood depends only on pairwise distances.** For all features `F`, coefficients
`β`, configurations `x`, `y` with `y` congruent to `x` (all pairwise distances equal) and counts
`u`, `likelihood F β y u = likelihood F β x u`.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the joint likelihood display, and Text S1, Section 1.2.1. -/
theorem likelihood_eq_of_congruent (F : LocusFeatures n) (β : Coefficients)
    {x y : Configuration n} (h : Congruent y x) (u : LocusPair n → ℕ) :
    likelihood F β y u = likelihood F β x u := by
  simp only [likelihood, contactRate_eq_of_congruent F β h]

/-- **The likelihood under scaled distances.** For all features `F` and coefficients `β`, every
`r > 0`, every configuration `x` with pairwise distinct bead positions, every configuration `y`
with `dist (y i) (y j) = r * dist (x i) (x j)` for all loci, and all counts `u`,
`likelihood F (β.rescale r) y u = likelihood F β x u`.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the joint likelihood display, and Text S1, Section 1.4,
"Normalization of the scale". -/
theorem likelihood_of_dist_eq_mul (F : LocusFeatures n) (β : Coefficients)
    {x y : Configuration n} {r : ℝ} (hr : 0 < r) (hx : Function.Injective x)
    (h : ∀ i j, dist (y i) (y j) = r * dist (x i) (x j)) (u : LocusPair n → ℕ) :
    likelihood F (β.rescale r) y u = likelihood F β x u := by
  unfold likelihood
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [contactRate_of_dist_eq_mul F β hr h (hx.ne (ne_of_lt p.2))]

/-- **Similarity invariance of the likelihood.** For all features `F`, coefficients `β`, every
`c > 0`, linear isometry `Q` of `ℝ³`, translation `t`, configuration `x` with pairwise distinct
bead positions and counts `u`, replacing each `x i` by `c • Q (x i) + t` and `β` by
`β.rescale c` leaves the likelihood unchanged.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the joint likelihood display, and Text S1, Sections 1.2.1 and 1.4
(the scale parameter `β₀` is not identifiable with the structure under any similarity
transformation). -/
theorem likelihood_smul_linearIsometry_add (F : LocusFeatures n) (β : Coefficients) {c : ℝ}
    (hc : 0 < c) (Q : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (t : EuclideanSpace ℝ (Fin 3)) {x : Configuration n} (hx : Function.Injective x)
    (u : LocusPair n → ℕ) :
    likelihood F (β.rescale c) (fun i => c • Q (x i) + t) u = likelihood F β x u :=
  likelihood_of_dist_eq_mul F β hc hx
    (fun i j => by rw [dist_smul_linearIsometry_add, abs_of_pos hc]) u

/-- **Similarity invariance of the posterior density.** For all features `F`, coefficients `β`,
every `c > 0`, linear isometry `Q` of `ℝ³`, translation `t`, configuration `x` with pairwise
distinct bead positions, counts `u` and every prior density `prior` on the coefficients with
`prior (β.rescale c) = prior β`, replacing each `x i` by `c • Q (x i) + t` and `β` by
`β.rescale c` leaves the unnormalized posterior density unchanged.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian
inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893,
Methods, "The BACH algorithm", the joint posterior display, and Text S1, Section 1.4. -/
theorem posteriorDensity_smul_linearIsometry_add (F : LocusFeatures n)
    {prior : Coefficients → ℝ} (β : Coefficients) {c : ℝ} (hc : 0 < c)
    (hprior : prior (β.rescale c) = prior β)
    (Q : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (t : EuclideanSpace ℝ (Fin 3)) {x : Configuration n} (hx : Function.Injective x)
    (u : LocusPair n → ℕ) :
    posteriorDensity F prior (β.rescale c) (fun i => c • Q (x i) + t) u =
      posteriorDensity F prior β x u := by
  rw [posteriorDensity, posteriorDensity, likelihood_smul_linearIsometry_add F β hc Q t hx u,
    hprior]

end Domains.Biology.Omics.HiCBeadsOnString
