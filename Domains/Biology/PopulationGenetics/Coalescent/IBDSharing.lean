/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.Kingman
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import MathlibExt.Probability.CompoundSum
import MathlibExt.Probability.Distributions.PoissonKernel
import MathlibExt.Probability.Process.PoissonProcess

/-!
# Expected IBD sharing from coalescence times and Erlang segment lengths

Two haploid genomes share, around a genomic site, the maximal haplotype inherited without
recombination from their most recent common ancestor at that site (identity by descent, IBD).
If that ancestor lived `t` generations ago (continuous time), the two genomes are separated by
`2t` meioses, and the distances (in Morgans) from the site to the first recombination
breakpoint on its left and on its right are independent exponential variables of rate `2t`.
Their sum, the genetic length `ℓ` of the shared segment covering the site, then has the Erlang
law with shape `2` and rate `2t`, of density `f(ℓ | t) = gammaPDFReal 2 (2t) ℓ`, which is
`(2t)² ℓ e^{-2tℓ}` for `ℓ ≥ 0` and `0` for `ℓ < 0`. If the coalescence time `T` at the site has
density `π` on `(0, ∞)`, the site lies in a shared segment whose length falls in `R = [u, v]`
with probability `∫₀^∞ π(t) ∫_{[u, v]} f(ℓ | t) dℓ dt` (Palamara–Pe'er 2013, Equation (1)), and
by linearity of expectation this is also the expected fraction of the genome shared through such
segments.

Units: coalescence times are in generations, genetic lengths in Morgans. In a Wright–Fisher
population of constant size `N_e`, `N_e` counts haploid genomes (gene copies, `M` in this
library's convention), so two lineages coalesce with probability `1 / N_e` per generation and
`s` generations are `s / N_e` coalescent time units.

## Main definitions

* `IsSiteModel P π T X Y`: at one site, `T` has the measurable, nonnegative density `π` on
  `(0, ∞)` and, given `T = t`, the left and right breakpoint distances `X`, `Y` are independent
  `Exp(2t)` variables.
* `IsGenomeModel ν P π T X Y`: every site of a genome follows the site model with the same `π`,
  and the breakpoint distances are jointly measurable in the site and the outcome; the fields
  impose no condition on `ν`, which weights sites in item 3 of `expected_ibd_sharing`.
* `ibdSharingProb π u v`: the double integral `∫₀^∞ π(t) ∫_{[u, v]} f(ℓ | t) dℓ dt`.
* `coveringLengthDensity π`: the function `ℓ ↦ ∫₀^∞ π(t) f(ℓ | t) dt`.
* `sampledLengthDensity π u v`: `ℓ⁻¹ ∫₀^∞ π(t) f(ℓ | t) dt` on `[u, v]`, divided by its integral
  over `[u, v]`, and `0` elsewhere.
* `sampledLengthLaw π u v`: the measure whose density is the positive part of
  `sampledLengthDensity π u v`.
* `segmentCountMean π u v γ`: `γ` times `ibdSharingProb π u v` divided by the mean of
  `sampledLengthLaw π u v`, truncated at `0`.
* `IsPoissonSegmentModel Q π u v γ N L`: the model in which a Poisson number `N` of segments,
  of mean `segmentCountMean π u v γ`, have independent lengths `L i`, independent of `N`, of law
  `sampledLengthLaw π u v`.

The definitions are formulas; the results below say when they are probabilities, densities,
laws and means.

## Main results

* `ibdSharingProb_const_size`: in a constant population of size `N_e` (`0 < N_e`), with
  `π(t) = e^{-t/N_e} / N_e` on `(0, ∞)`, the double integral equals
  `4 N_e² (v - u) (u + v + 4 N_e u v) / ((1 + 2 N_e u)² (1 + 2 N_e v)²)` for `0 ≤ u ≤ v`
  (Palamara–Pe'er 2013, Equation (2)).
* `coveringLengthDensity_const_size`: there, `∫₀^∞ π(t) f(ℓ | t) dt = 8 N_e² ℓ / (1 + 2 N_e ℓ)³`
  for `ℓ ≥ 0`, and `integrableOn_coveringLengthDensity_div_const_size`: there, the normaliser of
  the sampled-segment density is finite for every `u ≥ 0`.
* `expected_ibd_sharing`: combines the per-site sharing probability, genome-averaged shared
  fraction, constant-size formula and Wright–Fisher scaling limit, covering-length density,
  length-biased sampled-segment law, and compound-Poisson segment model.

See also `Domains.Biology.PopulationGenetics.Coalescent.IBDSegmentLength` for the constant-size
spanning-length law and sharing probability expressed in centimorgans (cM).

## References

* P. F. Palamara, I. Pe'er, *Inference of historical migration rates via haplotype sharing*,
  Bioinformatics 29 (2013), i180–i188, Methods, Equations (1)–(3).
* P. F. Palamara, T. Lencz, A. Darvasi, I. Pe'er, *Length distributions of identity by descent
  reveal fine-scale demographic history*, Am. J. Hum. Genet. 91 (2012), 809–822,
  Equations (8)–(17).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Domains.Biology.PopulationGenetics.Coalescent.IBDSharing

open MathlibExt.Biology.PopulationGenetics.Coalescent

universe u

variable {Ω : Type u} {S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

/-- **Site model.** At one genomic site, `T` is the coalescence time (in generations) of the
two genomes, `X` and `Y` are the genetic distances (in Morgans) from the site to the first
recombination breakpoint on its left and on its right. The function `π` is measurable and
nonnegative on `(0, ∞)`, and the joint law says that `T` has density `π` on `(0, ∞)` and that,
given `T = t`, the pair `(X, Y)` has the law `Exp(2t) ⊗ Exp(2t)`: for measurable `A` and `B`,
`P(T ∈ A, (X, Y) ∈ B) = ∫_{A ∩ (0, ∞)} π(t) (Exp(2t) ⊗ Exp(2t))(B) dt`. -/
structure IsSiteModel (P : Measure Ω) (π : ℝ → ℝ) (T X Y : Ω → ℝ) : Prop where
  /-- The coalescence-time density is measurable. -/
  measurable_density : Measurable π
  /-- The coalescence-time density is nonnegative on `(0, ∞)`. -/
  density_nonneg : ∀ t, 0 < t → 0 ≤ π t
  /-- The coalescence time is measurable. -/
  measurable_T : Measurable T
  /-- The left breakpoint distance is measurable. -/
  measurable_X : Measurable X
  /-- The right breakpoint distance is measurable. -/
  measurable_Y : Measurable Y
  /-- The joint law of the coalescence time and the two breakpoint distances. -/
  joint : ∀ A B, MeasurableSet A → MeasurableSet B →
    P {ω | T ω ∈ A ∧ (X ω, Y ω) ∈ B} =
      ∫⁻ t in A ∩ Ioi 0, ENNReal.ofReal (π t) * ((expMeasure (2 * t)).prod (expMeasure (2 * t))) B

/-- **Genome model.** Sites `x` of a genome carry a coalescence time `T x` and breakpoint
distances `X x`, `Y x`. Every site follows the site model with the same coalescence-time density
`π`, and the breakpoint distances are jointly measurable in the site and the outcome. This
structure imposes no condition on the measure `ν`, which is used to weight sites when averaging
across the genome in item 3 of `expected_ibd_sharing` (under finite, nonzero `ν`). -/
structure IsGenomeModel (ν : Measure S) (P : Measure Ω) (π : ℝ → ℝ) (T X Y : S → Ω → ℝ) :
    Prop where
  /-- The left breakpoint distances are jointly measurable. -/
  measurable_X : Measurable fun p : S × Ω => X p.1 p.2
  /-- The right breakpoint distances are jointly measurable. -/
  measurable_Y : Measurable fun p : S × Ω => Y p.1 p.2
  /-- Every site follows the site model. -/
  site : ∀ x, IsSiteModel P π (T x) (X x) (Y x)

/-- The double integral `∫₀^∞ π(t) ∫_{[u, v]} f(ℓ | t) dℓ dt` (Bochner integrals, which are `0`
when the integrand is not integrable), where `f(ℓ | t) = gammaPDFReal 2 (2t) ℓ` is the Erlang
density of shape `2` and rate `2t`: `(2t)² ℓ e^{-2tℓ}` for `ℓ ≥ 0` and `0` for `ℓ < 0`.

This is a formula in `π`, `u` and `v`. When `π` is the coalescence-time density of a site model
(`IsSiteModel`) under a probability measure, `expected_ibd_sharing`, applied to the one-site
genome of that site (`ν` a Dirac mass), proves that it is the probability that the site lies in a
shared segment whose length is in `[u, v]`. For other `π` it need not be a probability: it is
`≤ 0` when `π ≤ 0`, for example. -/
noncomputable def ibdSharingProb (π : ℝ → ℝ) (u v : ℝ) : ℝ :=
  ∫ t in Ioi 0, π t * ∫ ℓ in Icc u v, gammaPDFReal 2 (2 * t) ℓ

/-- The function `ℓ ↦ ∫₀^∞ π(t) f(ℓ | t) dt`, where `f(ℓ | t) = gammaPDFReal 2 (2t) ℓ` is the
Erlang density of shape `2` and rate `2t`: `(2t)² ℓ e^{-2tℓ}` for `ℓ ≥ 0` and `0` for `ℓ < 0`.

When `π` is the coalescence-time density of a site model (`IsSiteModel`) under a probability
measure, `expected_ibd_sharing`, applied to the one-site genome of that site (`ν` a Dirac mass),
proves that it is a density of the length of the shared segment covering the site; for other `π`
it need not be a density. -/
noncomputable def coveringLengthDensity (π : ℝ → ℝ) (ℓ : ℝ) : ℝ :=
  ∫ t in Ioi 0, π t * gammaPDFReal 2 (2 * t) ℓ

/-- The function equal to `ℓ⁻¹ h(ℓ) / Z` on `[u, v]` and to `0` elsewhere, where
`h = coveringLengthDensity π` and `Z = ∫_{[u, v]} ℓ'⁻¹ h(ℓ') dℓ'`, with Lean's conventions: the
quotient by `ℓ = 0` or by `Z = 0` is `0`, and `Z` is `0` when `ℓ⁻¹ h(ℓ)` is not integrable on
`[u, v]`. It is a formula in `π`, `u` and `v`: when `Z > 0` it is negative at the points of
`[u, v] ∩ (0, ∞)` where `h` is, and when `Z = 0`, as for `u = v`, it is the zero function.

When `π` is the coalescence-time density of a site model (`IsSiteModel`) under a probability
measure, `0 ≤ u < v` and `ℓ⁻¹ h(ℓ)` is integrable on `[u, v]` (which holds whenever `0 < u`),
`expected_ibd_sharing`, applied to the one-site genome of that site (`ν` a Dirac mass), proves
that `Z` is positive, that this function is nonnegative, and that it is the probability density
of the length of a randomly sampled shared segment with length in `[u, v]`. -/
noncomputable def sampledLengthDensity (π : ℝ → ℝ) (u v : ℝ) (ℓ : ℝ) : ℝ :=
  (Icc u v).indicator (fun ℓ => coveringLengthDensity π ℓ / ℓ) ℓ /
    ∫ ℓ in Icc u v, coveringLengthDensity π ℓ / ℓ

/-- The measure on `ℝ` whose density is the positive part `max (sampledLengthDensity π u v ℓ) 0`
of `sampledLengthDensity π u v` (through `ENNReal.ofReal`): it gives no mass where that function
is negative. For `u = v` it is the zero measure.

Under the conditions given for `sampledLengthDensity`, `expected_ibd_sharing`, applied in the
same way, proves that that function is nonnegative, so it is the density of this measure, and
that this measure is a probability law on `[u, v] ∩ (0, ∞)`, the law of the length of a randomly
sampled shared segment with length in `[u, v]`. -/
noncomputable def sampledLengthLaw (π : ℝ → ℝ) (u v : ℝ) : Measure ℝ :=
  volume.withDensity fun ℓ => ENNReal.ofReal (sampledLengthDensity π u v ℓ)

/-- `γ` times `ibdSharingProb π u v`, divided by the mean `∫ ℓ d(sampledLengthLaw π u v)`, and
truncated to `ℝ≥0` by `Real.toNNReal` (a negative value becomes `0`; so does a division by a
zero mean).

This is the mean that the Poisson model `IsPoissonSegmentModel` assumes for the number of shared
segments with length in `[u, v]` over a region of genetic length `γ`: `γ` times
`ibdSharingProb π u v` divided by the mean of `sampledLengthLaw π u v`, which under the
conditions below are the per-site probability and the mean length of a randomly sampled segment.
The site model has no count, so it does not make this the mean of one. When `π` is the
coalescence-time density of a site model under a probability measure and the conditions of items
6 and 7 of `expected_ibd_sharing` hold, that theorem, applied to the one-site genome of that site
(`ν` a Dirac mass), gives `0 < ibdSharingProb π u v`, a positive normaliser `Z` and the mean
`ibdSharingProb π u v / Z` of `sampledLengthLaw π u v`, so the quotient is `γ Z > 0` for
`0 < γ` and no truncation occurs. -/
noncomputable def segmentCountMean (π : ℝ → ℝ) (u v γ : ℝ) : ℝ≥0 :=
  (γ * ibdSharingProb π u v / ∫ ℓ, ℓ ∂sampledLengthLaw π u v).toNNReal

/-- **Poisson model of shared segments.** A model of the segments themselves, which the site
model does not describe: over a region of genetic length `γ`, the number `N` of shared segments
with length in `[u, v]` is Poisson with mean `segmentCountMean π u v γ` (the positive part of
`γ` times `ibdSharingProb π u v` divided by the mean of `sampledLengthLaw π u v`), and the
segment lengths `L 0, L 1, …` are independent, independent of `N`, and have the law
`sampledLengthLaw π u v`.

The model's shared fraction `(L 0 + ⋯ + L (N - 1)) / γ` is its approximation to the fraction of
the genome shared through such segments; it is not an occupancy fraction, and this declaration
does not bound it by `1`. Item 7 of `expected_ibd_sharing` proves that its mean is the per-site
probability, the mean of the genome fraction of item 3, when `π` is the coalescence-time density
of a genome model under a probability measure with a finite, nonzero genetic map (a Dirac mass
for a singleton genome), `0 ≤ u < v`, `ℓ⁻¹ coveringLengthDensity π ℓ` is integrable on `[u, v]`
and `0 < γ`. -/
structure IsPoissonSegmentModel (Q : Measure Ω) (π : ℝ → ℝ) (u v γ : ℝ) (N : Ω → ℕ)
    (L : ℕ → Ω → ℝ) : Prop where
  /-- The number of segments is Poisson. -/
  hasLaw_count : HasLaw N (poissonMeasure (segmentCountMean π u v γ)) Q
  /-- Every segment length has the sampled-segment law. -/
  hasLaw_length : ∀ i, HasLaw (L i) (sampledLengthLaw π u v) Q
  /-- The segment lengths are independent. -/
  iIndepFun_length : iIndepFun L Q
  /-- The number of segments is independent of the segment lengths. -/
  indepFun_count_length : IndepFun N (fun ω i => L i ω) Q

/-! ### The Erlang density of segment lengths -/

private lemma gammaPDFReal_two {r ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    gammaPDFReal 2 r ℓ = r ^ 2 * ℓ * Real.exp (-(r * ℓ)) := by
  simp only [gammaPDFReal, hℓ, ↓reduceIte, Real.Gamma_two]
  norm_num

private lemma measurable_erlang :
    Measurable fun p : ℝ × ℝ => gammaPDFReal 2 (2 * p.1) p.2 := by
  unfold gammaPDFReal
  exact Measurable.ite (measurableSet_le measurable_const measurable_snd) (by fun_prop)
    measurable_const

private lemma erlang_nonneg {t : ℝ} (ht : 0 < t) (ℓ : ℝ) : 0 ≤ gammaPDFReal 2 (2 * t) ℓ :=
  gammaPDFReal_nonneg (by norm_num) (by positivity) ℓ

private lemma integrable_erlang {t : ℝ} (ht : 0 < t) :
    Integrable (gammaPDFReal 2 (2 * t)) := by
  refine ⟨(measurable_gammaPDFReal _ _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (erlang_nonneg ht))]
  have h := lintegral_gammaPDF_eq_one (a := 2) (r := 2 * t) (by norm_num) (by positivity)
  simp only [gammaPDF] at h
  rw [h]
  exact ENNReal.one_lt_top

private lemma integral_erlang {t : ℝ} (ht : 0 < t) :
    ∫ ℓ, gammaPDFReal 2 (2 * t) ℓ = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (erlang_nonneg ht))
    (measurable_gammaPDFReal _ _).aestronglyMeasurable]
  have h := lintegral_gammaPDF_eq_one (a := 2) (r := 2 * t) (by norm_num) (by positivity)
  simp only [gammaPDF] at h
  rw [h, ENNReal.toReal_one]

/-- The sum of two independent `Exp(r)` variables has the Erlang law `Γ(2, r)`: the second
arrival time of exponential interarrivals. -/
private lemma map_add_expMeasure_prod {r : ℝ} (hr : 0 < r) :
    ((expMeasure r).prod (expMeasure r)).map (fun p : ℝ × ℝ => p.1 + p.2) =
      gammaMeasure 2 r := by
  have := isProbabilityMeasure_expMeasure hr
  let r' : ℝ≥0 := ⟨r, hr.le⟩
  let μ : ℕ → Measure ℝ := fun _ => expMeasure r
  let T : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  have hT : ∀ i, HasLaw (T i) (expMeasure r') (Measure.infinitePi μ) := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval μ i⟩
  have hind : iIndepFun T (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (P := μ) (X := fun _ => id) (fun _ => measurable_id)
  have h2 := PoissonProcess.hasLaw_arrivalTime (r := r') (NNReal.coe_pos.mp hr) hT hind 1
  have hpair : (Measure.infinitePi μ).map (fun ω => (T 0 ω, T 1 ω)) =
      (expMeasure r).prod (expMeasure r) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hT 0).aemeasurable (hT 1).aemeasurable).1
      (hind.indepFun (by decide)), (hT 0).map_eq, (hT 1).map_eq]
    rfl
  rw [← hpair, Measure.map_map (by fun_prop) (by fun_prop)]
  convert h2.map_eq using 2
  · ext ω
    simp [PoissonProcess.arrivalTime, Finset.sum_range_succ, T]
  · norm_num
  · rfl

private lemma expMeasure_prod_add_mem {t : ℝ} (ht : 0 < t) {C : Set ℝ} (hC : MeasurableSet C) :
    ((expMeasure (2 * t)).prod (expMeasure (2 * t))) {p | p.1 + p.2 ∈ C} =
      ∫⁻ ℓ in C, ENNReal.ofReal (gammaPDFReal 2 (2 * t) ℓ) := by
  have h := map_add_expMeasure_prod (by positivity : 0 < 2 * t)
  have hm : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
  rw [show {p : ℝ × ℝ | p.1 + p.2 ∈ C} = (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' C from rfl,
    ← Measure.map_apply hm hC, h, gammaMeasure, withDensity_apply _ hC]
  rfl

private lemma integral_Icc_erlang_le_one {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    ∫ ℓ in Icc u v, gammaPDFReal 2 (2 * t) ℓ ≤ 1 := by
  rw [← integral_erlang ht]
  exact setIntegral_le_integral (integrable_erlang ht) (ae_of_all _ fun ℓ => erlang_nonneg ht ℓ)

private lemma measurable_erlangMass (u v : ℝ) :
    Measurable fun t => ∫ ℓ in Icc u v, gammaPDFReal 2 (2 * t) ℓ :=
  (measurable_erlang.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Icc u v))).measurable

private lemma ibdSharingProb_nonneg {π : ℝ → ℝ} (hπ0 : ∀ t, 0 < t → 0 ≤ π t) (u v : ℝ) :
    0 ≤ ibdSharingProb π u v :=
  setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (hπ0 t ht)
    (setIntegral_nonneg measurableSet_Icc fun ℓ _ => erlang_nonneg ht ℓ)

private lemma coveringLengthDensity_nonneg {π : ℝ → ℝ} (hπ0 : ∀ t, 0 < t → 0 ≤ π t) (ℓ : ℝ) :
    0 ≤ coveringLengthDensity π ℓ :=
  setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (hπ0 t ht) (erlang_nonneg ht ℓ)

private lemma coveringLengthDensity_zero (π : ℝ → ℝ) : coveringLengthDensity π 0 = 0 := by
  simp [coveringLengthDensity, gammaPDFReal_two (le_refl (0 : ℝ))]

private lemma measurable_coveringLengthDensity {π : ℝ → ℝ} (hπ : Measurable π) :
    Measurable (coveringLengthDensity π) :=
  (((hπ.comp measurable_fst).mul measurable_erlang).stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Ioi 0))).measurable

/-! ### Consequences of the site model -/

namespace IsSiteModel

variable {P : Measure Ω} {π : ℝ → ℝ} {T X Y : Ω → ℝ}

private lemma measurable_add (h : IsSiteModel P π T X Y) : Measurable fun ω => X ω + Y ω :=
  h.measurable_X.add h.measurable_Y

private lemma measure_mem_add_mem (h : IsSiteModel P π T X Y) {A C : Set ℝ}
    (hA : MeasurableSet A) (hC : MeasurableSet C) :
    P {ω | T ω ∈ A ∧ X ω + Y ω ∈ C} =
      ∫⁻ t in A ∩ Ioi 0, ENNReal.ofReal (π t) *
        ∫⁻ ℓ in C, ENNReal.ofReal (gammaPDFReal 2 (2 * t) ℓ) := by
  have hB : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ∈ C} := (measurable_fst.add measurable_snd) hC
  have hj := h.joint A _ hA hB
  simp only [mem_ofPred_eq] at hj
  rw [hj]
  refine setLIntegral_congr_fun (hA.inter measurableSet_Ioi) (fun t ht => ?_)
  rw [expMeasure_prod_add_mem ht.2 hC]

private lemma measure_add_mem (h : IsSiteModel P π T X Y) {C : Set ℝ} (hC : MeasurableSet C) :
    P {ω | X ω + Y ω ∈ C} =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (π t) *
        ∫⁻ ℓ in C, ENNReal.ofReal (gammaPDFReal 2 (2 * t) ℓ) := by
  have := h.measure_mem_add_mem MeasurableSet.univ hC
  simpa using this

private lemma lintegral_ofReal_pi [IsProbabilityMeasure P] (h : IsSiteModel P π T X Y) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (π t) = 1 := by
  calc ∫⁻ t in Ioi 0, ENNReal.ofReal (π t)
      = ∫⁻ t in univ ∩ Ioi 0, ENNReal.ofReal (π t) *
          ((expMeasure (2 * t)).prod (expMeasure (2 * t))) univ := by
        rw [univ_inter]
        refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        have ht' : 0 < t := ht
        have := isProbabilityMeasure_expMeasure (show 0 < 2 * t by positivity)
        simp
    _ = P {ω | T ω ∈ univ ∧ (X ω, Y ω) ∈ univ} := (h.joint _ _ .univ .univ).symm
    _ = 1 := by simp

private lemma integrableOn_pi [IsProbabilityMeasure P] (h : IsSiteModel P π T X Y)
    (hπ : Measurable π) (hπ0 : ∀ t, 0 < t → 0 ≤ π t) : IntegrableOn π (Ioi 0) := by
  refine ⟨hπ.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hπ0)),
    h.lintegral_ofReal_pi]
  exact ENNReal.one_lt_top

private lemma integral_pi [IsProbabilityMeasure P] (h : IsSiteModel P π T X Y)
    (hπ : Measurable π) (hπ0 : ∀ t, 0 < t → 0 ≤ π t) : ∫ t in Ioi 0, π t = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hπ0)) hπ.aestronglyMeasurable,
    h.lintegral_ofReal_pi, ENNReal.toReal_one]

private lemma integrableOn_pi_mul_erlangMass [IsProbabilityMeasure P]
    (h : IsSiteModel P π T X Y) (hπ : Measurable π) (hπ0 : ∀ t, 0 < t → 0 ≤ π t) (u v : ℝ) :
    IntegrableOn (fun t => π t * ∫ ℓ in Icc u v, gammaPDFReal 2 (2 * t) ℓ) (Ioi 0) := by
  refine Integrable.mono' (h.integrableOn_pi hπ hπ0)
    (hπ.mul (measurable_erlangMass u v)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
  have hI0 : 0 ≤ ∫ ℓ in Icc u v, gammaPDFReal 2 (2 * t) ℓ :=
    setIntegral_nonneg measurableSet_Icc fun ℓ _ => erlang_nonneg ht ℓ
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hπ0 t ht) hI0)]
  exact mul_le_of_le_one_right (hπ0 t ht) (integral_Icc_erlang_le_one ht u v)

private lemma measure_add_mem_Icc [IsProbabilityMeasure P] (h : IsSiteModel P π T X Y)
    (hπ : Measurable π) (hπ0 : ∀ t, 0 < t → 0 ≤ π t) (u v : ℝ) :
    P {ω | X ω + Y ω ∈ Icc u v} = ENNReal.ofReal (ibdSharingProb π u v) := by
  rw [h.measure_add_mem measurableSet_Icc, ibdSharingProb]
  have hI0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ ∫ ℓ in Icc u v, gammaPDFReal 2 (2 * t) ℓ := fun t ht =>
    setIntegral_nonneg measurableSet_Icc fun ℓ _ => erlang_nonneg ht ℓ
  rw [ofReal_integral_eq_lintegral_ofReal (h.integrableOn_pi_mul_erlangMass hπ hπ0 u v)
    ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun t ht => mul_nonneg (hπ0 t ht) (hI0 t ht)))]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  rw [ENNReal.ofReal_mul (hπ0 t ht), ofReal_integral_eq_lintegral_ofReal
    (integrable_erlang ht).integrableOn (ae_of_all _ fun ℓ => erlang_nonneg ht ℓ)]

private lemma map_add [IsProbabilityMeasure P] (h : IsSiteModel P π T X Y)
    (hπ : Measurable π) (hπ0 : ∀ t, 0 < t → 0 ≤ π t) :
    P.map (fun ω => X ω + Y ω) =
      volume.withDensity fun ℓ => ENNReal.ofReal (coveringLengthDensity π ℓ) := by
  set G : ℝ → ℝ≥0∞ := fun ℓ =>
    ∫⁻ t in Ioi 0, ENNReal.ofReal (π t) * ENNReal.ofReal (gammaPDFReal 2 (2 * t) ℓ) with hGdef
  have hF : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (π p.1) * ENNReal.ofReal (gammaPDFReal 2 (2 * p.1) p.2) :=
    (hπ.comp measurable_fst).ennreal_ofReal.mul measurable_erlang.ennreal_ofReal
  have hGm : Measurable G := hF.lintegral_prod_left'
  have hmeas : ∀ C, MeasurableSet C → P {ω | X ω + Y ω ∈ C} = ∫⁻ ℓ in C, G ℓ := by
    intro C hC
    rw [h.measure_add_mem hC]
    calc _ = ∫⁻ t in Ioi 0, ∫⁻ ℓ in C,
          ENNReal.ofReal (π t) * ENNReal.ofReal (gammaPDFReal 2 (2 * t) ℓ) := by
          refine lintegral_congr fun t => ?_
          rw [lintegral_const_mul _ (measurable_gammaPDFReal _ _).ennreal_ofReal]
      _ = _ := lintegral_lintegral_swap hF.aemeasurable
  have htot : ∫⁻ ℓ, G ℓ = 1 := by
    have := hmeas univ MeasurableSet.univ
    simp only [mem_univ, ofPred_true, measure_univ, Measure.restrict_univ] at this
    exact this.symm
  have hfin : ∀ᵐ ℓ, G ℓ < ∞ := ae_lt_top hGm (by rw [htot]; exact ENNReal.one_ne_top)
  have hGh : ∀ᵐ ℓ, G ℓ = ENNReal.ofReal (coveringLengthDensity π ℓ) := by
    filter_upwards [hfin] with ℓ hℓ
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t => π t * gammaPDFReal 2 (2 * t) ℓ :=
      (ae_restrict_iff' measurableSet_Ioi).2
        (ae_of_all _ fun t ht => mul_nonneg (hπ0 t ht) (erlang_nonneg ht ℓ))
    have hGeq : G ℓ = ∫⁻ t in Ioi 0, ENNReal.ofReal (π t * gammaPDFReal 2 (2 * t) ℓ) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t ht => (ENNReal.ofReal_mul (hπ0 t ht)).symm
    have hint : IntegrableOn (fun t => π t * gammaPDFReal 2 (2 * t) ℓ) (Ioi 0) := by
      refine ⟨(hπ.mul (measurable_erlang.comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hnn, ← hGeq]
      exact hℓ
    rw [coveringLengthDensity, ofReal_integral_eq_lintegral_ofReal hint hnn, hGeq]
  ext C hC
  rw [Measure.map_apply h.measurable_add hC, withDensity_apply _ hC]
  exact (hmeas C hC).trans (lintegral_congr_ae (ae_restrict_of_ae hGh))

private lemma integral_Icc_coveringLengthDensity [IsProbabilityMeasure P]
    (h : IsSiteModel P π T X Y) (hπ : Measurable π) (hπ0 : ∀ t, 0 < t → 0 ≤ π t) (u v : ℝ) :
    ∫ ℓ in Icc u v, coveringLengthDensity π ℓ = ibdSharingProb π u v := by
  have h2 : P {ω | X ω + Y ω ∈ Icc u v} =
      ∫⁻ ℓ in Icc u v, ENNReal.ofReal (coveringLengthDensity π ℓ) := by
    rw [← withDensity_apply _ measurableSet_Icc, ← h.map_add hπ hπ0,
      Measure.map_apply h.measurable_add measurableSet_Icc]
    rfl
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (coveringLengthDensity_nonneg hπ0))
    (measurable_coveringLengthDensity hπ).aestronglyMeasurable, ← h2,
    h.measure_add_mem_Icc hπ hπ0, ENNReal.toReal_ofReal (ibdSharingProb_nonneg hπ0 u v)]

private lemma lintegral_coveringLengthDensity [IsProbabilityMeasure P]
    (h : IsSiteModel P π T X Y) (hπ : Measurable π) (hπ0 : ∀ t, 0 < t → 0 ≤ π t) :
    ∫⁻ ℓ, ENNReal.ofReal (coveringLengthDensity π ℓ) = 1 := by
  have := congrArg (fun μ : Measure ℝ => μ univ) (h.map_add hπ hπ0)
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  rw [← this, Measure.map_apply h.measurable_add MeasurableSet.univ]
  simp

private lemma integrable_coveringLengthDensity [IsProbabilityMeasure P]
    (h : IsSiteModel P π T X Y) (hπ : Measurable π) (hπ0 : ∀ t, 0 < t → 0 ≤ π t) :
    Integrable (coveringLengthDensity π) := by
  refine ⟨(measurable_coveringLengthDensity hπ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (coveringLengthDensity_nonneg hπ0)),
    h.lintegral_coveringLengthDensity hπ hπ0]
  exact ENNReal.one_lt_top

end IsSiteModel

/-! ### Constant population size -/

private lemma integral_Icc_erlang_eq {t u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ∫ ℓ in Icc u v, gammaPDFReal 2 (2 * t) ℓ =
      (1 + 2 * t * u) * Real.exp (-(2 * t * u)) - (1 + 2 * t * v) * Real.exp (-(2 * t * v)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv]
  have hcongr : ∫ ℓ in u..v, gammaPDFReal 2 (2 * t) ℓ =
      ∫ ℓ in u..v, (2 * t) ^ 2 * ℓ * Real.exp (-(2 * t * ℓ)) := by
    refine intervalIntegral.integral_congr fun ℓ hℓ => ?_
    rw [uIcc_of_le huv] at hℓ
    rw [gammaPDFReal_two (hu.trans hℓ.1)]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun ℓ => -((1 + 2 * t * ℓ) * Real.exp (-(2 * t * ℓ))))]
  · ring
  · intro x _
    have hl : HasDerivAt (fun y => 2 * t * y) (2 * t) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * t)
    have h1 := hl.const_add 1
    have hn : HasDerivAt (fun y => -(2 * t * y)) (-(2 * t)) x := hl.neg
    convert (h1.mul hn.exp).neg using 1
    ring
  · exact (by fun_prop : Continuous fun ℓ : ℝ => (2 * t) ^ 2 * ℓ * Real.exp (-(2 * t * ℓ)))
      |>.intervalIntegrable _ _

private lemma integrableOn_rpow_mul_exp {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (s - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  by_contra hni
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hs hr
  rw [integral_undef hni] at h
  have : 0 < (1 / r) ^ s * Real.Gamma s := mul_pos (by positivity) (Real.Gamma_pos_of_pos hs)
  linarith

private lemma const_size_term {Ne c : ℝ} (hNe : 0 < Ne) (hc : 0 ≤ c) :
    IntegrableOn (fun t => Real.exp (-t / Ne) / Ne * ((1 + 2 * t * c) * Real.exp (-(2 * t * c))))
        (Ioi 0) ∧
      ∫ t in Ioi 0, Real.exp (-t / Ne) / Ne * ((1 + 2 * t * c) * Real.exp (-(2 * t * c))) =
        (1 + 4 * Ne * c) / (1 + 2 * Ne * c) ^ 2 := by
  have ha : 0 < 1 / Ne + 2 * c := by positivity
  have h1 := integrableOn_rpow_mul_exp one_pos ha
  have h2 := integrableOn_rpow_mul_exp two_pos ha
  have i1 := Real.integral_rpow_mul_exp_neg_mul_Ioi one_pos ha
  have i2 := Real.integral_rpow_mul_exp_neg_mul_Ioi two_pos ha
  have heq : EqOn
      (fun t => Real.exp (-t / Ne) / Ne * ((1 + 2 * t * c) * Real.exp (-(2 * t * c))))
      (fun t => 1 / Ne * (t ^ ((1 : ℝ) - 1) * Real.exp (-((1 / Ne + 2 * c) * t))) +
        2 * c / Ne * (t ^ ((2 : ℝ) - 1) * Real.exp (-((1 / Ne + 2 * c) * t)))) (Ioi 0) := by
    intro t _
    have he : Real.exp (-t / Ne) * Real.exp (-(2 * t * c)) =
        Real.exp (-((1 / Ne + 2 * c) * t)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    simp only
    rw [show (1 : ℝ) - 1 = 0 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_zero,
      Real.rpow_one, ← he]
    ring
  have hsum : IntegrableOn
      (fun t => 1 / Ne * (t ^ ((1 : ℝ) - 1) * Real.exp (-((1 / Ne + 2 * c) * t))) +
        2 * c / Ne * (t ^ ((2 : ℝ) - 1) * Real.exp (-((1 / Ne + 2 * c) * t)))) (Ioi 0) :=
    (h1.const_mul _).add (h2.const_mul _)
  refine ⟨hsum.congr_fun heq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_add (h1.const_mul _)
    (h2.const_mul _), integral_const_mul, integral_const_mul, i1, i2]
  rw [Real.rpow_one, Real.rpow_two, Real.Gamma_one, Real.Gamma_two]
  have h3 : 0 < 1 + 2 * Ne * c := by positivity
  field_simp
  ring

/-- **Constant population size** (Palamara–Pe'er 2013, Equation (2)). If `0 < N_e` and the
coalescence-time density is `π(t) = e^{-t/N_e} / N_e` on `(0, ∞)`, then for `0 ≤ u ≤ v`
`∫₀^∞ π(t) ∫_{[u, v]} f(ℓ | t) dℓ dt =
  4 N_e² (v - u) (u + v + 4 N_e u v) / ((1 + 2 N_e u)² (1 + 2 N_e v)²)`. -/
theorem ibdSharingProb_const_size {π : ℝ → ℝ} {Ne : ℝ} (hNe : 0 < Ne)
    (hπ : ∀ t, 0 < t → π t = Real.exp (-t / Ne) / Ne) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ibdSharingProb π u v =
      4 * Ne ^ 2 * (v - u) * (u + v + 4 * Ne * u * v) /
        ((1 + 2 * Ne * u) ^ 2 * (1 + 2 * Ne * v) ^ 2) := by
  obtain ⟨hiu, hu'⟩ := const_size_term hNe hu
  obtain ⟨hiv, hv'⟩ := const_size_term hNe (hu.trans huv)
  have heq : EqOn (fun t => π t * ∫ ℓ in Icc u v, gammaPDFReal 2 (2 * t) ℓ)
      (fun t => Real.exp (-t / Ne) / Ne * ((1 + 2 * t * u) * Real.exp (-(2 * t * u))) -
        Real.exp (-t / Ne) / Ne * ((1 + 2 * t * v) * Real.exp (-(2 * t * v)))) (Ioi 0) := by
    intro t ht
    simp only
    rw [hπ t ht, integral_Icc_erlang_eq hu huv]
    ring
  rw [ibdSharingProb, setIntegral_congr_fun measurableSet_Ioi heq, integral_sub hiu hiv, hu', hv']
  have h1 : 0 < 1 + 2 * Ne * u := by positivity
  have h2 : 0 < 1 + 2 * Ne * v := by nlinarith
  rw [div_sub_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity)
    (by positivity)]
  ring

private lemma gamma_three : Real.Gamma 3 = 2 := by
  rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  simp [Nat.factorial]

/-- **Covering-segment density in a constant population.** If `0 < N_e` and the coalescence-time
density is `π(t) = e^{-t/N_e} / N_e` on `(0, ∞)`, then for `ℓ ≥ 0`
`∫₀^∞ π(t) f(ℓ | t) dt = 8 N_e² ℓ / (1 + 2 N_e ℓ)³`, where `f(ℓ | t) = (2t)² ℓ e^{-2tℓ}` (for
`ℓ ≥ 0`) is the Erlang density of shape `2` and rate `2t`. -/
theorem coveringLengthDensity_const_size {π : ℝ → ℝ} {Ne : ℝ} (hNe : 0 < Ne)
    (hπ : ∀ t, 0 < t → π t = Real.exp (-t / Ne) / Ne) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    coveringLengthDensity π ℓ = 8 * Ne ^ 2 * ℓ / (1 + 2 * Ne * ℓ) ^ 3 := by
  have ha : 0 < 1 / Ne + 2 * ℓ := by positivity
  have heq : EqOn (fun t => π t * gammaPDFReal 2 (2 * t) ℓ)
      (fun t => 4 * ℓ / Ne * (t ^ ((3 : ℝ) - 1) * Real.exp (-((1 / Ne + 2 * ℓ) * t))))
      (Ioi 0) := by
    intro t ht
    have he : Real.exp (-t / Ne) * Real.exp (-(2 * t * ℓ)) =
        Real.exp (-((1 / Ne + 2 * ℓ) * t)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    simp only
    rw [hπ t ht, gammaPDFReal_two hℓ, show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two, ← he]
    ring
  rw [coveringLengthDensity, setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) ha, gamma_three,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 : 0 < 1 + 2 * Ne * ℓ := by positivity
  rw [show 1 / Ne + 2 * ℓ = (1 + 2 * Ne * ℓ) / Ne by field_simp]
  field_simp
  ring

/-- **Finite normaliser in a constant population.** If `0 < N_e` and the coalescence-time
density is `π(t) = e^{-t/N_e} / N_e` on `(0, ∞)`, then for every `u ≥ 0`, the endpoint `u = 0`
included, and every `v`, the function `ℓ ↦ ℓ⁻¹ ∫₀^∞ π(t) f(ℓ | t) dt` is integrable on `[u, v]`:
on `[u, v]`, away from `ℓ = 0`, it is `8 N_e² / (1 + 2 N_e ℓ)³`. -/
theorem integrableOn_coveringLengthDensity_div_const_size {π : ℝ → ℝ} {Ne : ℝ} (hNe : 0 < Ne)
    (hπ : ∀ t, 0 < t → π t = Real.exp (-t / Ne) / Ne) {u : ℝ} (hu : 0 ≤ u) (v : ℝ) :
    IntegrableOn (fun ℓ => coveringLengthDensity π ℓ / ℓ) (Icc u v) := by
  have hc : ContinuousOn (fun ℓ : ℝ => 8 * Ne ^ 2 / (1 + 2 * Ne * ℓ) ^ 3) (Icc u v) :=
    continuousOn_const.div (by fun_prop) fun ℓ hℓ => by
      have : 0 < 1 + 2 * Ne * ℓ := by nlinarith [hℓ.1]
      exact pow_ne_zero 3 this.ne'
  refine hc.integrableOn_Icc.congr_fun_ae ?_
  have hne : ∀ᵐ ℓ : ℝ, ℓ ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with ℓ hℓ hℓ0
  rw [coveringLengthDensity_const_size hNe hπ (hu.trans hℓ.1)]
  have : 0 < 1 + 2 * Ne * ℓ := by nlinarith [hℓ.1]
  field_simp

/-! ### The survival function in a constant population -/

private lemma integral_Ioi_exp_div {Ne : ℝ} (hNe : 0 < Ne) (s : ℝ) :
    IntegrableOn (fun t => Real.exp (-t / Ne) / Ne) (Ioi s) ∧
      ∫ t in Ioi s, Real.exp (-t / Ne) / Ne = Real.exp (-(s / Ne)) := by
  have ha : -(1 / Ne) < 0 := by
    have : 0 < 1 / Ne := by positivity
    linarith
  have hval := integral_exp_mul_Ioi ha s
  have hint := integrableOn_exp_mul_Ioi ha s
  have heq : (fun t => Real.exp (-t / Ne) / Ne) = fun t => 1 / Ne * Real.exp (-(1 / Ne) * t) := by
    funext t
    rw [show -t / Ne = -(1 / Ne) * t by ring]
    ring
  rw [heq]
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, hval, show -(s / Ne) = -(1 / Ne) * s by ring]
  field_simp

namespace IsSiteModel

variable {P : Measure Ω} {π : ℝ → ℝ} {T X Y : Ω → ℝ}

private lemma measureReal_lt_T (h : IsSiteModel P π T X Y) {Ne : ℝ}
    (hNe : 0 < Ne) (hπN : ∀ t, 0 < t → π t = Real.exp (-t / Ne) / Ne) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | s < T ω} = Real.exp (-(s / Ne)) := by
  have hj := h.joint (Ioi s) univ measurableSet_Ioi MeasurableSet.univ
  simp only [mem_Ioi, mem_univ, and_true, Ioi_inter_Ioi, sup_of_le_left hs] at hj
  obtain ⟨hint, hval⟩ := integral_Ioi_exp_div hNe s
  have hcongr : EqOn (fun t => ENNReal.ofReal (π t) *
      ((expMeasure (2 * t)).prod (expMeasure (2 * t))) univ)
      (fun t => ENNReal.ofReal (Real.exp (-t / Ne) / Ne)) (Ioi s) := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt hs ht
    have := isProbabilityMeasure_expMeasure (show 0 < 2 * t by positivity)
    simp [hπN t ht0]
  rw [measureReal_def, hj, setLIntegral_congr_fun measurableSet_Ioi hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => by positivity), hval,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

end IsSiteModel

/-! ### The expected shared fraction of the genome -/

private lemma integral_sharedFraction {ν : Measure S} [IsFiniteMeasure ν] [NeZero ν]
    {P : Measure Ω} [IsProbabilityMeasure P] {π : ℝ → ℝ} (hπ : Measurable π)
    (hπ0 : ∀ t, 0 < t → 0 ≤ π t) {T X Y : S → Ω → ℝ} (hG : IsGenomeModel ν P π T X Y)
    (u v : ℝ) :
    ∫ ω, ν.real {x | X x ω + Y x ω ∈ Icc u v} / ν.real univ ∂P = ibdSharingProb π u v := by
  have hL : Measurable fun q : Ω × S => X q.2 q.1 + Y q.2 q.1 :=
    (hG.measurable_X.comp measurable_swap).add (hG.measurable_Y.comp measurable_swap)
  set A : Set (Ω × S) := {q | X q.2 q.1 + Y q.2 q.1 ∈ Icc u v} with hAdef
  have hA : MeasurableSet A := hL measurableSet_Icc
  have hE : Measurable fun ω => ν (Prod.mk ω ⁻¹' A) := measurable_measure_prodMk_left hA
  have hlint : ∫⁻ ω, ν (Prod.mk ω ⁻¹' A) ∂P = ENNReal.ofReal (ibdSharingProb π u v) * ν univ := by
    rw [← Measure.prod_apply hA, Measure.prod_apply_symm hA]
    simp_rw [show ∀ x : S, (fun ω => (ω, x)) ⁻¹' A = {ω | X x ω + Y x ω ∈ Icc u v} from
      fun x => rfl, fun x => (hG.site x).measure_add_mem_Icc hπ hπ0 u v]
    rw [lintegral_const, mul_comm]
  have hν : ν.real univ ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨Measure.measure_univ_ne_zero.2 (NeZero.ne ν), measure_ne_top _ _⟩
  have hfin : ∀ᵐ ω ∂P, ν (Prod.mk ω ⁻¹' A) < ∞ := ae_of_all _ fun _ => measure_lt_top _ _
  calc ∫ ω, ν.real {x | X x ω + Y x ω ∈ Icc u v} / ν.real univ ∂P
      = (∫ ω, (ν (Prod.mk ω ⁻¹' A)).toReal ∂P) / ν.real univ := by
        rw [integral_div]
        rfl
    _ = ibdSharingProb π u v := by
        rw [integral_toReal hE.aemeasurable hfin, hlint, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (ibdSharingProb_nonneg hπ0 u v)]
        change _ * ν.real univ / ν.real univ = _
        field_simp

/-! ### Length-biased covering segments -/

private lemma ibdSharingProb_pos {P : Measure Ω} [IsProbabilityMeasure P]
    {π : ℝ → ℝ} {T X Y : Ω → ℝ} (h : IsSiteModel P π T X Y) (hπ : Measurable π)
    (hπ0 : ∀ t, 0 < t → 0 ≤ π t) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    0 < ibdSharingProb π u v := by
  have hI : ∀ t, 0 < t → 0 < ∫ ℓ in Icc u v, gammaPDFReal 2 (2 * t) ℓ := by
    intro t ht
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun ℓ => erlang_nonneg ht ℓ)
      (integrable_erlang ht).integrableOn]
    have hsub : Ioo u v ⊆ Function.support (gammaPDFReal 2 (2 * t)) ∩ Icc u v := fun ℓ hℓ =>
      ⟨(gammaPDFReal_pos (by norm_num) (by positivity) (hu.trans_lt hℓ.1)).ne',
        Ioo_subset_Icc_self hℓ⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (by linarith)
  have hπpos : 0 < volume (Function.support π ∩ Ioi 0) := by
    have := h.integral_pi hπ hπ0
    rw [← setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hπ0)) (h.integrableOn_pi hπ hπ0),
      this]
    exact one_pos
  rw [ibdSharingProb, setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
      mul_nonneg (hπ0 t ht) (hI t ht).le)) (h.integrableOn_pi_mul_erlangMass hπ hπ0 u v)]
  refine lt_of_lt_of_le hπpos (measure_mono fun t ht => ⟨?_, ht.2⟩)
  exact mul_ne_zero ht.1 (hI t ht.2).ne'

/-- For `0 < u`, the normalising integrand `h(ℓ) / ℓ` of the sampled-segment density is
integrable on `[u, v]`. -/
private lemma integrableOn_div_of_pos {P : Measure Ω} [IsProbabilityMeasure P]
    {π : ℝ → ℝ} {T X Y : Ω → ℝ} (h : IsSiteModel P π T X Y) (hπ : Measurable π)
    (hπ0 : ∀ t, 0 < t → 0 ≤ π t) {u : ℝ} (hu : 0 < u) (v : ℝ) :
    IntegrableOn (fun ℓ => coveringLengthDensity π ℓ / ℓ) (Icc u v) := by
  have hcov := h.integrable_coveringLengthDensity hπ hπ0
  refine Integrable.mono' (hcov.integrableOn.div_const u)
    ((measurable_coveringLengthDensity hπ).div measurable_id).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun ℓ hℓ => ?_)
  have hℓ0 : 0 < ℓ := hu.trans_le hℓ.1
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (coveringLengthDensity_nonneg hπ0 ℓ)
    hℓ0.le)]
  exact div_le_div_of_nonneg_left (coveringLengthDensity_nonneg hπ0 ℓ) hu hℓ.1

/-- The normalising constant `Z = ∫_{[u, v]} h(ℓ) / ℓ dℓ` of the sampled-segment density is
positive when it is finite. -/
private lemma sampled_norm {P : Measure Ω} [IsProbabilityMeasure P]
    {π : ℝ → ℝ} {T X Y : Ω → ℝ} (h : IsSiteModel P π T X Y) (hπ : Measurable π)
    (hπ0 : ∀ t, 0 < t → 0 ≤ π t) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hint : IntegrableOn (fun ℓ => coveringLengthDensity π ℓ / ℓ) (Icc u v)) :
    0 < ∫ ℓ in Icc u v, coveringLengthDensity π ℓ / ℓ := by
  have hcov := h.integrable_coveringLengthDensity hπ hπ0
  have hp := ibdSharingProb_pos h hπ hπ0 hu huv
  have hle : ∫ ℓ in Icc u v, coveringLengthDensity π ℓ / v ≤
      ∫ ℓ in Icc u v, coveringLengthDensity π ℓ / ℓ := by
    refine setIntegral_mono_on (hcov.integrableOn.div_const v) hint measurableSet_Icc
      fun ℓ hℓ => ?_
    rcases (hu.trans hℓ.1).eq_or_lt with hℓ0 | hℓ0
    · simp [← hℓ0, coveringLengthDensity_zero]
    · exact div_le_div_of_nonneg_left (coveringLengthDensity_nonneg hπ0 ℓ) hℓ0 hℓ.2
  rw [integral_div, h.integral_Icc_coveringLengthDensity hπ hπ0] at hle
  exact lt_of_lt_of_le (div_pos hp (hu.trans_lt huv)) hle

private lemma sampledLengthDensity_facts {P : Measure Ω} [IsProbabilityMeasure P]
    {π : ℝ → ℝ} {T X Y : Ω → ℝ} (h : IsSiteModel P π T X Y) (hπ : Measurable π)
    (hπ0 : ∀ t, 0 < t → 0 ≤ π t) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hint : IntegrableOn (fun ℓ => coveringLengthDensity π ℓ / ℓ) (Icc u v)) :
    Measurable (sampledLengthDensity π u v) ∧ (∀ ℓ, 0 ≤ sampledLengthDensity π u v ℓ) ∧
      (∀ ℓ ∉ Icc u v ∩ Ioi 0, sampledLengthDensity π u v ℓ = 0) ∧
      Integrable (sampledLengthDensity π u v) ∧ ∫ ℓ, sampledLengthDensity π u v ℓ = 1 ∧
      ∫ ℓ, sampledLengthDensity π u v ℓ * ℓ =
        ibdSharingProb π u v / ∫ ℓ in Icc u v, coveringLengthDensity π ℓ / ℓ := by
  have hZ := sampled_norm h hπ hπ0 hu huv hint
  set Z := ∫ ℓ in Icc u v, coveringLengthDensity π ℓ / ℓ with hZdef
  have hZ0 : Z ≠ 0 := hZ.ne'
  have hm : Measurable (sampledLengthDensity π u v) :=
    (((measurable_coveringLengthDensity hπ).div measurable_id).indicator
      measurableSet_Icc).div_const Z
  have hnn : ∀ ℓ, 0 ≤ sampledLengthDensity π u v ℓ := fun ℓ => by
    refine div_nonneg (indicator_nonneg (fun ℓ hℓ => ?_) ℓ) hZ.le
    exact div_nonneg (coveringLengthDensity_nonneg hπ0 ℓ) (hu.trans hℓ.1)
  have hzero : ∀ ℓ ∉ Icc u v ∩ Ioi 0, sampledLengthDensity π u v ℓ = 0 := fun ℓ hℓ => by
    by_cases hℓI : ℓ ∈ Icc u v
    · have hℓ0 : ℓ = 0 := le_antisymm (not_lt.1 fun hpos => hℓ ⟨hℓI, hpos⟩) (hu.trans hℓI.1)
      simp [sampledLengthDensity, hℓ0]
    · simp [sampledLengthDensity, indicator_of_notMem hℓI]
  have hi : Integrable (sampledLengthDensity π u v) :=
    ((integrable_indicator_iff measurableSet_Icc).2 hint).div_const Z
  refine ⟨hm, hnn, hzero, hi, ?_, ?_⟩
  · rw [show sampledLengthDensity π u v = fun ℓ =>
        (Icc u v).indicator (fun ℓ => coveringLengthDensity π ℓ / ℓ) ℓ / Z from rfl,
      integral_div, integral_indicator measurableSet_Icc]
    exact div_self hZ.ne'
  · have heq : (fun ℓ => sampledLengthDensity π u v ℓ * ℓ) =
        fun ℓ => (Icc u v).indicator (coveringLengthDensity π) ℓ / Z := by
      funext ℓ
      by_cases hℓ : ℓ ∈ Icc u v
      · by_cases hℓ0 : ℓ = 0
        · simp [sampledLengthDensity, hℓ0, coveringLengthDensity_zero, indicator_apply]
        simp only [sampledLengthDensity, indicator_of_mem hℓ]
        rw [← hZdef]
        field_simp
      · simp [sampledLengthDensity, indicator_of_notMem hℓ]
    rw [heq, integral_div, integral_indicator measurableSet_Icc,
      h.integral_Icc_coveringLengthDensity hπ hπ0]

private lemma sampledLengthLaw_facts {P : Measure Ω} [IsProbabilityMeasure P]
    {π : ℝ → ℝ} {T X Y : Ω → ℝ} (h : IsSiteModel P π T X Y) (hπ : Measurable π)
    (hπ0 : ∀ t, 0 < t → 0 ≤ π t) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hint : IntegrableOn (fun ℓ => coveringLengthDensity π ℓ / ℓ) (Icc u v)) :
    IsProbabilityMeasure (sampledLengthLaw π u v) ∧
      sampledLengthLaw π u v (Icc u v ∩ Ioi 0)ᶜ = 0 ∧
      ∫ ℓ, ℓ ∂sampledLengthLaw π u v =
        ibdSharingProb π u v / ∫ ℓ in Icc u v, coveringLengthDensity π ℓ / ℓ := by
  obtain ⟨hm, hnn, hzero, hi, hone, hmean⟩ := sampledLengthDensity_facts h hπ hπ0 hu huv hint
  have hS : MeasurableSet (Icc u v ∩ Ioi 0)ᶜ := (measurableSet_Icc.inter measurableSet_Ioi).compl
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [sampledLengthLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnn), hone, ENNReal.ofReal_one]
  · rw [sampledLengthLaw, withDensity_apply _ hS]
    refine (setLIntegral_congr_fun hS fun ℓ hℓ => ?_).trans lintegral_zero
    simp [hzero ℓ hℓ]
  · have hf : Measurable fun ℓ => (sampledLengthDensity π u v ℓ).toNNReal :=
      hm.real_toNNReal
    rw [show sampledLengthLaw π u v = volume.withDensity fun ℓ =>
        ((sampledLengthDensity π u v ℓ).toNNReal : ℝ≥0∞) from rfl,
      integral_withDensity_eq_integral_smul hf, ← hmean]
    refine integral_congr_ae (ae_of_all _ fun ℓ => ?_)
    simp [NNReal.smul_def, Real.coe_toNNReal _ (hnn ℓ)]

private lemma cond_map_add {P : Measure Ω} [IsProbabilityMeasure P]
    {π : ℝ → ℝ} {T X Y : Ω → ℝ} (h : IsSiteModel P π T X Y) (hπ : Measurable π)
    (hπ0 : ∀ t, 0 < t → 0 ≤ π t) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    (P.map fun ω => X ω + Y ω)[|Icc u v] = volume.withDensity fun ℓ =>
      ENNReal.ofReal ((Icc u v).indicator (coveringLengthDensity π) ℓ / ibdSharingProb π u v) := by
  have hp := ibdSharingProb_pos h hπ hπ0 hu huv
  have hR : (P.map fun ω => X ω + Y ω) (Icc u v) = ENNReal.ofReal (ibdSharingProb π u v) := by
    rw [Measure.map_apply h.measurable_add measurableSet_Icc]
    exact h.measure_add_mem_Icc hπ hπ0 u v
  rw [ProbabilityTheory.cond, hR, h.map_add hπ hπ0, restrict_withDensity measurableSet_Icc,
    ← withDensity_indicator measurableSet_Icc, ← withDensity_smul' _ _
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hp).ne')]
  congr 1
  funext ℓ
  by_cases hℓ : ℓ ∈ Icc u v
  · simp only [Pi.smul_apply, indicator_of_mem hℓ, smul_eq_mul]
    rw [ENNReal.ofReal_div_of_pos hp, div_eq_mul_inv, mul_comm]
  · simp [indicator_of_notMem hℓ]

private lemma lengthBiased_iff {P : Measure Ω} [IsProbabilityMeasure P]
    {π : ℝ → ℝ} {T X Y : Ω → ℝ} (h : IsSiteModel P π T X Y) (hπ : Measurable π)
    (hπ0 : ∀ t, 0 < t → 0 ≤ π t) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hint : IntegrableOn (fun ℓ => coveringLengthDensity π ℓ / ℓ) (Icc u v)) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : μ (Icc u v ∩ Ioi 0)ᶜ = 0) :
    μ.withDensity (fun ℓ => ENNReal.ofReal (ℓ / ∫ ℓ', ℓ' ∂μ)) =
        (P.map fun ω => X ω + Y ω)[|Icc u v] ↔
      μ = sampledLengthLaw π u v := by
  have hZ := sampled_norm h hπ hπ0 hu huv hint
  obtain ⟨hm, hnn, hzero, hi, hone, -⟩ := sampledLengthDensity_facts h hπ hπ0 hu huv hint
  obtain ⟨-, -, hmean⟩ := sampledLengthLaw_facts h hπ hπ0 hu huv hint
  have hp := ibdSharingProb_pos h hπ hπ0 hu huv
  set p := ibdSharingProb π u v with hpdef
  set Z := ∫ ℓ in Icc u v, coveringLengthDensity π ℓ / ℓ with hZdef
  have hZ0 : Z ≠ 0 := hZ.ne'
  have hp0 : p ≠ 0 := hp.ne'
  rw [cond_map_add h hπ hπ0 hu huv]
  have hdiv : Measurable fun ℓ : ℝ => ENNReal.ofReal (ℓ / ∫ ℓ', ℓ' ∂μ) :=
    (measurable_id.div_const _).ennreal_ofReal
  constructor
  · intro hbias
    set m := ∫ ℓ', ℓ' ∂μ
    have hae : ∀ᵐ ℓ ∂μ, ℓ ∈ Icc u v ∩ Ioi 0 := mem_ae_iff.2 hμ
    have hμint : Integrable (fun ℓ : ℝ => ℓ) μ := by
      refine Integrable.of_bound measurable_id.aestronglyMeasurable v (hae.mono fun ℓ hℓ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg hℓ.2.le]
      exact hℓ.1.2
    have hm_pos : 0 < m := by
      have hS : μ (Icc u v ∩ Ioi 0) = 1 :=
        (prob_compl_eq_zero_iff (measurableSet_Icc.inter measurableSet_Ioi)).1 hμ
      rw [integral_pos_iff_support_of_nonneg_ae (hae.mono fun ℓ hℓ => hℓ.2.le) hμint]
      refine lt_of_lt_of_le (by rw [hS]; exact one_pos) (measure_mono fun ℓ hℓ => ?_)
      exact ne_of_gt hℓ.2
    have hinv : Measurable fun ℓ : ℝ => ENNReal.ofReal (m / ℓ) :=
      (measurable_const.div measurable_id).ennreal_ofReal
    have hrec : μ = (μ.withDensity fun ℓ => ENNReal.ofReal (ℓ / m)).withDensity
        fun ℓ => ENNReal.ofReal (m / ℓ) := by
      rw [← withDensity_mul _ hdiv hinv]
      conv_lhs => rw [← withDensity_one (μ := μ)]
      refine withDensity_congr_ae (hae.mono fun ℓ hℓ => ?_)
      have hℓ0 : 0 < ℓ := hℓ.2
      simp only [Pi.one_apply, Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_div_comm, mul_comm ℓ m,
        div_self (by positivity), ENNReal.ofReal_one]
    set c := m * Z / p
    have hdens : ((fun ℓ => ENNReal.ofReal
        ((Icc u v).indicator (coveringLengthDensity π) ℓ / p)) * fun ℓ => ENNReal.ofReal (m / ℓ)) =
        fun ℓ => ENNReal.ofReal (c * sampledLengthDensity π u v ℓ) := by
      funext ℓ
      by_cases hℓ : ℓ ∈ Icc u v
      · rcases (hu.trans hℓ.1).eq_or_lt with hℓ0 | hℓ0
        · simp [← hℓ0, sampledLengthDensity, coveringLengthDensity_zero, indicator_apply]
        simp only [Pi.mul_apply, indicator_of_mem hℓ, sampledLengthDensity]
        rw [← ENNReal.ofReal_mul (div_nonneg (coveringLengthDensity_nonneg hπ0 ℓ) hp.le), ← hZdef]
        congr 1
        simp only [c]
        field_simp
      · simp [indicator_of_notMem hℓ, sampledLengthDensity]
    have hμ' : μ = volume.withDensity fun ℓ =>
        ENNReal.ofReal (c * sampledLengthDensity π u v ℓ) := by
      rw [← hdens, withDensity_mul _ (((measurable_coveringLengthDensity hπ).indicator
        measurableSet_Icc).div_const p).ennreal_ofReal hinv, ← hbias]
      exact hrec
    have hc : c = 1 := by
      have huniv := congrArg (fun ν : Measure ℝ => ν univ) hμ'
      simp only [measure_univ, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] at huniv
      have hc0 : 0 ≤ c := by positivity
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul c)
        (ae_of_all _ fun ℓ => mul_nonneg hc0 (hnn ℓ)), integral_const_mul, hone, mul_one] at huniv
      exact (ENNReal.ofReal_eq_one.1 huniv.symm)
    rw [hμ', hc]
    simp [sampledLengthLaw]
  · rintro rfl
    rw [hmean]
    have hg : Measurable fun ℓ : ℝ => ENNReal.ofReal (ℓ / (p / Z)) :=
      (measurable_id.div_const _).ennreal_ofReal
    refine ((withDensity_mul volume hm.ennreal_ofReal hg).symm.trans ?_)
    congr 1
    funext ℓ
    by_cases hℓ : ℓ ∈ Icc u v
    · rcases (hu.trans hℓ.1).eq_or_lt with hℓ0 | hℓ0
      · simp [← hℓ0, sampledLengthDensity, coveringLengthDensity_zero, indicator_apply]
      simp only [Pi.mul_apply, indicator_of_mem hℓ, sampledLengthDensity]
      rw [← ENNReal.ofReal_mul (div_nonneg (div_nonneg (coveringLengthDensity_nonneg hπ0 ℓ)
        hℓ0.le) hZ.le), ← hpdef]
      congr 1
      field_simp
    · simp [indicator_of_notMem hℓ, sampledLengthDensity]

/-! ### The Poisson model of shared segments -/

private lemma poisson_fraction {P : Measure Ω} [IsProbabilityMeasure P]
    {π : ℝ → ℝ} {T X Y : Ω → ℝ} (h : IsSiteModel P π T X Y) (hπ : Measurable π)
    (hπ0 : ∀ t, 0 < t → 0 ≤ π t) {u v γ : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hint : IntegrableOn (fun ℓ => coveringLengthDensity π ℓ / ℓ) (Icc u v)) (hγ : 0 < γ)
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {N : Ω' → ℕ} {L : ℕ → Ω' → ℝ} (hM : IsPoissonSegmentModel Q π u v γ N L) :
    Q.map (fun ω => (∑ i ∈ Finset.range (N ω), L i ω) / γ) =
        ((poissonMeasure (segmentCountMean π u v γ)).prod
          (Measure.infinitePi fun _ : ℕ => sampledLengthLaw π u v)).map
          (fun q : ℕ × (ℕ → ℝ) => (∑ i ∈ Finset.range q.1, q.2 i) / γ) ∧
      ∫ ω, (∑ i ∈ Finset.range (N ω), L i ω) / γ ∂Q = ibdSharingProb π u v := by
  have hZ := sampled_norm h hπ hπ0 hu huv hint
  obtain ⟨hprob, hcompl, hmean⟩ := sampledLengthLaw_facts h hπ hπ0 hu huv hint
  have hp := ibdSharingProb_pos h hπ hπ0 hu huv
  have hNm : AEMeasurable N Q := hM.hasLaw_count.aemeasurable
  have hLm : ∀ i, AEMeasurable (L i) Q := fun i => (hM.hasLaw_length i).aemeasurable
  have hseq : AEMeasurable (fun ω i => L i ω) Q := aemeasurable_pi_iff.2 hLm
  constructor
  · have hjoint : Q.map (fun ω => (N ω, fun i => L i ω)) =
        (poissonMeasure (segmentCountMean π u v γ)).prod
          (Measure.infinitePi fun _ : ℕ => sampledLengthLaw π u v) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hNm hseq).1 hM.indepFun_count_length,
        hM.hasLaw_count.map_eq, hM.iIndepFun_length.map_fun_eq_infinitePi_map₀' hLm]
      congr 2
      funext i
      exact (hM.hasLaw_length i).map_eq
    have hΦ : Measurable fun q : ℕ × (ℕ → ℝ) => (∑ i ∈ Finset.range q.1, q.2 i) / γ :=
      measurable_from_prod_countable_right fun n =>
        show Measurable fun y : ℕ → ℝ => (∑ i ∈ Finset.range n, y i) / γ from
          (Finset.measurable_sum (Finset.range n) fun i _ => measurable_pi_apply i).div_const γ
    rw [← hjoint, AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (hNm.prodMk hseq)]
    rfl
  · have hN2 : MemLp (fun ω => (N ω : ℝ)) 2 Q := by
      have hmem : MemLp (fun n : ℕ => (n : ℝ)) 2 (Q.map N) := by
        rw [hM.hasLaw_count.map_eq]
        exact (memLp_two_iff_integrable_sq (by fun_prop)).2
          (integrable_natCast_sq_poissonMeasure _)
      exact (memLp_map_measure_iff (by fun_prop) hNm).1 hmem
    have hae : ∀ᵐ ω ∂Q, L 0 ω ∈ Icc u v ∩ Ioi 0 := by
      refine ae_of_ae_map (hLm 0) ?_
      rw [(hM.hasLaw_length 0).map_eq]
      exact mem_ae_iff.2 hcompl
    have hL2 : MemLp (L 0) 2 Q := by
      refine MemLp.of_bound (hLm 0).aestronglyMeasurable v (hae.mono fun ω hω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg hω.2.le]
      exact hω.1.2
    have hid : ∀ i, IdentDistrib (L i) (L 0) Q Q := fun i =>
      ⟨hLm i, hLm 0, by rw [(hM.hasLaw_length i).map_eq, (hM.hasLaw_length 0).map_eq]⟩
    obtain ⟨-, hS, -⟩ := MathlibExt.Probability.compoundSum_moments hNm hN2 hL2
      hM.iIndepFun_length hid hM.indepFun_count_length
    have hEN : ∫ ω, (N ω : ℝ) ∂Q = segmentCountMean π u v γ := by
      rw [← integral_map hNm (by fun_prop), hM.hasLaw_count.map_eq,
        integral_natCast_poissonMeasure]
    have hEL : ∫ ω, L 0 ω ∂Q = ibdSharingProb π u v /
        ∫ ℓ in Icc u v, coveringLengthDensity π ℓ / ℓ := by
      rw [← hmean, ← (hM.hasLaw_length 0).map_eq, integral_map (hLm 0) (by fun_prop)]
    rw [integral_div, hS, hEN, hEL, segmentCountMean, hmean,
      Real.coe_toNNReal _ (by positivity)]
    field_simp

/-- **Expected IBD sharing from coalescence times and Erlang segment lengths**
(Palamara–Pe'er 2013, Equations (1)–(2); Palamara et al. 2012, Equations (8)–(17); the arbitrary
finite nonzero site measure in item 3, integrability for `0 < u`, positivity of `p` and `Z`, and
the uniqueness direction in item 6 are derived here).

Take a genome with sites `x` measured by the finite, nonzero genetic map `ν`, and at each site
a coalescence time `T x` with density `π` on `(0, ∞)` (measurable, nonnegative) and left and
right breakpoint distances `X x`, `Y x` that, given `T x = t`, are independent `Exp(2t)`, under
a probability measure `P` (`IsGenomeModel`). Write `ℓ = X x + Y x` for the length of the shared
segment covering `x`, `f(ℓ | t) = gammaPDFReal 2 (2t) ℓ`, which is `(2t)² ℓ e^{-2tℓ}` for
`ℓ ≥ 0` and `0` for `ℓ < 0`, `h = coveringLengthDensity π`,
`p = ibdSharingProb π u v = ∫₀^∞ π(t) ∫_{[u, v]} f(ℓ | t) dℓ dt` and
`Z = ∫_{[u, v]} ℓ⁻¹ h(ℓ) dℓ`. Then:

1. given `T x = t`, `ℓ` has the Erlang density `f(· | t)` of shape `2` and rate `2t`: for
   measurable `A` and `C`, `P(T x ∈ A, ℓ ∈ C) = ∫_{A ∩ (0, ∞)} π(t) ∫_C f(ℓ | t) dℓ dt`;
2. `P(ℓ ∈ [u, v]) = p` at every site;
3. the expected fraction `E[ν{x : ℓ(x) ∈ [u, v]} / ν(genome)]` of the genome shared through
   segments with length in `[u, v]` is `p`;
4. in a Wright–Fisher population of constant size `N_e` (`0 < N_e`), with `π(t) = e^{-t/N_e} / N_e`
   on `(0, ∞)`: for `0 ≤ s`, the survival function `P(T x > s)` is the limit, as the number `M` of
   gene copies grows, of the Wright–Fisher probability that two lineages do not coalesce in
   `⌊(s / N_e) M⌋` generations (`s / N_e` coalescent time units), and `p` has the closed form of
   `ibdSharingProb_const_size` when `0 ≤ u ≤ v`;
5. the covering length `ℓ` has density `h = ∫₀^∞ π(t) f(· | t) dt`;
6. the covering segment is length-biased. If `0 < u`, then `ℓ⁻¹ h(ℓ)` is integrable on
   `[u, v]`. If `0 ≤ u < v` and `ℓ⁻¹ h(ℓ)` is integrable on `[u, v]` (at `u = 0` this is an
   assumption; in a constant population it holds by
   `integrableOn_coveringLengthDensity_div_const_size`), then `p > 0`, `Z > 0`,
   `sampledLengthDensity π u v` (`ℓ⁻¹ h(ℓ) / Z` on `[u, v]`) is nonnegative,
   `sampledLengthLaw π u v` is a probability law on `[u, v] ∩ (0, ∞)` with mean `p / Z`, and it
   is the only probability law `μ` on `[u, v] ∩ (0, ∞)` whose length-biased law
   `(ℓ / ∫ ℓ' dμ(ℓ')) μ(dℓ)` is the law of `ℓ` given `ℓ ∈ [u, v]` (the theorem compares only laws
   on `(0, ∞)`; it says nothing about laws with an atom at `0`);
7. under the same conditions and `γ > 0`, the Poisson model of the shared segments over a
   region of genetic length `γ` (`IsPoissonSegmentModel`, on any probability space in the
   universe of `Ω`) has a shared fraction `(L 0 + ⋯ + L (N - 1)) / γ`, its approximation to the
   genome fraction of item 3, whose law is determined by `π`, the image of
   `Po(segmentCountMean π u v γ) ⊗ sampledLengthLaw π u v ^ ℕ` under
   `(n, l) ↦ (l 0 + ⋯ + l (n - 1)) / γ`, and whose mean is `p`, the mean of the genome fraction
   of item 3. The theorem equates the two means; it does not compare the laws. -/
theorem expected_ibd_sharing {ν : Measure S} [IsFiniteMeasure ν] [NeZero ν]
    {P : Measure Ω} [IsProbabilityMeasure P] {π : ℝ → ℝ} {T X Y : S → Ω → ℝ}
    (hG : IsGenomeModel ν P π T X Y) (u v γ : ℝ) :
    (∀ x A C, MeasurableSet A → MeasurableSet C →
      P {ω | T x ω ∈ A ∧ X x ω + Y x ω ∈ C} =
        ∫⁻ t in A ∩ Ioi 0, ENNReal.ofReal (π t) *
          ∫⁻ ℓ in C, ENNReal.ofReal (gammaPDFReal 2 (2 * t) ℓ)) ∧
    (∀ x, P.real {ω | X x ω + Y x ω ∈ Icc u v} = ibdSharingProb π u v) ∧
    ∫ ω, ν.real {x | X x ω + Y x ω ∈ Icc u v} / ν.real univ ∂P = ibdSharingProb π u v ∧
    (∀ Ne : ℝ, 0 < Ne → (∀ t, 0 < t → π t = Real.exp (-t / Ne) / Ne) →
      (∀ x s, 0 ≤ s → Tendsto (fun M : ℕ => noCoalProb M 2 ^ ⌊s / Ne * M⌋₊) atTop
        (𝓝 (P.real {ω | s < T x ω}))) ∧
      (0 ≤ u → u ≤ v → ibdSharingProb π u v =
        4 * Ne ^ 2 * (v - u) * (u + v + 4 * Ne * u * v) /
          ((1 + 2 * Ne * u) ^ 2 * (1 + 2 * Ne * v) ^ 2))) ∧
    (∀ x, P.map (fun ω => X x ω + Y x ω) =
      volume.withDensity fun ℓ => ENNReal.ofReal (coveringLengthDensity π ℓ)) ∧
    (0 < u → IntegrableOn (fun ℓ => coveringLengthDensity π ℓ / ℓ) (Icc u v)) ∧
    (0 ≤ u → u < v → IntegrableOn (fun ℓ => coveringLengthDensity π ℓ / ℓ) (Icc u v) →
      0 < ibdSharingProb π u v ∧ 0 < ∫ ℓ in Icc u v, coveringLengthDensity π ℓ / ℓ ∧
      (∀ ℓ, 0 ≤ sampledLengthDensity π u v ℓ) ∧ IsProbabilityMeasure (sampledLengthLaw π u v) ∧
      sampledLengthLaw π u v (Icc u v ∩ Ioi 0)ᶜ = 0 ∧
      ∫ ℓ, ℓ ∂sampledLengthLaw π u v =
        ibdSharingProb π u v / ∫ ℓ in Icc u v, coveringLengthDensity π ℓ / ℓ ∧
      ∀ x (μ : Measure ℝ), IsProbabilityMeasure μ → μ (Icc u v ∩ Ioi 0)ᶜ = 0 →
        (μ.withDensity (fun ℓ => ENNReal.ofReal (ℓ / ∫ ℓ', ℓ' ∂μ)) =
            (P.map fun ω => X x ω + Y x ω)[|Icc u v] ↔
          μ = sampledLengthLaw π u v)) ∧
    (0 ≤ u → u < v → IntegrableOn (fun ℓ => coveringLengthDensity π ℓ / ℓ) (Icc u v) → 0 < γ →
      ∀ {Ω' : Type u} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
        (N : Ω' → ℕ) (L : ℕ → Ω' → ℝ), IsPoissonSegmentModel Q π u v γ N L →
        Q.map (fun ω => (∑ i ∈ Finset.range (N ω), L i ω) / γ) =
            ((poissonMeasure (segmentCountMean π u v γ)).prod
              (Measure.infinitePi fun _ : ℕ => sampledLengthLaw π u v)).map
              (fun q : ℕ × (ℕ → ℝ) => (∑ i ∈ Finset.range q.1, q.2 i) / γ) ∧
          ∫ ω, (∑ i ∈ Finset.range (N ω), L i ω) / γ ∂Q = ibdSharingProb π u v) := by
  obtain ⟨x₀⟩ : Nonempty S := by
    by_contra hS
    rw [not_nonempty_iff] at hS
    exact NeZero.ne ν (Measure.eq_zero_of_isEmpty ν)
  have h₀ := hG.site x₀
  have hπ := h₀.measurable_density
  have hπ0 := h₀.density_nonneg
  refine ⟨fun x A C hA hC => (hG.site x).measure_mem_add_mem hA hC, fun x => ?_,
    integral_sharedFraction hπ hπ0 hG u v, fun Ne hNe hπN => ⟨fun x s hs => ?_,
      fun hu huv => ibdSharingProb_const_size hNe hπN hu huv⟩,
    fun x => (hG.site x).map_add hπ hπ0, fun hu => integrableOn_div_of_pos h₀ hπ hπ0 hu v,
    fun hu huv hint => ?_, ?_⟩
  · rw [measureReal_def, (hG.site x).measure_add_mem_Icc hπ hπ0,
      ENNReal.toReal_ofReal (ibdSharingProb_nonneg hπ0 u v)]
  · rw [(hG.site x).measureReal_lt_T hNe hπN hs]
    convert tendsto_noCoalProb_pow_floor 2 (div_nonneg hs hNe.le) using 2
    simp
  · obtain ⟨-, hnn, -⟩ := sampledLengthDensity_facts h₀ hπ hπ0 hu huv hint
    obtain ⟨hprob, hcompl, hmean⟩ := sampledLengthLaw_facts h₀ hπ hπ0 hu huv hint
    exact ⟨ibdSharingProb_pos h₀ hπ hπ0 hu huv, sampled_norm h₀ hπ hπ0 hu huv hint, hnn, hprob,
      hcompl, hmean, fun x μ _ hμ => lengthBiased_iff (hG.site x) hπ hπ0 hu huv hint μ hμ⟩
  · intro hu huv hint hγ Ω' _ Q _ N L hM
    exact poisson_fraction h₀ hπ hπ0 hu huv hint hγ hM

end Domains.Biology.PopulationGenetics.Coalescent.IBDSharing
