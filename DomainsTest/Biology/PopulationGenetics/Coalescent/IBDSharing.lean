/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.IBDSharing
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.WithDensity

/-! Tests for expected IBD sharing from coalescence times and Erlang segment lengths: the Erlang
density, the constant-size closed form (its boundary `u = v`, a numerical value and its
difference form), the sampled-segment law at the zero endpoint `u = 0` for constant size, and
non-vacuity witnesses for the three models. The site model is realised
on `ℝ × (ℝ × ℝ)` as the coalescence-time law with density `e^{-t}` (constant size `N_e = 1`)
composed with the kernel `t ↦ Exp(2t) ⊗ Exp(2t)`; the genome model has one site; the Poisson
model is a product of a Poisson law and an i.i.d. sequence. The main theorem is then applied to
the witnesses. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.IBDSharing

open Domains.Biology.PopulationGenetics.Coalescent.IBDSharing
open MathlibExt.Biology.PopulationGenetics.Coalescent (noCoalProb tendsto_noCoalProb_pow_floor)

/-! ### The Erlang density and the constant-size closed form -/

/-- `f(ℓ | t) = (2t)² ℓ e^{-2tℓ}` for `ℓ ≥ 0`: at `t = 1/2` and `ℓ = 1` it is `e^{-1}`. -/
example : gammaPDFReal 2 (2 * (1 / 2)) 1 = Real.exp (-1) := by
  have hΓ : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    simp
  norm_num [gammaPDFReal, hΓ]

/-- The Erlang density vanishes at negative lengths. -/
example (t : ℝ) : gammaPDFReal 2 (2 * t) (-1) = 0 := by
  simp [gammaPDFReal]

/-- `N_e = 1`, `R = [0, 1]`: `4 · 1 · (0 + 1) / (1 · 3²) = 4 / 9`. -/
example : ibdSharingProb (fun t => Real.exp (-t / 1) / 1) 0 1 = 4 / 9 := by
  rw [ibdSharingProb_const_size one_pos (fun _ _ => rfl) le_rfl zero_le_one]
  norm_num

/-- `N_e = 1`, `R = [1, 2]`: `4 · 1 · (1 + 2 + 8) / (3² · 5²) = 44 / 225`. -/
example : ibdSharingProb (fun t => Real.exp (-t / 1) / 1) 1 2 = 44 / 225 := by
  rw [ibdSharingProb_const_size one_pos (fun _ _ => rfl) zero_le_one one_le_two]
  norm_num

/-- A degenerate range `[u, u]` has probability zero. -/
example {Ne u : ℝ} (hNe : 0 < Ne) (hu : 0 ≤ u) :
    ibdSharingProb (fun t => Real.exp (-t / Ne) / Ne) u u = 0 := by
  rw [ibdSharingProb_const_size hNe (fun _ _ => rfl) hu le_rfl]
  simp

/-- The closed form is the difference `(1 + 4 N_e u) / (1 + 2 N_e u)² - (1 + 4 N_e v) /
(1 + 2 N_e v)²` of the probabilities of the ranges `[u, ∞)` and `[v, ∞)`. -/
example {Ne u v : ℝ} (hNe : 0 < Ne) (hu : 0 ≤ u) (huv : u ≤ v) :
    ibdSharingProb (fun t => Real.exp (-t / Ne) / Ne) u v =
      (1 + 4 * Ne * u) / (1 + 2 * Ne * u) ^ 2 - (1 + 4 * Ne * v) / (1 + 2 * Ne * v) ^ 2 := by
  rw [ibdSharingProb_const_size hNe (fun _ _ => rfl) hu huv]
  have h1 : 0 < 1 + 2 * Ne * u := by positivity
  have h2 : 0 < 1 + 2 * Ne * v := by nlinarith
  rw [div_sub_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity)
    (by positivity)]
  ring

/-! ### A site model with constant size `N_e = 1` -/

/-- The coalescence-time density `e^{-t}` of a constant population of size `1`. -/
noncomputable def piOne (t : ℝ) : ℝ := Real.exp (-t)

lemma measurable_piOne : Measurable piOne := by
  unfold piOne
  fun_prop

lemma piOne_eq (t : ℝ) : piOne t = Real.exp (-t / 1) / 1 := by
  simp [piOne]

/-- The kernel `t ↦ Exp(2t) ⊗ Exp(2t)` of the two breakpoint distances. -/
noncomputable def breakpointKernel : Kernel ℝ (ℝ × ℝ) :=
  Kernel.withDensity (Kernel.const ℝ (volume : Measure (ℝ × ℝ)))
    fun t p => exponentialPDF (2 * t) p.1 * exponentialPDF (2 * t) p.2

lemma measurable_breakpointDensity : Measurable (Function.uncurry fun (t : ℝ) (p : ℝ × ℝ) =>
    exponentialPDF (2 * t) p.1 * exponentialPDF (2 * t) p.2) := by
  have h : Measurable fun q : ℝ × ℝ => exponentialPDF (2 * q.1) q.2 := by
    unfold exponentialPDF exponentialPDFReal gammaPDFReal
    exact (Measurable.ite (measurableSet_le measurable_const measurable_snd) (by fun_prop)
      measurable_const).ennreal_ofReal
  exact (h.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    (h.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

instance : IsSFiniteKernel breakpointKernel :=
  Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top

lemma breakpointKernel_apply (t : ℝ) :
    breakpointKernel t = (expMeasure (2 * t)).prod (expMeasure (2 * t)) := by
  have hm : Measurable (exponentialPDF (2 * t)) :=
    (measurable_exponentialPDFReal (2 * t)).ennreal_ofReal
  rw [breakpointKernel, Kernel.withDensity_apply _ measurable_breakpointDensity,
    Kernel.const_apply, Measure.volume_eq_prod]
  exact (prod_withDensity hm hm).symm

/-- The law of the coalescence time, of density `e^{-t}` on `(0, ∞)`. -/
noncomputable def constSizeTimeLaw : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun t => ENNReal.ofReal (piOne t)

instance : IsProbabilityMeasure constSizeTimeLaw := by
  constructor
  rw [constSizeTimeLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [piOne]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (ae_of_all _ fun t => (Real.exp_pos _).le), integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

/-- The joint law of `(T, (X, Y))`. -/
noncomputable def siteMeasure : Measure (ℝ × (ℝ × ℝ)) := constSizeTimeLaw ⊗ₘ breakpointKernel

lemma siteMeasure_prod {A : Set ℝ} {B : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    siteMeasure (A ×ˢ B) = ∫⁻ t in A ∩ Ioi 0, ENNReal.ofReal (piOne t) *
      ((expMeasure (2 * t)).prod (expMeasure (2 * t))) B := by
  rw [siteMeasure, Measure.compProd_apply_prod hA hB, constSizeTimeLaw,
    setLIntegral_withDensity_eq_setLIntegral_mul _ measurable_piOne.ennreal_ofReal
      (breakpointKernel.measurable_coe hB) hA, Measure.restrict_restrict hA]
  simp only [Pi.mul_apply, breakpointKernel_apply]

instance : IsProbabilityMeasure siteMeasure := by
  constructor
  rw [← univ_prod_univ, siteMeasure_prod MeasurableSet.univ MeasurableSet.univ, univ_inter]
  have hcongr : EqOn (fun t => ENNReal.ofReal (piOne t) *
      ((expMeasure (2 * t)).prod (expMeasure (2 * t))) univ)
      (fun t => ENNReal.ofReal (Real.exp (-t))) (Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    have := isProbabilityMeasure_expMeasure (show 0 < 2 * t by positivity)
    simp [piOne]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_exp_neg_Ioi 0) (ae_of_all _ fun t => (Real.exp_pos _).le),
    integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

/-- **Non-vacuity of `IsSiteModel`.** -/
theorem siteModel :
    IsSiteModel siteMeasure piOne (fun ω => ω.1) (fun ω => ω.2.1) (fun ω => ω.2.2) where
  measurable_density := measurable_piOne
  density_nonneg _ _ := (Real.exp_pos _).le
  measurable_T := measurable_fst
  measurable_X := measurable_fst.comp measurable_snd
  measurable_Y := measurable_snd.comp measurable_snd
  joint A B hA hB := by
    rw [← siteMeasure_prod hA hB]
    rfl

/-- **Non-vacuity of `IsGenomeModel`**, with a genome of one site. -/
theorem genomeModel :
    IsGenomeModel (Measure.dirac ()) siteMeasure piOne (fun _ ω => ω.1) (fun _ ω => ω.2.1)
      (fun _ ω => ω.2.2) where
  measurable_X := (measurable_fst.comp measurable_snd).comp measurable_snd
  measurable_Y := (measurable_snd.comp measurable_snd).comp measurable_snd
  site _ := siteModel

/-- The main theorem applied to the witness: the probability that a site lies in a shared
segment with length in `[1, 2]` is `44 / 225` when `N_e = 1`. -/
example : siteMeasure.real {ω | ω.2.1 + ω.2.2 ∈ Icc 1 2} = 44 / 225 := by
  rw [(expected_ibd_sharing genomeModel 1 2 1).2.1 (),
    ibdSharingProb_const_size one_pos (fun t _ => piOne_eq t) zero_le_one one_le_two]
  norm_num

/-- The main theorem applied to the witness: `P(T > 1)` is the limit of the Wright–Fisher
probabilities that two lineages have not coalesced, so it is `e^{-1}`. -/
example : siteMeasure.real {ω | 1 < ω.1} = Real.exp (-1) := by
  have h : Tendsto (fun M : ℕ => noCoalProb M 2 ^ ⌊(1 : ℝ) / 1 * M⌋₊) atTop
      (𝓝 (siteMeasure.real {ω | 1 < ω.1})) :=
    ((expected_ibd_sharing genomeModel 1 2 1).2.2.2.1 1 one_pos
      (fun t _ => piOne_eq t)).1 () 1 zero_le_one
  rw [tendsto_nhds_unique h (tendsto_noCoalProb_pow_floor 2 (by norm_num))]
  norm_num

/-! ### Sampled segments at the zero endpoint -/

/-- For `N_e = 1`, the covering density is `h(ℓ) = 8 ℓ / (1 + 2ℓ)³` for `ℓ ≥ 0`. -/
lemma coveringLengthDensity_piOne {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    coveringLengthDensity piOne ℓ = 8 * ℓ / (1 + 2 * ℓ) ^ 3 := by
  rw [coveringLengthDensity_const_size one_pos (fun t _ => piOne_eq t) hℓ]
  ring

lemma div_eq_ae : (fun ℓ => 8 / (1 + 2 * ℓ) ^ 3) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
    fun ℓ => coveringLengthDensity piOne ℓ / ℓ := by
  have hne : ∀ᵐ ℓ : ℝ, ℓ ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with ℓ hℓ hℓ0
  rw [coveringLengthDensity_piOne hℓ.1]
  have : 0 < 1 + 2 * ℓ := by linarith [hℓ.1]
  field_simp

/-- At `u = 0` the normalising integrand `ℓ⁻¹ h(ℓ)` is integrable on `[0, 1]` for `N_e = 1`. -/
lemma integrableOn_zero_one :
    IntegrableOn (fun ℓ => coveringLengthDensity piOne ℓ / ℓ) (Icc 0 1) := by
  have hc : ContinuousOn (fun ℓ : ℝ => 8 / (1 + 2 * ℓ) ^ 3) (Icc 0 1) :=
    continuousOn_const.div (by fun_prop) fun ℓ hℓ => by
      have : 0 < 1 + 2 * ℓ := by linarith [hℓ.1]
      positivity
  exact hc.integrableOn_Icc.congr_fun_ae div_eq_ae

/-- The normaliser `∫_{[0, 1]} ℓ⁻¹ h(ℓ) dℓ = ∫_{[0, 1]} 8 / (1 + 2ℓ)³ dℓ = 16 / 9` for
`N_e = 1`. -/
lemma normaliser_zero_one :
    ∫ ℓ in Icc (0 : ℝ) 1, coveringLengthDensity piOne ℓ / ℓ = 16 / 9 := by
  rw [← setIntegral_congr_ae₀ measurableSet_Icc.nullMeasurableSet
    ((ae_restrict_iff' measurableSet_Icc).1 div_eq_ae), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ℓ => -2 / (1 + 2 * ℓ) ^ 2)]
  · norm_num
  · intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hpos : 0 < 1 + 2 * x := by linarith [hx.1]
    have hg : HasDerivAt (fun y => 1 + 2 * y) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).const_add 1
    have hp : HasDerivAt (fun y => (1 + 2 * y) ^ 2) (((2 : ℕ) : ℝ) * (1 + 2 * x) ^ (2 - 1) * 2)
        x := hg.pow 2
    convert (hasDerivAt_const x (-2 : ℝ)).div hp (pow_pos hpos 2).ne' using 1
    field_simp
    ring
  · exact (continuousOn_const.div (by fun_prop) fun ℓ hℓ => by
      rw [uIcc_of_le zero_le_one] at hℓ
      have : 0 < 1 + 2 * ℓ := by linarith [hℓ.1]
      positivity : ContinuousOn (fun ℓ : ℝ => 8 / (1 + 2 * ℓ) ^ 3) (uIcc 0 1)).intervalIntegrable

/-- The main theorem at `u = 0` (Palamara et al. 2012, constant size): for `N_e = 1` and
`R = [0, 1]` the sampled-segment law is a probability law, and its mean is
`p / Z = (4 / 9) / (16 / 9) = 1 / 4`. -/
example : IsProbabilityMeasure (sampledLengthLaw piOne 0 1) ∧
    ∫ ℓ, ℓ ∂sampledLengthLaw piOne 0 1 = 1 / 4 := by
  obtain ⟨-, -, -, hprob, -, hmean, -⟩ :=
    (expected_ibd_sharing genomeModel 0 1 1).2.2.2.2.2.2.1 le_rfl zero_lt_one integrableOn_zero_one
  refine ⟨hprob, ?_⟩
  rw [hmean, normaliser_zero_one,
    ibdSharingProb_const_size one_pos (fun t _ => piOne_eq t) le_rfl zero_le_one]
  norm_num

/-! ### A Poisson model of shared segments -/

instance : IsProbabilityMeasure (sampledLengthLaw piOne 1 2) :=
  ((expected_ibd_sharing genomeModel 1 2 1).2.2.2.2.2.2.1 zero_le_one one_lt_two
    ((expected_ibd_sharing genomeModel 1 2 1).2.2.2.2.2.1 one_pos)).2.2.2.1

/-- A Poisson number of segments and an independent i.i.d. sequence of segment lengths, over a
region of genetic length `1` with `R = [1, 2]`. -/
noncomputable def segmentSpace : Measure (ℕ × (ℕ → ℝ)) :=
  (poissonMeasure (segmentCountMean piOne 1 2 1)).prod
    (Measure.infinitePi fun _ : ℕ => sampledLengthLaw piOne 1 2)

instance : IsProbabilityMeasure segmentSpace := by
  unfold segmentSpace
  infer_instance

/-- **Non-vacuity of `IsPoissonSegmentModel`.** -/
theorem poissonSegmentModel :
    IsPoissonSegmentModel segmentSpace piOne 1 2 1 (fun q => q.1) (fun i q => q.2 i) where
  hasLaw_count := ⟨measurable_fst.aemeasurable, by simp [segmentSpace]⟩
  hasLaw_length i := by
    refine ⟨((measurable_pi_apply i).comp measurable_snd).aemeasurable, ?_⟩
    rw [show (fun q : ℕ × (ℕ → ℝ) => q.2 i) = (fun x : ℕ → ℝ => x i) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply i) measurable_snd, segmentSpace,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]
  iIndepFun_length := by
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map fun i =>
      ((measurable_pi_apply i).comp measurable_snd :
        Measurable fun q : ℕ × (ℕ → ℝ) => q.2 i)).2 ?_
    change Measure.map (fun (q : ℕ × (ℕ → ℝ)) (i : ℕ) => q.2 i) segmentSpace =
      Measure.infinitePi fun i => Measure.map (fun q : ℕ × (ℕ → ℝ) => q.2 i) segmentSpace
    have hsnd : (fun (q : ℕ × (ℕ → ℝ)) (i : ℕ) => q.2 i) = Prod.snd := rfl
    rw [hsnd, segmentSpace, Measure.map_snd_prod, measure_univ, one_smul]
    congr 1
    funext i
    rw [show (fun q : ℕ × (ℕ → ℝ) => q.2 i) = (fun x : ℕ → ℝ => x i) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply i) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.infinitePi_map_eval]
  indepFun_count_length := indepFun_prod (X := id) (Y := id) measurable_id measurable_id

/-- The main theorem applied to the witness: the expected shared fraction under the Poisson
model is the per-site probability `44 / 225`. -/
example : ∫ q, (∑ i ∈ Finset.range q.1, q.2 i) / 1 ∂segmentSpace = 44 / 225 := by
  have h := (expected_ibd_sharing genomeModel 1 2 1).2.2.2.2.2.2.2 zero_le_one one_lt_two
    ((expected_ibd_sharing genomeModel 1 2 1).2.2.2.2.2.1 one_pos) one_pos segmentSpace
    (fun q => q.1) (fun i q => q.2 i) poissonSegmentModel
  rw [h.2, ibdSharingProb_const_size one_pos (fun t _ => piOne_eq t) zero_le_one one_le_two]
  norm_num

end DomainsTest.Biology.PopulationGenetics.Coalescent.IBDSharing
