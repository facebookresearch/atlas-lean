/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Linkage
public import MathlibExt.Probability.Distributions.GammaMoments
public import MathlibExt.Probability.Process.ThinningMean
public import MathlibExt.Probability.Renewal.Equilibrium
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.MeasurableSpace.NCard
import MathlibExt.Probability.Distributions.Gamma

/-!
# Gamma renewal model of chiasma placement

Wong, Wenger, Hartl and Wirth (2018) simulate meiosis by placing the chiasmata along a bivalent
with gamma distributed distances between successive chiasmata, of shape `v` and scale `1 / (2 v)`,
so of mean `1 / 2` Morgan (`50` cM), and by resolving each chiasma on one sister chromatid of each
homolog, chosen independently for each chiasma; one chromatid of each bivalent then goes to a
haploid product. Without an obligate chiasma, the chiasmata are the points of a renewal process
started before the chromosome: Wong et al. place its first point `10^5` base pairs before the
chromosome. `IsGammaChiasmaModel` starts the process instead in equilibrium, as an idealization of
a start far before the chromosome: the distance from the left end to the first chiasma has the
equilibrium residual law of the gamma law, which, for a non-arithmetic interarrival law, is the
limit law as `t → ∞` of the time from `t` to the next renewal of a renewal process (Gallager 2011,
§4.8.3). For this process the calibration below is exact.

The model is calibrated to the Morgan: there are on average `2` chiasmata per Morgan, a fixed
chromatid is involved in each chiasma with probability `1 / 2`, so its crossovers form the
`1 / 2`-thinning of the chiasma process, with on average `1` crossover per Morgan
(`IsGammaChiasmaModel.morgan_calibration`). The shape `v ≥ 1` measures crossover interference,
shape `1` meaning none (Wong, Wenger, Hartl and Wirth 2018, legend of Fig. 1): the coefficient of
variation of the distance between successive chiasmata is `v ^ (-1 / 2)`, which is `1` at `v = 1`,
where the distances are exponential, and below `1` for `v > 1`
(`IsGammaChiasmaModel.interference_parameter`). At `v = 1` the chiasmata form a Poisson process of
rate `2` per Morgan and the crossovers of a chromatid a Poisson process of rate `1`, so the number
of crossovers between two loci `d` Morgans apart is Poisson of mean `d` and the recombination
fraction is Haldane's map function `(1 - e^{-2d}) / 2` (`IsGammaChiasmaModel.haldane_of_shape_one`).

## Main definitions

* `IsGammaChiasmaModel v T C G P`: the gamma renewal model of chiasma placement with shape `v`.

## Main results

* `IsGammaChiasmaModel.morgan_calibration`: `2` chiasmata per Morgan on average; each chromatid is
  involved in each chiasma with probability `1 / 2`, independently of the other chiasmata and of
  the counting process of the chiasmata; `1` crossover per Morgan on average on each chromatid.
* `IsGammaChiasmaModel.interference_parameter`: the distance between successive chiasmata has mean
  `1 / 2`, variance `1 / (4 v)` and coefficient of variation `v ^ (-1 / 2)`; it is exponential at
  `v = 1`, and its coefficient of variation is below `1` for `v > 1`.
* `IsGammaChiasmaModel.haldane_of_shape_one`: at `v = 1`, the chiasmata form a Poisson process of
  rate `2`, the crossovers of each chromatid a Poisson process of rate `1`, the number of crossovers
  of a chromatid between two loci `d` Morgans apart is Poisson of mean `d`, and the recombination
  fraction of the haploid product is `haldane d`.

## Conventions

Distances along the chromosome are genetic map distances in Morgans, measured from the left end of
the chromosome. The chiasmata are numbered from `0` in order along the map: the chiasma numbered
`i` lies at `PoissonProcess.arrivalTime T (i + 1) = T 0 + ⋯ + T i`, and `PoissonProcess.count T t`
chiasmata lie in `[0, t]`. On a bivalent of map length `ℓ` the chiasmata are those in `[0, ℓ]`, and
the statements below about `[0, ℓ]` and about loci in it concern that bivalent. A chromatid is a
pair `(h, j) : Fin 2 × Fin 2`, the sister chromatid `j` of the homolog `h`; it changes from one
homolog to the other at each chiasma that involves it, so two loci are recombinant on it when an
odd number of crossovers lies between them.

## References

* W. Wong, E. A. Wenger, D. L. Hartl and D. F. Wirth, *Modeling the genetic relatedness of
  Plasmodium falciparum parasites following meiotic recombination and cotransmission*, PLoS
  Comput. Biol. 14 (2018), e1005923, Methods, "Simulating meiosis and recombination", and the
  legend of Fig. 1.
* R. G. Gallager, *Discrete Stochastic Processes*, course notes for MIT 6.262, MIT
  OpenCourseWare (2011), ch. 4, §4.8.3 (the equilibrium process).
* J. B. S. Haldane, *The combination of linkage values, and the calculation of distances
  between the loci of linked factors*, J. Genet. 8 (1919), 299–309.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Biology.PopulationGenetics.Linkage (haldane poissonMeasure_real_odd)
open scoped ENNReal NNReal

namespace Domains.Biology.PopulationGenetics.GammaRenewalChiasma

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The **gamma renewal model of chiasma placement**, without obligate chiasma, with shape `v`, on a
bivalent whose genetic map is measured in Morgans from its left end `0`: the model of Wong, Wenger,
Hartl and Wirth (2018, Methods), who start the renewal process at a chiasma `10^5` base pairs before
the chromosome, with the process started instead in equilibrium.

* The shape is `v ≥ 1`.
* The chiasmata are the points of an equilibrium renewal process (Gallager 2011, §4.8.3): the
  distance `T 0` from the left end to the first chiasma has the equilibrium residual law of the
  gamma law of shape `v` and scale `1 / (2 v)`, of density `P(d > x) / E d` on `[0, ∞)` for `d`
  of that gamma law; the distances `T (n + 1)` between successive chiasmata have that gamma law,
  of density `(2v)^v / Γ(v) d^(v-1) e^{-2 v d}` on `d > 0` (`gammaMeasure v (2 * v)`, of rate
  `2 v`); and all of them are independent. The chiasma numbered `i` (from `0`, in order along the
  map) lies at `T 0 + ⋯ + T i`.
* The chiasma numbered `i` involves the sister chromatid `C i h` of each homolog `h`: the choices
  `C i` are measurable, uniform on `Fin 2 → Fin 2`, and independent of each other.
* The chromatid `G = (h, j)`, the sister chromatid `j` of the homolog `h`, that goes to the haploid
  product is uniform on `Fin 2 × Fin 2`.
* The chiasma positions are independent of the chromatid choices, and `G` is independent of both.
-/
structure IsGammaChiasmaModel (v : ℝ) (T : ℕ → Ω → ℝ) (C : ℕ → Ω → Fin 2 → Fin 2)
    (G : Ω → Fin 2 × Fin 2) (P : Measure Ω) : Prop where
  /-- The shape is at least `1`. -/
  one_le_shape : 1 ≤ v
  /-- The distance from the left end to the first chiasma has the equilibrium residual law of the
  gamma law of shape `v` and rate `2 v`. -/
  hasLaw_first : HasLaw (T 0) (equilibriumResidualMeasure (gammaMeasure v (2 * v))) P
  /-- The distance between successive chiasmata has the gamma law of shape `v` and rate `2 v`. -/
  hasLaw_interChiasma : ∀ n, HasLaw (T (n + 1)) (gammaMeasure v (2 * v)) P
  /-- The distances are independent. -/
  iIndepFun_dist : iIndepFun T P
  /-- The chromatid choices are measurable. -/
  measurable_choice : ∀ i, Measurable (C i)
  /-- Each chiasma involves a uniformly chosen sister chromatid of each homolog. -/
  hasLaw_choice : ∀ i, HasLaw (C i) (uniformOn univ) P
  /-- The chromatid choices of different chiasmata are independent. -/
  iIndepFun_choice : iIndepFun C P
  /-- The chromatid that goes to the haploid product is uniform among the four. -/
  hasLaw_product : HasLaw G (uniformOn univ) P
  /-- The chiasma positions are independent of the chromatid choices. -/
  indepFun_dist_choice : IndepFun (fun ω n ↦ T n ω) (fun ω i ↦ C i ω) P
  /-- The chromatid that goes to the haploid product is independent of the chiasma positions and
  of the chromatid choices. -/
  indepFun_product : IndepFun (fun ω ↦ ((fun n ↦ T n ω), fun i ↦ C i ω)) G P

-- Whether the chromatid `c = (h, j)`, the sister chromatid `j` of the homolog `h`, is involved in
-- the chiasma numbered `i`.
def involves (C : ℕ → Ω → Fin 2 → Fin 2) (c : Fin 2 × Fin 2) (i : ℕ) (ω : Ω) : Bool :=
  decide (C i ω c.1 = c.2)

-- The number of crossovers in `[0, t]` on the chromatid `c`: the thinning of the counting process
-- of the chiasmata that keeps those involving `c`.
noncomputable def crossoverCount (T : ℕ → Ω → ℝ) (C : ℕ → Ω → Fin 2 → Fin 2) (c : Fin 2 × Fin 2)
    (t : ℝ≥0) (ω : Ω) : ℕ :=
  PoissonProcess.thinning (PoissonProcess.count T) (involves C c) t ω

/-! ### Auxiliary facts -/

-- The gamma law of shape `v` and rate `2 v` gives no mass to the negative half-line.
private lemma gammaMeasure_Iio_zero (v : ℝ) : gammaMeasure v (2 * v) (Iio 0) = 0 := by
  have h := ae_nonneg_gammaMeasure v (2 * v)
  rw [ae_iff] at h
  simp only [not_le] at h
  exact h

-- The gamma law of shape `v > 0` and rate `2 v` has mean `1 / 2`.
private lemma integral_id_gammaMeasure_two_mul {v : ℝ} (hv : 0 < v) :
    ∫ x, x ∂gammaMeasure v (2 * v) = 1 / 2 := by
  rw [integral_id_gammaMeasure hv (by positivity)]
  field_simp

-- The same mean, as the lower integral that `equilibriumResidualMeasure` uses.
private lemma lintegral_ofReal_gammaMeasure_two_mul {v : ℝ} (hv : 0 < v) :
    ∫⁻ x, ENNReal.ofReal x ∂gammaMeasure v (2 * v) = 2⁻¹ := by
  have hint : Integrable (fun x : ℝ ↦ x) (gammaMeasure v (2 * v)) :=
    integrable_id_gammaMeasure hv (by positivity)
  have h0 : 0 ≤ᵐ[gammaMeasure v (2 * v)] fun x : ℝ ↦ x := by
    filter_upwards [ae_nonneg_gammaMeasure v (2 * v)] with x hx using hx
  rw [← ofReal_integral_eq_lintegral_ofReal hint h0, integral_id_gammaMeasure_two_mul hv,
    one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

-- A uniform choice in `Fin 2 → Fin 2` picks a given value at a given point with probability
-- `1 / 2`.
private lemma uniformOn_univ_eval_eq (h j : Fin 2) :
    (uniformOn univ : Measure (Fin 2 → Fin 2)) {f | f h = j} = 2⁻¹ := by
  have hset : {f : Fin 2 → Fin 2 | f h = j} =
      ((Finset.univ.filter fun f : Fin 2 → Fin 2 ↦ f h = j : Finset _) : Set _) := by
    ext f
    simp
  have hcard : (Finset.univ.filter fun f : Fin 2 → Fin 2 ↦ f h = j).card = 2 := by
    fin_cases h <;> fin_cases j <;> decide
  rw [uniformOn_univ, hset, Measure.count_apply_finset, hcard, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, pow_two, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (by simp) (by simp), mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp),
    mul_one]

-- The number of points of the counting process of a sequence of distances in `[0, t]` is a
-- measurable function of the sequence.
private lemma measurable_count_seq (t : ℝ≥0) :
    Measurable fun s : ℕ → ℝ ↦ PoissonProcess.count (fun n (s : ℕ → ℝ) ↦ s n) t s := by
  change Measurable fun s : ℕ → ℝ ↦
    {n | ∑ i ∈ Finset.range (n + 1), s i ≤ (t : ℝ)}.ncard
  refine measurable_ncard.comp (Measurable.of_mem fun n ↦ ?_)
  simp only [mem_ofPred_eq]
  exact measurableSet_setOfPred.1 (measurableSet_le
    (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const)

-- The number of crossovers on the chromatid `c` in `[0, t]` is a measurable function of the
-- sequence of distances and of the sequence of chromatid choices.
private lemma measurable_crossoverCount_seq (c : Fin 2 × Fin 2) (t : ℝ≥0) :
    Measurable fun p : (ℕ → ℝ) × (ℕ → Fin 2 → Fin 2) ↦
      crossoverCount (fun n (p : (ℕ → ℝ) × (ℕ → Fin 2 → Fin 2)) ↦ p.1 n) (fun i p ↦ p.2 i) c t p
      := by
  -- The number of marked indices below `n`.
  set g : (ℕ → Fin 2 → Fin 2) × ℕ → ℕ := fun q ↦
    ∑ i ∈ Finset.range q.2, if q.1 i c.1 = c.2 then 1 else 0 with hg
  have hgm : Measurable g := by
    refine measurable_from_prod_countable_left fun n ↦ ?_
    -- For fixed `n`, `g` reads only the first `n` choices.
    have hrestr : Measurable fun (u : ℕ → Fin 2 → Fin 2) (i : Fin n) ↦ u i :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_apply (i : ℕ)
    have heq : (fun u ↦ g (u, n)) = (fun w : Fin n → Fin 2 → Fin 2 ↦
        ∑ i : Fin n, if w i c.1 = c.2 then 1 else 0) ∘ fun u i ↦ u i := by
      ext u
      simp only [hg, Function.comp_apply]
      exact Finset.sum_range fun i ↦ if u i c.1 = c.2 then 1 else 0
    rw [heq]
    exact (measurable_of_countable _).comp hrestr
  have heq : (fun p : (ℕ → ℝ) × (ℕ → Fin 2 → Fin 2) ↦
      crossoverCount (fun n (p : (ℕ → ℝ) × (ℕ → Fin 2 → Fin 2)) ↦ p.1 n) (fun i p ↦ p.2 i) c t p)
      = fun p ↦ g (p.2, PoissonProcess.count (fun n (s : ℕ → ℝ) ↦ s n) t p.1) := by
    ext p
    simp only [crossoverCount, PoissonProcess.thinning, involves, decide_eq_true_eq,
      Finset.card_filter, hg]
    rfl
  rw [heq]
  exact hgm.comp (measurable_snd.prodMk ((measurable_count_seq t).comp measurable_fst))

namespace IsGammaChiasmaModel

variable {v : ℝ} {T : ℕ → Ω → ℝ} {C : ℕ → Ω → Fin 2 → Fin 2} {G : Ω → Fin 2 × Fin 2}

-- The shape is positive.
theorem shape_pos (h : IsGammaChiasmaModel v T C G P) : 0 < v :=
  lt_of_lt_of_le one_pos h.one_le_shape

-- The model lives on a probability space.
theorem isProbabilityMeasure (h : IsGammaChiasmaModel v T C G P) : IsProbabilityMeasure P :=
  h.hasLaw_product.isProbabilityMeasure

-- Every distance is almost everywhere measurable.
theorem aemeasurable_dist (h : IsGammaChiasmaModel v T C G P) (n : ℕ) : AEMeasurable (T n) P := by
  cases n with
  | zero => exact h.hasLaw_first.aemeasurable
  | succ n => exact (h.hasLaw_interChiasma n).aemeasurable

/-- **Morgan calibration of the gamma renewal model of chiasma placement.** In the gamma renewal
model with shape `v` (`IsGammaChiasmaModel`, after Wong, Wenger, Hartl and Wirth 2018), whose
renewal process is in equilibrium, on a bivalent of map length `ℓ` Morgans, and for every
chromatid `c`:
* the expected number of chiasmata in `[0, ℓ]` is `2 ℓ`: there are `2` chiasmata per Morgan;
* `c` is involved in each chiasma with probability `1 / 2`, independently of the other chiasmata
  and of the counting process of the chiasmata as a random path, so that the crossovers on `c`,
  the chiasmata that involve it, form the `1 / 2`-thinning of the chiasma process;
* the expected number of crossovers on `c` in `[0, ℓ]` is `ℓ`: there is `1` crossover per Morgan on
  each chromatid, the defining property of the Morgan. -/
theorem morgan_calibration (h : IsGammaChiasmaModel v T C G P) (ℓ : ℝ≥0) (c : Fin 2 × Fin 2) :
    ∫⁻ ω, (PoissonProcess.count T ℓ ω : ℝ≥0∞) ∂P = 2 * ℓ ∧
      (∀ i, P {ω | involves C c i ω = true} = 2⁻¹) ∧ iIndepFun (involves C c) P ∧
      IndepFun (fun ω t ↦ PoissonProcess.count T t ω) (fun ω i ↦ involves C c i ω) P ∧
      ∫⁻ ω, (crossoverCount T C c ℓ ω : ℝ≥0∞) ∂P = ℓ := by
  have hv := h.shape_pos
  have := h.isProbabilityMeasure
  have hm := lintegral_ofReal_gammaMeasure_two_mul hv
  -- Two chiasmata per Morgan.
  have hcount : ∫⁻ ω, (PoissonProcess.count T ℓ ω : ℝ≥0∞) ∂P = 2 * ℓ := by
    rw [PoissonProcess.lintegral_count_of_hasLaw_equilibriumResidualMeasure
      (gammaMeasure_Iio_zero v) (by rw [hm]; norm_num) (by rw [hm]; norm_num) h.hasLaw_first
      h.hasLaw_interChiasma h.iIndepFun_dist ℓ, hm, div_eq_mul_inv, inv_inv, mul_comm]
  -- Each chromatid is involved in each chiasma with probability `1 / 2`.
  have hprob (i : ℕ) : P {ω | involves C c i ω = true} = 2⁻¹ := by
    have hmeas : MeasurableSet {f : Fin 2 → Fin 2 | f c.1 = c.2} :=
      measurableSet_eq_fun (measurable_pi_apply c.1) measurable_const
    simpa [involves, uniformOn_univ_eval_eq] using (h.hasLaw_choice i).measure_eq hmeas
  have hmark : Measurable fun f : Fin 2 → Fin 2 ↦ decide (f c.1 = c.2) := measurable_of_countable _
  have hind : iIndepFun (involves C c) P := h.iIndepFun_choice.comp _ fun _ ↦ hmark
  have hmarks : Measurable fun (u : ℕ → Fin 2 → Fin 2) (i : ℕ) ↦ decide (u i c.1 = c.2) :=
    measurable_pi_iff.2 fun i ↦ hmark.comp (measurable_pi_apply i)
  have hpath : Measurable fun (s : ℕ → ℝ) (t : ℝ≥0) ↦
      PoissonProcess.count (fun n (s : ℕ → ℝ) ↦ s n) t s :=
    measurable_pi_iff.2 fun t ↦ measurable_count_seq t
  have hindep : IndepFun (fun ω t ↦ PoissonProcess.count T t ω)
      (fun ω i ↦ involves C c i ω) P :=
    h.indepFun_dist_choice.comp hpath hmarks
  refine ⟨hcount, hprob, hind, hindep, ?_⟩
  -- One crossover per Morgan.
  have hseq : AEMeasurable (fun ω n ↦ T n ω) P := AEMeasurable.of_eval h.aemeasurable_dist
  have hN : AEMeasurable (PoissonProcess.count T ℓ) P :=
    (measurable_count_seq ℓ).comp_aemeasurable hseq
  change ∫⁻ ω, (PoissonProcess.thinning (PoissonProcess.count T) (involves C c) ℓ ω : ℝ≥0∞) ∂P = ℓ
  rw [PoissonProcess.lintegral_thinning (B := involves C c) hN
    (fun i ↦ (hmark.comp (h.measurable_choice i)).aemeasurable) hprob
    (fun i ↦ hindep.comp (measurable_pi_apply ℓ) (measurable_pi_apply i)), hcount,
    ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- **The shape is an interference parameter.** In the gamma renewal model of chiasma placement
with shape `v`, whose shape measures crossover interference, shape `1` meaning none (Wong, Wenger,
Hartl and Wirth 2018, legend of Fig. 1), the distance `T (n + 1)` between two successive chiasmata
has mean `1 / 2` Morgan, variance `1 / (4 v)` and coefficient of variation `v ^ (-1 / 2)`. At
`v = 1` it has the exponential law of rate `2` and coefficient of variation `1`. For `v > 1` its
coefficient of variation is below `1`, its value at `v = 1`: relative to their mean, the distances
between successive chiasmata vary less than exponential distances. -/
theorem interference_parameter (h : IsGammaChiasmaModel v T C G P) (n : ℕ) :
    P[T (n + 1)] = 1 / 2 ∧ Var[T (n + 1); P] = 1 / (4 * v) ∧
      √(Var[T (n + 1); P]) / P[T (n + 1)] = v ^ (-(1 / 2) : ℝ) ∧
      (v = 1 → HasLaw (T (n + 1)) (expMeasure 2) P) ∧
      (1 < v → √(Var[T (n + 1); P]) / P[T (n + 1)] < 1) := by
  have hv := h.shape_pos
  have hlaw := h.hasLaw_interChiasma n
  have hmean : P[T (n + 1)] = 1 / 2 := by
    rw [hlaw.integral_eq, integral_id_gammaMeasure_two_mul hv]
  have hvar : Var[T (n + 1); P] = 1 / (4 * v) := by
    rw [hlaw.variance_eq, variance_id_gammaMeasure hv (by positivity)]
    field_simp
    ring
  have hcv : √(Var[T (n + 1); P]) / P[T (n + 1)] = v ^ (-(1 / 2) : ℝ) := by
    rw [hvar, hmean, Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow, Real.sqrt_div' _ (by positivity),
      Real.sqrt_mul' _ hv.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      Real.sqrt_one]
    field_simp
  refine ⟨hmean, hvar, hcv, fun hv1 ↦ ?_, fun hv1 ↦ ?_⟩
  · subst hv1
    simpa [expMeasure] using hlaw
  · rw [hcv]
    exact Real.rpow_lt_one_of_one_lt_of_neg hv1 (by norm_num)

/-- **No interference at shape one: Haldane's map function** (Haldane 1919). In the gamma renewal
model of chiasma placement with shape `v = 1`, the shape of no crossover interference (Wong,
Wenger, Hartl and Wirth 2018, legend of Fig. 1):
* the chiasmata form a Poisson process of rate `2` per Morgan;
* the crossovers on every chromatid `c` form a Poisson process of rate `1` per Morgan, the
  `1 / 2`-thinning of the chiasma process;
* the number of crossovers on `c` between the loci `x` and `x + d` Morgans from the left end is
  Poisson of mean `d`;
* the recombination fraction between these loci, the probability of an odd number of crossovers
  between them on the chromatid `G` that goes to the haploid product, is Haldane's map function
  `haldane d = (1 - e^{-2d}) / 2`. -/
theorem haldane_of_shape_one (h : IsGammaChiasmaModel 1 T C G P) :
    IsPoissonProcess (PoissonProcess.count T) 2 P ∧
      (∀ c, IsPoissonProcess (crossoverCount T C c) 1 P) ∧
      (∀ c (x d : ℝ≥0), HasLaw (fun ω ↦ crossoverCount T C c (x + d) ω -
        crossoverCount T C c x ω) (poissonMeasure d) P) ∧
      ∀ x d : ℝ≥0, P.real {ω | Odd (crossoverCount T C (G ω) (x + d) ω -
        crossoverCount T C (G ω) x ω)} = haldane d := by
  have := h.isProbabilityMeasure
  have hexp : gammaMeasure 1 (2 * 1) = expMeasure ((2 : ℝ≥0) : ℝ) := by
    norm_num [expMeasure]
  -- The distances are exponential of rate `2`, the first one too.
  have hT (i : ℕ) : HasLaw (T i) (expMeasure ((2 : ℝ≥0) : ℝ)) P := by
    cases i with
    | zero =>
      have h0 := h.hasLaw_first
      rwa [hexp, equilibriumResidualMeasure_expMeasure (by norm_num)] at h0
    | succ i => rw [← hexp]; exact h.hasLaw_interChiasma i
  have hN : IsPoissonProcess (PoissonProcess.count T) 2 P :=
    PoissonProcess.isPoissonProcess_count (by norm_num) hT h.iIndepFun_dist
  have hX (c : Fin 2 × Fin 2) : IsPoissonProcess (crossoverCount T C c) 1 P := by
    obtain ⟨-, hprob, hind, hindep, -⟩ := h.morgan_calibration 0 c
    have hmark : Measurable fun f : Fin 2 → Fin 2 ↦ decide (f c.1 = c.2) :=
      measurable_of_countable _
    have hreal (i : ℕ) : P.real {ω | involves C c i ω = true} = ((1 / 2 : ℝ≥0) : ℝ) := by
      rw [measureReal_def, hprob i]
      norm_num
    have := hN.thinning (by norm_num) (fun i ↦ hmark.comp (h.measurable_choice i)) hreal hind
      hindep
    rw [show (1 / 2 : ℝ≥0) * 2 = 1 by norm_num] at this
    exact this
  have hlaw (c : Fin 2 × Fin 2) (x d : ℝ≥0) : HasLaw (fun ω ↦ crossoverCount T C c (x + d) ω -
      crossoverCount T C c x ω) (poissonMeasure d) P := by
    have := (hX c).hasLaw_sub (le_self_add : x ≤ x + d)
    rwa [add_tsub_cancel_left, one_mul] at this
  refine ⟨hN, hX, hlaw, fun x d ↦ ?_⟩
  -- The crossovers between the two loci, as functions of the distances and chromatid choices.
  set F : Fin 2 × Fin 2 → (ℕ → ℝ) × (ℕ → Fin 2 → Fin 2) → ℕ := fun c p ↦
    crossoverCount (fun n (p : (ℕ → ℝ) × (ℕ → Fin 2 → Fin 2)) ↦ p.1 n) (fun i p ↦ p.2 i) c
      (x + d) p -
    crossoverCount (fun n (p : (ℕ → ℝ) × (ℕ → Fin 2 → Fin 2)) ↦ p.1 n) (fun i p ↦ p.2 i) c x p
    with hF
  have hFm (c : Fin 2 × Fin 2) : Measurable (F c) :=
    (measurable_of_countable fun q : ℕ × ℕ ↦ q.1 - q.2).comp
      ((measurable_crossoverCount_seq c (x + d)).prodMk (measurable_crossoverCount_seq c x))
  set Y : Ω → (ℕ → ℝ) × (ℕ → Fin 2 → Fin 2) := fun ω ↦ ((fun n ↦ T n ω), fun i ↦ C i ω) with hY
  have hYm : AEMeasurable Y P := (AEMeasurable.of_eval h.aemeasurable_dist).prodMk
    (AEMeasurable.of_eval fun i ↦ (h.measurable_choice i).aemeasurable)
  have hGm : AEMeasurable G P := h.hasLaw_product.aemeasurable
  -- On each chromatid the number of crossovers between the loci is odd with probability
  -- `haldane d`.
  have hodd (c : Fin 2 × Fin 2) : P.map Y {p | Odd (F c p)} = ENNReal.ofReal (haldane d) := by
    change P.map Y (F c ⁻¹' {k : ℕ | Odd k}) = _
    rw [Measure.map_apply_of_aemeasurable hYm (measurableSet_preimage (hFm c)
      (MeasurableSet.of_discrete : MeasurableSet {k : ℕ | Odd k}))]
    have := (hlaw c x d).measure_eq (p := fun k ↦ Odd k) MeasurableSet.of_discrete
    rw [← poissonMeasure_real_odd d, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact this
  -- The joint law of the crossovers and of the chromatid of the haploid product.
  have hS : MeasurableSet {q : ((ℕ → ℝ) × (ℕ → Fin 2 → Fin 2)) × (Fin 2 × Fin 2) |
      Odd (F q.2 q.1)} :=
    measurableSet_preimage (measurable_from_prod_countable_left fun c ↦ hFm c)
      (MeasurableSet.of_discrete : MeasurableSet {k : ℕ | Odd k})
  have hjoint := h.indepFun_product.map_prod_eq_prod_map_map hYm hGm
  have hevent : {ω | Odd (crossoverCount T C (G ω) (x + d) ω - crossoverCount T C (G ω) x ω)} =
      (fun ω ↦ (Y ω, G ω)) ⁻¹' {q | Odd (F q.2 q.1)} := rfl
  rw [measureReal_def, hevent, ← Measure.map_apply_of_aemeasurable (hYm.prodMk hGm) hS, hjoint,
    Measure.prod_apply_symm hS, h.hasLaw_product.map_eq]
  simp_rw [show ∀ c : Fin 2 × Fin 2, (fun p ↦ (p, c)) ⁻¹'
      {q : ((ℕ → ℝ) × (ℕ → Fin 2 → Fin 2)) × (Fin 2 × Fin 2) | Odd (F q.2 q.1)} =
      {p | Odd (F c p)} from fun c ↦ rfl, hodd]
  rw [lintegral_const, measure_univ, mul_one, ENNReal.toReal_ofReal
    (MathlibExt.Biology.PopulationGenetics.Linkage.haldane_nonneg d.coe_nonneg)]

end IsGammaChiasmaModel

end Domains.Biology.PopulationGenetics.GammaRenewalChiasma
