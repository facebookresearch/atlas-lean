/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MarkovChainConstruction
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Process.HittingTime

/-!
# Green's function ratios for a killed Markov chain

If the killed-chain conditional law of the second coordinate given the retained
coordinate `z` is `π z` at every time of positive mass, for almost every `z` with
respect to `retainedOccupation`, then at every such `z` with positive, finite
occupation mass, a transition `(z, y) → (z, ybar)` with `π z {ybar}` positive has
`stoppedGreen` ratio at `(z, y)` and `(z, ybar)` equal to `π z {y} / π z {ybar}`.

## Main definitions

* `stoppedGreen`: expected number of visits to a set up to and including the stopping time.
* `killedCoordinateEvent`: the event that time `n` is retained and the coordinate equals `z`.
* `retainedOccupation`: occupation measure of the retained coordinate.

## Main results

* `greenRatio_eq_conditionalSamplingRatio`: Green's function ratios as conditional
  sampling ratios.

## Source

J. Koskela, D. Spanò and P. A. Jenkins, "Inference and rare event simulation for
stopped Markov processes via reverse-time sequential Monte Carlo", arXiv:1603.02834 (2016),
Sections 2–3, Proposition 1 and its proof, https://doi.org/10.48550/arXiv.1603.02834;
Statistics and Computing 28 (2018), 131–144, https://doi.org/10.1007/s11222-017-9722-1.
-/

@[expose] public section

namespace WantedExt.Biology.GreensFunctionRatiosWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open Classical in
/-- Expected number of visits to `A` up to and including `τ_T = inf {n > 0 : X_n ∈ T}`,
the first hit of `T` at a positive time. Time `0` always contributes when `X_0 ∈ A`.
If `T` is never hit at a positive time, all times contribute. -/
noncomputable def stoppedGreen {S : Type*} [MeasurableSpace S]
    (ρ : Measure (ℕ → S)) (T A : Set S) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' n : ℕ,
    if (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω ∧ ω n ∈ A
    then (1 : ℝ≥0∞) else 0 ∂ρ

/-- The event `n ≤ τ_T` and `Z_n = z`, with `τ_T = inf {m > 0 : X_m ∈ T}`.
The first positive-time hit is included, and time `0` is always retained. -/
def killedCoordinateEvent {Z Y : Type*} (T : Set (Z × Y)) (n : ℕ) (z : Z) :
    Set (ℕ → Z × Y) :=
  {ω | (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω ∧ (ω n).1 = z}

/-- The occupation measure of retained coordinates, counting times from `0` up to and
including `τ_T = inf {n > 0 : X_n ∈ T}`. If there is no positive-time hit, all times count.
This specifies the measure used for almost every retained coordinate. -/
noncomputable def retainedOccupation {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    (ρ : Measure (ℕ → Z × Y)) (T : Set (Z × Y)) : Measure Z :=
  Measure.sum (fun n : ℕ =>
    (ρ.restrict {ω | (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω}).map
      (fun ω => (ω n).1))

open Classical in
/-- The set of paths retained at time `n` is measurable: time `n` is retained exactly when
no positive time before `n` hits `T`, a countable intersection of non-hitting events. -/
private theorem measurableSet_retainedSet {Z Y : Type*} [MeasurableSpace Z]
    [MeasurableSpace Y] (T : Set (Z × Y)) (hT : MeasurableSet T) (n : ℕ) :
    MeasurableSet {ω : ℕ → Z × Y |
      (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω} := by
  have hSeq : {ω : ℕ → Z × Y |
        (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω}
      = ⋂ m, ⋂ (_ : 1 ≤ m ∧ m < n), {ω : ℕ → Z × Y | ω m ∉ T} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h m hm hmem
      obtain ⟨hm1, hmn⟩ := hm
      have hle : hittingAfter (fun n ω => ω n) T 1 ω ≤ (↑m : WithTop ℕ) :=
        hittingAfter_le_iff.mpr ⟨m, Set.mem_Icc.mpr ⟨hm1, le_rfl⟩, hmem⟩
      have hmn' : (↑m : WithTop ℕ) < (↑n : WithTop ℕ) := WithTop.coe_lt_coe.mpr hmn
      have hlt : (↑n : WithTop ℕ) < (↑n : WithTop ℕ) :=
        lt_of_le_of_lt (le_trans h hle) hmn'
      exact lt_irrefl _ hlt
    · intro h
      by_contra hcon
      have hlt : hittingAfter (fun n ω => ω n) T 1 ω < (↑n : WithTop ℕ) :=
        not_le.mp hcon
      have hne : hittingAfter (fun n ω => ω n) T 1 ω ≠ ⊤ :=
        lt_top_iff_ne_top.mp (lt_of_lt_of_le hlt le_top)
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
      have hkn : k < n := WithTop.coe_lt_coe.mp (by rw [hk]; exact hlt)
      have hle : hittingAfter (fun n ω => ω n) T 1 ω ≤ (↑k : WithTop ℕ) :=
        le_of_eq hk.symm
      obtain ⟨j, hj, hmem⟩ := hittingAfter_le_iff.mp hle
      obtain ⟨hj1, hjk⟩ := Set.mem_Icc.mp hj
      exact h j ⟨hj1, lt_of_le_of_lt hjk hkn⟩ hmem
  rw [hSeq]
  exact MeasurableSet.biInter (Set.to_countable _) fun m _ =>
    hT.compl.preimage (measurable_pi_apply m)

open Classical in
/-- The stopped Green's function of a singleton is the sum over time of the retained
visit masses, by linearity of the integral for nonnegative functions. -/
private theorem stoppedGreen_eq_tsum {Z Y : Type*} [MeasurableSpace Z]
    [MeasurableSpace Y] [MeasurableSingletonClass Z] [MeasurableSingletonClass Y]
    (ρ : Measure (ℕ → Z × Y)) (T : Set (Z × Y)) (hT : MeasurableSet T) (p : Z × Y) :
    stoppedGreen ρ T {p} = ∑' n : ℕ, ρ {ω : ℕ → Z × Y |
      (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω ∧ ω n = p} := by
  have hmeas : ∀ n : ℕ, MeasurableSet {ω : ℕ → Z × Y |
      (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω ∧
        ω n ∈ ({p} : Set (Z × Y))} := by
    intro n
    have hEq : {ω : ℕ → Z × Y |
          (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω ∧
            ω n ∈ ({p} : Set (Z × Y))}
        = {ω : ℕ → Z × Y |
            (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω} ∩
          (fun ω : ℕ → Z × Y => ω n) ⁻¹' {p} := rfl
    rw [hEq]
    exact (measurableSet_retainedSet T hT n).inter
      ((measurableSet_singleton p).preimage (measurable_pi_apply n))
  have hInt : ∀ (A : Set (Z × Y)) (n : ℕ),
      (fun ω : ℕ → Z × Y => if (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω
        ∧ ω n ∈ A then (1 : ℝ≥0∞) else 0)
      = {ω : ℕ → Z × Y | (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω ∧
          ω n ∈ A}.indicator 1 := by
    intro A n
    ext ω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have hBridge : ∀ n : ℕ, {ω : ℕ → Z × Y |
        (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω ∧
          ω n ∈ ({p} : Set (Z × Y))}
      = {ω : ℕ → Z × Y | (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω ∧
          ω n = p} := by
    intro n
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  have hEq : ∀ A : Set (Z × Y), (fun ω : ℕ → Z × Y => ∑' n : ℕ,
        (if (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω ∧ ω n ∈ A
          then (1 : ℝ≥0∞) else 0))
      = fun ω => ∑' n : ℕ, ({ω : ℕ → Z × Y |
          (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω ∧ ω n ∈ A} :
          Set (ℕ → Z × Y)).indicator 1 ω := by
    intro A
    ext ω
    exact tsum_congr fun n => congrFun (hInt A n) ω
  unfold stoppedGreen
  rw [hEq {p}]
  have hAE : ∀ n : ℕ, AEMeasurable (fun ω : ℕ → Z × Y => ({ω : ℕ → Z × Y |
      (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω ∧
        ω n ∈ ({p} : Set (Z × Y))} : Set (ℕ → Z × Y)).indicator
        (1 : (ℕ → Z × Y) → ℝ≥0∞) ω) ρ := by
    intro n
    have h1m : Measurable (1 : (ℕ → Z × Y) → ℝ≥0∞) := measurable_one
    exact (h1m.indicator (hmeas n)).aemeasurable
  refine (lintegral_tsum hAE).trans ?_
  exact tsum_congr fun n =>
    (lintegral_indicator_one (hmeas n)).trans (by rw [hBridge n])

open Classical in
/-- The retained-coordinate occupation mass of a singleton is the sum over time of the
killed-coordinate event masses. -/
private theorem retainedOccupation_singleton {Z Y : Type*} [MeasurableSpace Z]
    [MeasurableSpace Y] [MeasurableSingletonClass Z]
    (ρ : Measure (ℕ → Z × Y)) (T : Set (Z × Y)) (z : Z) :
    retainedOccupation ρ T {z} = ∑' n : ℕ, ρ (killedCoordinateEvent T n z) := by
  have hPerN : ∀ n : ℕ, ((ρ.restrict {ω | (n : WithTop ℕ) ≤
        hittingAfter (fun n ω => ω n) T 1 ω}).map
        (fun ω : ℕ → Z × Y => (ω n).1)) {z}
      = ρ (killedCoordinateEvent T n z) := by
    intro n
    have hf : Measurable (fun ω : ℕ → Z × Y => (ω n).1) :=
      measurable_fst.comp (measurable_pi_apply n)
    have hz : MeasurableSet ({z} : Set Z) := measurableSet_singleton z
    have hpre : MeasurableSet ((fun ω : ℕ → Z × Y => (ω n).1) ⁻¹' {z}) :=
      hz.preimage hf
    have hEq : (fun ω : ℕ → Z × Y => (ω n).1) ⁻¹' {z} ∩
          {ω | (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω}
        = killedCoordinateEvent T n z := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, killedCoordinateEvent]
      tauto
    rw [Measure.map_apply hf hz, Measure.restrict_apply hpre, hEq]
  unfold retainedOccupation
  exact (Measure.sum_apply _ (measurableSet_singleton z)).trans (tsum_congr hPerN)

open Classical in
/-- At a time with positive killed-coordinate mass, the retained visit mass to `(z, y)`
factors as the killed-coordinate mass times the conditional sampling mass, by the
hypothesis identifying the conditional law of the second coordinate. -/
private theorem jointMeasure_eq {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    [MeasurableSingletonClass Y]
    (ρ : Measure (ℕ → Z × Y)) [IsFiniteMeasure ρ]
    (T : Set (Z × Y)) (π : Kernel Z Y) (n : ℕ) (z : Z) (y : Y)
    (hpos : 0 < ρ (killedCoordinateEvent T n z))
    (hmap : (cond ρ (killedCoordinateEvent T n z)).map (fun ω => (ω n).2) = π z) :
    ρ {ω : ℕ → Z × Y | (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω ∧
      ω n = (z, y)}
      = ρ (killedCoordinateEvent T n z) * π z {y} := by
  have hf : Measurable (fun ω : ℕ → Z × Y => (ω n).2) :=
    measurable_snd.comp (measurable_pi_apply n)
  have hy : MeasurableSet ({y} : Set Y) := measurableSet_singleton y
  have hF : MeasurableSet ((fun ω : ℕ → Z × Y => (ω n).2) ⁻¹' {y}) := hy.preimage hf
  have hE0 : ρ (killedCoordinateEvent T n z) ≠ 0 := ne_of_gt hpos
  have hEtop : ρ (killedCoordinateEvent T n z) ≠ ⊤ := measure_ne_top _ _
  have hπ : π z {y} = (ρ (killedCoordinateEvent T n z))⁻¹ *
      ρ (killedCoordinateEvent T n z ∩ (fun ω : ℕ → Z × Y => (ω n).2) ⁻¹' {y}) := by
    have h1 : π z {y} =
        ((cond ρ (killedCoordinateEvent T n z)).map (fun ω => (ω n).2)) {y} := by
      rw [hmap]
    rw [h1, Measure.map_apply hf hy]
    exact cond_apply' hF ρ
  have hJoint : {ω : ℕ → Z × Y |
        (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω ∧ ω n = (z, y)}
      = killedCoordinateEvent T n z ∩
        (fun ω : ℕ → Z × Y => (ω n).2) ⁻¹' {y} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, killedCoordinateEvent]
    constructor
    · rintro ⟨hle, hxy⟩
      exact ⟨⟨hle, congrArg Prod.fst hxy⟩, congrArg Prod.snd hxy⟩
    · rintro ⟨⟨hle, h1⟩, h2⟩
      exact ⟨hle, Prod.ext h1 h2⟩
  rw [hJoint, hπ, ← mul_assoc, ENNReal.mul_inv_cancel hE0 hEtop, one_mul]

open Classical in
/-- Green's function ratios for a general probability path measure satisfying the
conditional sampling hypothesis: each stopped Green's function singleton mass factors as
the retained-coordinate occupation mass times the conditional sampling mass, so their
ratio at positive finite occupation mass equals the conditional sampling ratio. -/
private theorem greenRatio_aux {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    [MeasurableSingletonClass Z] [MeasurableSingletonClass Y]
    (ρ : Measure (ℕ → Z × Y)) [IsProbabilityMeasure ρ]
    (T : Set (Z × Y)) (hT : MeasurableSet T)
    (π : Kernel Z Y)
    (hcsd : ∀ᵐ z ∂retainedOccupation ρ T, ∀ n : ℕ,
      0 < ρ (killedCoordinateEvent T n z) →
        (cond ρ (killedCoordinateEvent T n z)).map (fun ω => (ω n).2) = π z) :
    ∀ᵐ z ∂retainedOccupation ρ T, ∀ (y ybar : Y)
      (_ : 0 < retainedOccupation ρ T {z})
      (_ : retainedOccupation ρ T {z} < ⊤),
        (stoppedGreen ρ T {(z, y)}).toReal / (stoppedGreen ρ T {(z, ybar)}).toReal =
          (π z {y}).toReal / (π z {ybar}).toReal := by
  filter_upwards [hcsd] with z hz_cond
  intro y ybar hz hfinite
  have hGreen : ∀ w : Y, stoppedGreen ρ T {(z, w)}
      = retainedOccupation ρ T {z} * π z {w} := by
    intro w
    have h1 : stoppedGreen ρ T {(z, w)} = ∑' n : ℕ, ρ {ω : ℕ → Z × Y |
        (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω ∧ ω n = (z, w)} :=
      stoppedGreen_eq_tsum ρ T hT (z, w)
    have h2 : ∀ n : ℕ, ρ {ω : ℕ → Z × Y |
          (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω ∧ ω n = (z, w)}
        = ρ (killedCoordinateEvent T n z) * π z {w} := by
      intro n
      by_cases hn : 0 < ρ (killedCoordinateEvent T n z)
      · exact jointMeasure_eq ρ T π n z w hn (hz_cond n hn)
      · have hn' : ρ (killedCoordinateEvent T n z) ≤ 0 := not_lt.mp hn
        have hn0 : ρ (killedCoordinateEvent T n z) = 0 := le_antisymm hn' zero_le
        have hsub : {ω : ℕ → Z × Y |
              (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω ∧ ω n = (z, w)}
            ⊆ killedCoordinateEvent T n z := by
          intro ω hω
          obtain ⟨hle, hxy⟩ := hω
          exact ⟨hle, congrArg Prod.fst hxy⟩
        have hJ0 : ρ {ω : ℕ → Z × Y |
            (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω ∧
              ω n = (z, w)} = 0 := measure_mono_null hsub hn0
        rw [hJ0, hn0, zero_mul]
    have h3 : retainedOccupation ρ T {z}
        = ∑' n : ℕ, ρ (killedCoordinateEvent T n z) :=
      retainedOccupation_singleton ρ T z
    calc stoppedGreen ρ T {(z, w)}
        = ∑' n : ℕ, ρ {ω : ℕ → Z × Y |
            (n : WithTop ℕ) ≤ hittingAfter (fun n ω => ω n) T 1 ω ∧
              ω n = (z, w)} := h1
      _ = ∑' n : ℕ, (ρ (killedCoordinateEvent T n z) * π z {w}) := tsum_congr h2
      _ = (∑' n : ℕ, ρ (killedCoordinateEvent T n z)) * π z {w} :=
        ENNReal.tsum_mul_right
      _ = retainedOccupation ρ T {z} * π z {w} := by rw [← h3]
  have ha : (retainedOccupation ρ T {z}).toReal ≠ 0 :=
    (ENNReal.toReal_pos hz.ne' hfinite.ne).ne'
  rw [hGreen y, hGreen ybar, ENNReal.toReal_mul, ENNReal.toReal_mul]
  exact mul_div_mul_left _ _ ha

set_option linter.unusedVariables false in
open Classical in
/-- **Green's function ratios as conditional sampling ratios.** Under the canonical law
of the Markov chain with initial distribution `μ` and transition kernel `P`, let
`τ_T = inf {n > 0 : X_n ∈ T}`, as in the source's Section 2. The stopped occupation counts
time `0` and the first positive-time hit inclusively, even when `X_0 ∈ T`.
Suppose the conditional law of `Y_n` given `Z_n = z` and `n ≤ τ_T` is the same probability law
`π z` at every time with positive conditioning probability, for almost every `z` with respect
to the retained-coordinate occupation measure. Then a transition `(z, y) → (z, ybar)`
has Green's function ratio equal to `π z {y} / π z {ybar}`.

This is the singleton-mass formulation on measurable spaces with measurable singletons.
The target is measurable. The retained-coordinate occupation mass is required to be
positive and finite, and `π z {ybar}` is positive, so both ratios have finite, nonzero
denominators. Green's functions are nonnegative expectations; `toReal` converts these
finite masses to real numbers.

Source: J. Koskela, D. Spanò and P. A. Jenkins, "Inference and rare event simulation for
stopped Markov processes via reverse-time sequential Monte Carlo", arXiv:1603.02834 (2016),
Sections 2–3, Proposition 1 and its proof, https://doi.org/10.48550/arXiv.1603.02834;
Statistics and Computing 28 (2018), 131–144, https://doi.org/10.1007/s11222-017-9722-1.
The hypothesis uses the killed-chain conditional law appearing in the proof, correcting
the printed proposition's unstopped-chain hypothesis. -/
public theorem greenRatio_eq_conditionalSamplingRatio
    {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    [MeasurableSingletonClass Z] [MeasurableSingletonClass Y]
    (P : Kernel (Z × Y) (Z × Y)) [IsMarkovKernel P]
    (μ : Measure (Z × Y)) [IsProbabilityMeasure μ]
    (T : Set (Z × Y)) (hT : MeasurableSet T)
    (π : Kernel Z Y) [IsMarkovKernel π]
    (hcsd :
      let ρ := MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure P μ
      ∀ᵐ z ∂retainedOccupation ρ T, ∀ n : ℕ,
        0 < ρ (killedCoordinateEvent T n z) →
          (cond ρ (killedCoordinateEvent T n z)).map (fun ω => (ω n).2) = π z) :
    let ρ := MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure P μ
    ∀ᵐ z ∂retainedOccupation ρ T, ∀ (y ybar : Y)
      (hstep : 0 < P (z, y) {(z, ybar)})
      (hz : 0 < retainedOccupation ρ T {z})
      (hfinite : retainedOccupation ρ T {z} < ⊤)
      (hdenom : 0 < π z {ybar}),
        (stoppedGreen ρ T {(z, y)}).toReal / (stoppedGreen ρ T {(z, ybar)}).toReal =
          (π z {y}).toReal / (π z {ybar}).toReal := by
  exact Filter.Eventually.mono
    (greenRatio_aux
      (MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure P μ) T hT π hcsd)
    (fun z hz y ybar _ hzz hfinite _ => hz y ybar hzz hfinite)

end WantedExt.Biology.GreensFunctionRatiosWanted
