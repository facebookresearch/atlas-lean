/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Topology.Order.Cadlag

/-!
# Continuous-state branching and its stationary clan model

A subcritical continuous-state branching mechanism, its Laplace flow, and the Poisson clan
representation of the stationary immigration model. The path interface records the Laplace
laws and the finite-history Markov property of a CB process and its excursion measure; it does
not construct either law.
The model of a clan cloud is given by the Poisson Laplace functional for all nonnegative
measurable tests, not by a law for any particular genealogical statistic.

Source: Y.-T. Chen and J.-F. Delmas, *Smaller population size at the MRCA time for stationary
branching processes*, Ann. Probab. 40 (2012), 2034–2068, arXiv:1009.0814, Sections 2–4.
-/

@[expose] public section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace MathlibExt.Probability.ContinuousStateBranching

/-- The nonnegative exponential `exp(-x)`, with value zero at `x = ∞`. -/
noncomputable def expNeg (x : ℝ≥0∞) : ℝ≥0∞ := EReal.exp (-(x : EReal))

@[simp] theorem expNeg_zero : expNeg 0 = 1 := by simp [expNeg]

@[simp] theorem expNeg_top : expNeg ∞ = 0 := by simp [expNeg]

/-- `expNeg` agrees with the ordinary exponential on nonnegative real arguments. -/
theorem expNeg_ofReal {x : ℝ} (hx : 0 ≤ x) :
    expNeg (ENNReal.ofReal x) = ENNReal.ofReal (Real.exp (-x)) := by
  simp only [expNeg, EReal.coe_ennreal_ofReal, max_eq_left hx, ← EReal.coe_neg, EReal.exp_coe]

@[fun_prop]
theorem measurable_expNeg : Measurable expNeg := by
  unfold expNeg
  fun_prop

/-- A subcritical branching mechanism in Lévy–Khintchine form, with the nontriviality
assumption of Chen–Delmas. The jump-size type is the open positive half-line. -/
structure Mechanism where
  /-- The strictly positive linear coefficient. -/
  drift : ℝ≥0
  /-- The quadratic coefficient. -/
  diffusion : ℝ≥0
  /-- The Lévy measure on strictly positive jump sizes. -/
  jumps : Measure (Ioi (0 : ℝ))
  drift_pos : 0 < drift
  jumps_regular : jumps.Regular
  levy_integrable : (∫⁻ r, ENNReal.ofReal (min (r : ℝ) ((r : ℝ) ^ 2)) ∂jumps) < ∞
  nontrivial : 0 < diffusion ∨ jumps {r | (r : ℝ) < 1} = ∞

/-- The branching mechanism `ψ`, used on nonnegative Laplace arguments. -/
noncomputable def Mechanism.psi (B : Mechanism) (q : ℝ) : ℝ :=
  B.drift * q + B.diffusion * q ^ 2 +
    ∫ r, Real.exp (-q * (r : ℝ)) - 1 + q * (r : ℝ) ∂B.jumps

/-- The immigration exponent `ψ'(q) - ψ'(0)`, in its integral form for `q ≥ 0`. -/
noncomputable def Mechanism.immigration (B : Mechanism) (q : ℝ) : ℝ≥0∞ :=
  2 * (B.diffusion : ℝ≥0∞) * ENNReal.ofReal q +
    ∫⁻ r, ENNReal.ofReal ((r : ℝ) * (1 - Real.exp (-q * (r : ℝ)))) ∂B.jumps

@[fun_prop]
theorem Mechanism.measurable_immigration (B : Mechanism) : Measurable B.immigration := by
  have : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  have : IsFiniteMeasureOnCompacts B.jumps := B.jumps_regular.toIsFiniteMeasureOnCompacts
  exact (measurable_const.mul ENNReal.measurable_ofReal).add
    (Measurable.lintegral_prod_right' (f := fun p : ℝ × Ioi (0 : ℝ) =>
      ENNReal.ofReal ((p.2 : ℝ) * (1 - Real.exp (-p.1 * (p.2 : ℝ))))) (by fun_prop))

/-- Grey's strong extinction condition (A1). -/
def Mechanism.StrongExtinction (B : Mechanism) : Prop :=
  (∫⁻ v in Ioi (1 : ℝ), (ENNReal.ofReal (B.psi v))⁻¹) < ∞

/-- The logarithmic moment condition (A2) for finiteness in stationarity. -/
def Mechanism.LogMoment (B : Mechanism) : Prop :=
  (∫⁻ r in {r | (1 : ℝ) < r}, ENNReal.ofReal ((r : ℝ) * Real.log (r : ℝ)) ∂B.jumps) < ∞

/-- The right second derivative `ψ''(0+)`, which can be infinite. -/
noncomputable def Mechanism.secondMoment (B : Mechanism) : ℝ≥0∞ :=
  2 * (B.diffusion : ℝ≥0∞) + ∫⁻ r, ENNReal.ofReal ((r : ℝ) ^ 2) ∂B.jumps

/-- A measurable nonnegative solution of the branching Laplace-flow equation. -/
structure LaplaceFlow (B : Mechanism) where
  /-- `u q t`, with nonnegative argument and elapsed time. -/
  u : ℝ≥0 → ℝ≥0 → ℝ≥0
  measurable_u : Measurable (uncurry u)
  integrable_psi : ∀ q t : ℝ≥0,
    IntegrableOn (fun s : ℝ => B.psi (u q s.toNNReal : ℝ)) (Icc 0 (t : ℝ))
  equation : ∀ q t : ℝ≥0,
    (u q t : ℝ) + (∫ s in (0 : ℝ)..(t : ℝ), B.psi (u q s.toNNReal : ℝ)) = q

@[simp] theorem LaplaceFlow.u_zero_time {B : Mechanism} (U : LaplaceFlow B) (q : ℝ≥0) :
    U.u q 0 = q := by
  apply NNReal.eq
  simpa using U.equation q 0

/-- The extinction exponent `c(t) = supₙ u(n,t)` (the limit of `u(q,t)` as `q → ∞`).
The elapsed time is clamped at zero for negative inputs. -/
noncomputable def LaplaceFlow.extinction {B : Mechanism} (U : LaplaceFlow B) (t : ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, (U.u (n : ℝ≥0) t.toNNReal : ℝ≥0∞)

@[fun_prop]
theorem LaplaceFlow.measurable_extinction {B : Mechanism} (U : LaplaceFlow B) :
    Measurable U.extinction := by
  refine Measurable.iSup fun n => measurable_coe_nnreal_ennreal.comp ?_
  exact U.measurable_u.comp (measurable_const.prodMk measurable_real_toNNReal)

/-- The measurable mass evaluation used by the CB and excursion path laws. -/
structure MassPaths (Path : Type*) [MeasurableSpace Path] where
  /-- Mass at an age; before birth it is zero. -/
  mass : ℝ → Path → ℝ≥0
  measurable_mass : Measurable (uncurry mass)
  zero_before_birth : ∀ (y : Path) (s : ℝ), s < 0 → mass s y = 0
  cadlag : ∀ y, IsCadlag (fun s => mass s y)

/-- Paths positive at some strictly positive age. This excludes the zero excursion. -/
def MassPaths.nonzeroExcursions {Path : Type*} [MeasurableSpace Path] (M : MassPaths Path) :
    Set Path :=
  {y | ∃ q : ℚ, 0 < q ∧ 0 < M.mass (q : ℝ) y}

/-- The rational-age definition detects every nonzero càdlàg excursion. -/
theorem MassPaths.mem_nonzeroExcursions_iff {Path : Type*} [MeasurableSpace Path]
    (M : MassPaths Path) (y : Path) :
    y ∈ M.nonzeroExcursions ↔ ∃ t : ℝ, 0 < t ∧ 0 < M.mass t y := by
  constructor
  · rintro ⟨q, hq, hy⟩
    exact ⟨q, by exact_mod_cast hq, hy⟩
  · rintro ⟨t, ht, hp⟩
    have he : ∀ᶠ r in 𝓝[>] t, 0 < M.mass r y :=
      (tendsto_order.1 ((M.cadlag y).isRightContinuous t)).1 0 hp
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 he
    obtain ⟨q, hq, hqε⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
    refine ⟨q, by exact_mod_cast ht.trans hq, hball ⟨?_, hq⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hq)]
    exact sub_lt_iff_lt_add'.2 hqε

/-- Avoiding the zero excursion is a measurable support condition on the path law. -/
theorem MassPaths.measurableSet_nonzeroExcursions {Path : Type*} [MeasurableSpace Path]
    (M : MassPaths Path) : MeasurableSet M.nonzeroExcursions := by
  have h : M.nonzeroExcursions = ⋃ q : ℚ, {y | 0 < q ∧ 0 < M.mass (q : ℝ) y} := by
    ext y
    simp [MassPaths.nonzeroExcursions]
  rw [h]
  exact MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter
    (measurableSet_lt measurable_const (M.measurable_mass.comp measurable_prodMk_left))

/-- A kernel of CB path laws `Pₓ` and its canonical excursion measure `N`. The Markov
identities specify the law of one future coordinate given any finite history ending at `s`.
For `N` this is stated on paths alive at `s`; the future of an extinct path is zero. -/
structure PathLaws {B : Mechanism} (U : LaplaceFlow B) (Path : Type*) [MeasurableSpace Path]
    extends MassPaths Path where
  /-- The law of a CB path given its starting mass. -/
  law : Kernel ℝ≥0 Path
  law_markov : IsMarkovKernel law
  /-- The canonical excursion measure. -/
  excursion : Measure Path
  excursion_sigmaFinite : SigmaFinite excursion
  starts_at : ∀ x, ∀ᵐ y ∂law x, mass 0 y = x
  excursion_starts_at_zero : ∀ᵐ y ∂excursion, mass 0 y = 0
  /-- The canonical measure charges excursions away from the zero path, not the zero path. -/
  excursion_nonzero : ∀ᵐ y ∂excursion, y ∈ toMassPaths.nonzeroExcursions
  laplace_law : ∀ (x q t : ℝ≥0),
    (∫⁻ y, expNeg ((q : ℝ≥0∞) * (mass t y : ℝ≥0∞)) ∂law x) =
      expNeg ((x : ℝ≥0∞) * (U.u q t : ℝ≥0∞))
  laplace_excursion : ∀ (q : ℝ≥0) (t : Ioi (0 : ℝ)),
    (∫⁻ y, 1 - expNeg ((q : ℝ≥0∞) * (mass t y : ℝ≥0∞)) ∂excursion) =
      (U.u q (t : ℝ).toNNReal : ℝ≥0∞)
  markov_law : ∀ (x s t : ℝ≥0) (n : ℕ) (r : Fin n → ℝ≥0), (∀ i, r i ≤ s) →
    (law x).map (fun y => (((fun i => mass (r i) y), mass s y), mass ((s : ℝ) + t) y)) =
      ((law x).map (fun y => ((fun i => mass (r i) y), mass s y))).compProd
        ((law.map (mass t)).prodMkLeft (Fin n → ℝ≥0))
  markov_excursion : ∀ (s : Ioi (0 : ℝ)) (t : ℝ≥0) (n : ℕ) (r : Fin n → ℝ≥0),
    (∀ i, (r i : ℝ) ≤ s) →
    let alive := excursion.restrict {y | 0 < mass (s : ℝ) y}
    alive.map (fun y => (((fun i => mass (r i) y), mass (s : ℝ) y), mass ((s : ℝ) + t) y)) =
      (alive.map (fun y => ((fun i => mass (r i) y), mass (s : ℝ) y))).compProd
        ((law.map (mass t)).prodMkLeft (Fin n → ℝ≥0))
  law_absorbed_at_zero : ∀ x, ∀ᵐ y ∂law x,
    ∀ (s t : ℝ), 0 ≤ s → s ≤ t → mass s y = 0 → mass t y = 0
  excursion_absorbed_at_zero : ∀ᵐ y ∂excursion,
    ∀ (s t : ℝ), 0 < s → s ≤ t → mass s y = 0 → mass t y = 0

/-- The clan path intensity `2β N + ∫ r π(dr) Pᵣ`, before adjoining Lebesgue birth times. -/
noncomputable def PathLaws.clanIntensity {B : Mechanism} {U : LaplaceFlow B}
    {Path : Type*} [MeasurableSpace Path] (C : PathLaws U Path) : Measure Path :=
  (2 * (B.diffusion : ℝ≥0∞)) • C.excursion +
    (C.law.comap (fun r : Ioi (0 : ℝ) => (r : ℝ).toNNReal)
    (measurable_real_toNNReal.comp measurable_subtype_coe)) ∘ₘ
      (B.jumps.withDensity (fun r => ENNReal.ofReal (r : ℝ)))

/-- The clan path intensity is s-finite, so its product with time admits Tonelli's theorem. -/
instance PathLaws.sFinite_clanIntensity {B : Mechanism} {U : LaplaceFlow B}
    {Path : Type*} [MeasurableSpace Path] (C : PathLaws U Path) : SFinite C.clanIntensity := by
  have : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  have : IsFiniteMeasureOnCompacts B.jumps := B.jumps_regular.toIsFiniteMeasureOnCompacts
  have : SigmaFinite C.excursion := C.excursion_sigmaFinite
  have : IsMarkovKernel C.law := C.law_markov
  unfold PathLaws.clanIntensity
  have h : (2 * (B.diffusion : ℝ≥0∞)) = ((2 * B.diffusion : ℝ≥0) : ℝ≥0∞) := by simp
  rw [h]
  infer_instance

/-- A countably enumerated Poisson cloud of CB clans, with intensity `dt × clanIntensity`.
Only the enumeration, the measurable marks and the defining Poisson law are specified. -/
structure ClanCloud {B : Mechanism} {U : LaplaceFlow B} {Path Ω : Type*}
    [MeasurableSpace Path] [MeasurableSpace Ω] (C : PathLaws U Path) (P : Measure Ω) where
  /-- Birth times of the clans. -/
  birth : ℕ → Ω → ℝ
  /-- The mass paths marking the birth times. -/
  mark : ℕ → Ω → Path
  measurable_birth : ∀ i, Measurable (birth i)
  measurable_mark : ∀ i, Measurable (mark i)
  poisson : ∀ f : ℝ × Path → ℝ≥0∞, Measurable f →
    (∫⁻ ω, expNeg (∑' i, f (birth i ω, mark i ω)) ∂P) =
      expNeg (∫⁻ p, 1 - expNeg (f p) ∂volume.prod C.clanIntensity)

/-- The probability of no clan in a measurable region is the negative exponential of its
intensity. This also holds for a region of infinite intensity, with probability zero. -/
theorem ClanCloud.void_probability {B : Mechanism} {U : LaplaceFlow B} {Path Ω : Type*}
    [MeasurableSpace Path] [MeasurableSpace Ω] {C : PathLaws U Path} {P : Measure Ω}
    (cloud : ClanCloud C P) {S : Set (ℝ × Path)} (hS : MeasurableSet S) :
    P {ω | ∀ i, (cloud.birth i ω, cloud.mark i ω) ∉ S} =
      expNeg ((volume.prod C.clanIntensity) S) := by
  classical
  let f : ℝ × Path → ℝ≥0∞ := S.indicator (fun _ => ∞)
  have hf : Measurable f := measurable_const.indicator hS
  have hP : MeasurableSet {ω | ∀ i, (cloud.birth i ω, cloud.mark i ω) ∉ S} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    change MeasurableSet (((fun ω => (cloud.birth i ω, cloud.mark i ω)) ⁻¹' S)ᶜ)
    exact (((cloud.measurable_birth i).prodMk (cloud.measurable_mark i)) hS).compl
  have hLeft (ω : Ω) : expNeg (∑' i, f (cloud.birth i ω, cloud.mark i ω)) =
      ({ω | ∀ i, (cloud.birth i ω, cloud.mark i ω) ∉ S} : Set Ω).indicator 1 ω := by
    by_cases h : ∀ i, (cloud.birth i ω, cloud.mark i ω) ∉ S
    · have hz (i : ℕ) : f (cloud.birth i ω, cloud.mark i ω) = 0 :=
        indicator_of_notMem (h i) _
      simp [hz, h, Set.indicator_of_mem]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      have htop : (∑' j, f (cloud.birth j ω, cloud.mark j ω)) = ∞ := by
        apply top_unique
        calc
          ∞ = f (cloud.birth i ω, cloud.mark i ω) := by
            simp [f, indicator_of_mem (not_not.mp hi)]
          _ ≤ ∑' j, f (cloud.birth j ω, cloud.mark j ω) :=
            le_tsum (fun j => f (cloud.birth j ω, cloud.mark j ω)) i
      rw [htop, expNeg_top]
      exact (indicator_of_notMem (s := {ω | ∀ j, (cloud.birth j ω, cloud.mark j ω) ∉ S}) h _).symm
  have hRight (p : ℝ × Path) : 1 - expNeg (f p) = S.indicator 1 p := by
    by_cases hp : p ∈ S <;> simp [f, indicator, hp]
  simpa only [hLeft, hRight, lintegral_indicator_one hP, lintegral_indicator_one hS]
    using cloud.poisson f hf

/-- Total mass at time `t` in an enumerated clan cloud. -/
noncomputable def populationMass {Ω Path : Type*} [MeasurableSpace Path]
    (M : MassPaths Path) (birth : ℕ → Ω → ℝ) (mark : ℕ → Ω → Path) (t : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑' i, (M.mass (t - birth i ω) (mark i ω) : ℝ≥0∞)

/-- The supremum of the ages of clans alive at time zero (zero for an empty cloud,
and infinite if those ages are unbounded). -/
noncomputable def oldestAge {Ω Path : Type*} [MeasurableSpace Path]
    (M : MassPaths Path) (birth : ℕ → Ω → ℝ) (mark : ℕ → Ω → Path) (ω : Ω) : ℝ≥0∞ :=
  ⨆ i : ℕ, if 0 < M.mass (-birth i ω) (mark i ω) then ENNReal.ofReal (-birth i ω) else 0

/-- At a backward time `a`, the mass of clans born strictly before `-a`. At the oldest living
clan's birth time this is Chen–Delmas's pre-MRCA mass: it excludes the arriving clan. -/
noncomputable def olderMass {Ω Path : Type*} [MeasurableSpace Path]
    (M : MassPaths Path) (birth : ℕ → Ω → ℝ) (mark : ℕ → Ω → Path) (a : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑' i, if birth i ω < -a then (M.mass (-a - birth i ω) (mark i ω) : ℝ≥0∞) else 0

/-- Present mass contributed by clans born at the backward time `a`. -/
noncomputable def sameAgeMass {Ω Path : Type*} [MeasurableSpace Path]
    (M : MassPaths Path) (birth : ℕ → Ω → ℝ) (mark : ℕ → Ω → Path) (a : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑' i, if birth i ω = -a then (M.mass (-birth i ω) (mark i ω) : ℝ≥0∞) else 0

/-- Present mass contributed by clans younger than the backward time `a`. Clans born in
 the future have zero present mass by `MassPaths.zero_before_birth`. -/
noncomputable def youngerMass {Ω Path : Type*} [MeasurableSpace Path]
    (M : MassPaths Path) (birth : ℕ → Ω → ℝ) (mark : ℕ → Ω → Path) (a : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑' i, if -a < birth i ω then (M.mass (-birth i ω) (mark i ω) : ℝ≥0∞) else 0

section Observables

variable {Ω Path : Type*} [MeasurableSpace Ω] [MeasurableSpace Path]
  (M : MassPaths Path) (birth : ℕ → Ω → ℝ) (mark : ℕ → Ω → Path)
  (hb : ∀ i, Measurable (birth i)) (hm : ∀ i, Measurable (mark i))

include hb hm

private theorem measurable_massAt (a : Ω → ℝ) (ha : Measurable a) (i : ℕ) :
    Measurable (fun ω => (M.mass (a ω - birth i ω) (mark i ω) : ℝ≥0∞)) :=
  measurable_coe_nnreal_ennreal.comp (M.measurable_mass.comp ((ha.sub (hb i)).prodMk (hm i)))

/-- The total mass at a measurable time is measurable. -/
theorem measurable_populationMass (t : Ω → ℝ) (ht : Measurable t) :
    Measurable (fun ω => populationMass M birth mark (t ω) ω) :=
  Measurable.tsum (measurable_massAt M birth mark hb hm t ht)

/-- The oldest age is a measurable extended-valued random variable. -/
theorem measurable_oldestAge : Measurable (oldestAge M birth mark) := by
  refine Measurable.iSup fun i => ?_
  have hAlive : Measurable (fun ω => M.mass (-birth i ω) (mark i ω)) :=
    M.measurable_mass.comp ((hb i).neg.prodMk (hm i))
  exact (ENNReal.measurable_ofReal.comp (hb i).neg).ite
    (measurableSet_lt measurable_const hAlive) measurable_const

/-- Mass of older clans at a measurable backward time is measurable. -/
theorem measurable_olderMass (a : Ω → ℝ) (ha : Measurable a) :
    Measurable (fun ω => olderMass M birth mark (a ω) ω) :=
  Measurable.tsum fun i => (measurable_massAt M birth mark hb hm _ ha.neg i).ite
    (measurableSet_lt (hb i) ha.neg) measurable_const

/-- Mass with the given measurable age is measurable. -/
theorem measurable_sameAgeMass (a : Ω → ℝ) (ha : Measurable a) :
    Measurable (fun ω => sameAgeMass M birth mark (a ω) ω) := by
  refine Measurable.tsum fun i => ?_
  have hY : Measurable (fun ω => (M.mass (-birth i ω) (mark i ω) : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp (M.measurable_mass.comp ((hb i).neg.prodMk (hm i)))
  exact hY.ite (measurableSet_eq_fun (hb i) ha.neg) measurable_const

/-- Present mass of the younger clans at a measurable backward time is measurable. -/
theorem measurable_youngerMass (a : Ω → ℝ) (ha : Measurable a) :
    Measurable (fun ω => youngerMass M birth mark (a ω) ω) := by
  refine Measurable.tsum fun i => ?_
  have hY : Measurable (fun ω => (M.mass (-birth i ω) (mark i ω) : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp (M.measurable_mass.comp ((hb i).neg.prodMk (hm i)))
  exact hY.ite (measurableSet_lt ha.neg (hb i)) measurable_const

end Observables

end MathlibExt.Probability.ContinuousStateBranching
