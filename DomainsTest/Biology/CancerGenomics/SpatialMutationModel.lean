/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SpatialMutationModel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Tests for the spatial mutation model

Concrete positive and negative examples for every definition of
`Domains.Biology.CancerGenomics.SpatialMutationModel`: torus geometry on the circle of length
`1`, a single type-`1` mutation event in dimensions `1` and `0`, the zero mutation process (the
only Poisson process with an explicit law here) against a Dirac process, the asymptotic
relations on `1`, `N` and `N³`, and closed values of the time scales, thresholds and limit laws.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open Domains.Biology.CancerGenomics.SpatialMutationModel

namespace DomainsTest.Biology.CancerGenomics.SpatialMutationModel

/-! ### Torus geometry -/

example : SpaceTime 1 = ((Fin 1 → ℝ) × ℝ) := rfl

example : (0 : Fin 1 → ℝ) ∈ cube 1 1 := fun _ _ => ⟨le_rfl, one_pos⟩

example : (fun _ => 1 : Fin 1 → ℝ) ∉ cube 1 1 := fun h => by
  have := (h 0 (mem_univ _)).2
  norm_num at this

theorem norm_half : ‖(((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))‖ = 1 / 2 := by
  rw [AddCircle.norm_half_period_eq]
  norm_num

theorem torusDist_half : torusDist 1 (fun _ => 1 / 2 : Fin 1 → ℝ) 0 = 1 / 2 := by
  rw [torusDist_eq]
  simp only [Fin.sum_univ_one, Pi.zero_apply, sub_zero, norm_half]
  rw [Real.sqrt_sq (by norm_num)]

example : torusDist 1 (0 : Fin 1 → ℝ) (fun _ => 1 / 2) = 1 / 2 := by
  rw [torusDist, dist_comm]
  exact torusDist_half

theorem torusDist_wrap : torusDist 1 (0 : Fin 1 → ℝ) (fun _ => 1) = 0 := by
  rw [torusDist_eq]
  simp [AddCircle.coe_period]

/- Opposite faces of the cube are identified: the torus distance is `0`, not `1`. -/
example : torusDist 1 (0 : Fin 1 → ℝ) (fun _ => 1) = 0 := torusDist_wrap

example : torusDist 1 (0 : Fin 1 → ℝ) (fun _ => 1) ≠ 1 := by
  rw [torusDist_wrap]
  norm_num

/-! ### Mutant regions with one type-`1` event at `(0, 1)` -/

def ev : ℕ → Set (SpaceTime 1) := fun i => if i = 1 then {((0 : Fin 1 → ℝ), (1 : ℝ))}
  else ∅

example : typeAtLeast 1 1 ev 0 5 = cube 1 1 := rfl

example : (0 : Fin 1 → ℝ) ∈ typeAtLeast 1 1 ev 1 1 :=
  ⟨fun _ _ => ⟨le_rfl, one_pos⟩, ((0 : Fin 1 → ℝ), (1 : ℝ)), by simp [ev], le_rfl,
    fun _ _ => ⟨le_rfl, one_pos⟩, by simp [torusDist]⟩

example : (fun _ => 1 / 2 : Fin 1 → ℝ) ∈ typeAtLeast 1 1 ev 1 2 :=
  ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, ((0 : Fin 1 → ℝ), (1 : ℝ)), by simp [ev],
    by norm_num, fun _ _ => ⟨le_rfl, one_pos⟩, by rw [torusDist_half]; norm_num⟩

example : (fun _ => 1 / 2 : Fin 1 → ℝ) ∉ typeAtLeast 1 1 ev 1 1 := by
  rintro ⟨-, p, hp, -, -, hd⟩
  simp only [ev, ite_true, mem_singleton_iff] at hp
  subst hp
  rw [torusDist_half] at hd
  norm_num at hd

example (t : ℝ) : typeAtLeast 1 1 ev 2 t = ∅ := by
  ext x
  simp [typeAtLeast, ev]

/-! ### First times and sites in dimension `0` -/

def ev0 : ℕ → Set (SpaceTime 0) := fun i => if i = 1 then {((0 : Fin 0 → ℝ), (1 : ℝ))}
  else ∅

theorem mem_cube0 (L : ℝ) (x : Fin 0 → ℝ) : x ∈ cube 0 L := fun i => Fin.elim0 i

theorem torusDist0 (L : ℝ) (x y : Fin 0 → ℝ) : torusDist L x y = 0 := by
  simp [torusDist_eq]

theorem typeAtLeast_ev0 (L : ℝ) (t : ℝ) :
    typeAtLeast L 1 ev0 1 t = if 1 ≤ t then univ else ∅ := by
  ext x
  split_ifs with ht
  · simp only [mem_univ, iff_true]
    exact ⟨mem_cube0 L x, ((0 : Fin 0 → ℝ), (1 : ℝ)), by simp [ev0], ht, mem_cube0 L _,
      by rw [torusDist0]; linarith⟩
  · simp only [mem_empty_iff_false, iff_false]
    rintro ⟨-, p, hp, hpt, -, -⟩
    simp only [ev0, ite_true, mem_singleton_iff] at hp
    subst hp
    exact ht hpt

theorem volume_univ0 : volume (univ : Set (Fin 0 → ℝ)) = 1 := by
  rw [volume_pi, Measure.pi_univ]
  simp

theorem firstTime_ev0 (L : ℝ) : firstTime L 1 ev0 1 = 1 := by
  have h : {t : ℝ | 0 < t ∧ 0 < volume (typeAtLeast L 1 ev0 1 t)} = Ici 1 := by
    ext t
    simp only [typeAtLeast_ev0, mem_ofPred_eq, mem_Ici]
    split_ifs with ht
    · simp [ht, volume_univ0, lt_of_lt_of_le one_pos ht]
    · simp [ht]
  rw [firstTime, h, csInf_Ici]

example : firstTime 1 1 ev0 1 = 1 := firstTime_ev0 1

example : firstTime 1 1 ev0 1 ≠ 2 := by rw [firstTime_ev0]; norm_num

/- Without events of type `2`, `σ_2` takes Lean's junk value `sInf ∅ = 0`. -/
example : firstTime 1 1 ev0 2 = 0 := by
  have h : {t : ℝ | 0 < t ∧ 0 < volume (typeAtLeast 1 1 ev0 2 t)} = ∅ := by
    ext t
    simp [typeAtLeast, ev0]
  rw [firstTime, h, Real.sInf_empty]

example : (firstSite 1 1 ev0 1, firstTime 1 1 ev0 1) ∈ ev0 1 := by
  have h : ∃ y, (y, firstTime 1 1 ev0 1) ∈ ev0 1 ∧
      y ∈ typeAtLeast 1 1 ev0 (1 - 1) (firstTime 1 1 ev0 1) :=
    ⟨0, by simp [ev0, firstTime_ev0], mem_cube0 1 _⟩
  exact (Classical.epsilon_spec h).1

example : (firstSite 1 1 ev0 2, firstTime 1 1 ev0 2) ∉ ev0 2 := by simp [ev0]

example : mutationDistance 1 1 ev0 1 2 = 0 := torusDist0 _ _ _

example : mutationDistance 1 1 ev0 1 2 ≠ 1 := by rw [mutationDistance, torusDist0]; norm_num

/-! ### Atoms, intensities and Poisson mutation processes -/

example (p : SpaceTime 1) : p ∈ atoms (Measure.dirac p) := by
  simp [atoms]

example (p q : SpaceTime 1) (h : q ≠ p) : q ∉ atoms (Measure.dirac p) := by
  simpa [atoms] using h

example : horizonIntensity 1 1 2 3 univ = 6 := by
  rw [horizonIntensity, smul_apply, ← univ_prod_univ, Measure.prod_prod,
    Measure.pi_univ]
  simp only [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico,
    Real.volume_Icc, Finset.univ_unique, Finset.prod_singleton]
  norm_num
  rw [ENNReal.smul_def, smul_eq_mul]
  norm_num

example (d : ℕ) (L H : ℝ) : horizonIntensity d L (-1) H = 0 := by
  simp [horizonIntensity]

theorem ppp_eq_dirac {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    (h : μ univ = 0) :
    MathlibExt.Probability.PoissonPointProcess.poissonPointProcess μ = Measure.dirac 0 := by
  ext s hs
  rw [MathlibExt.Probability.PoissonPointProcess.poissonPointProcess,
    Measure.sum_apply _ hs, tsum_eq_single 0]
  · have hr : μ.real univ = 0 := by simp [Measure.real, h]
    have hc : (MathlibExt.Probability.PoissonPointProcess.countingMeasure :
        (Fin 0 → E) → Measure E) = fun _ => 0 := by
      funext x
      simp [MathlibExt.Probability.PoissonPointProcess.countingMeasure]
    rw [hr, hc, Measure.map_const]
    simp
  · intro n hn
    have hpi : (Measure.pi fun _ : Fin n => μ) = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      simp [h, Finset.prod_const, zero_pow hn]
    simp [hpi]

theorem zero_isMutationProcess (d : ℕ) (L : ℝ) :
    IsMutationProcess (Measure.dirac ()) L 0 (fun _ : Unit => (0 : Measure (SpaceTime d))) := by
  intro H
  rw [ppp_eq_dirac _ (by simp [horizonIntensity]), Measure.map_const]
  simp

theorem not_isMutationProcess_dirac (d : ℕ) (L : ℝ) :
    ¬ IsMutationProcess (Measure.dirac ()) L 0
      (fun _ : Unit => Measure.dirac ((0 : Fin d → ℝ), (0 : ℝ))) := by
  intro h
  have h0 := h 0
  rw [ppp_eq_dirac _ (by simp [horizonIntensity]), Measure.map_const] at h0
  have hA : MeasurableSet {m : Measure (SpaceTime d) | m univ = 0} :=
    Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton 0)
  have h1 := congrArg (fun m => m {m : Measure (SpaceTime d) | m univ = 0}) h0
  simp only [measure_univ, one_smul, Measure.dirac_apply' _ hA] at h1
  simp [Set.indicator] at h1

example : IsMutationProcess (Measure.dirac ()) 1 0
    (fun _ : Unit => (0 : Measure (SpaceTime 1))) :=
  zero_isMutationProcess 1 1

example : ¬ IsMutationProcess (Measure.dirac ()) 1 0
    (fun _ : Unit => Measure.dirac ((0 : Fin 1 → ℝ), (0 : ℝ))) :=
  not_isMutationProcess_dirac 1 1

example : torusSide 2 4 = 2 := by
  rw [torusSide, show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num

example : torusSide 2 4 ≠ 4 := by
  rw [torusSide, show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num

theorem iIndepFun_unit {β : Type*} [MeasurableSpace β] (f : ℕ → Unit → β) :
    iIndepFun f (Measure.dirac ()) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases h : ∀ i ∈ S, () ∈ f i ⁻¹' sets i
  · rw [Measure.dirac_apply_of_mem (mem_iInter₂.2 h)]
    exact (Finset.prod_eq_one fun i hi => Measure.dirac_apply_of_mem (h i hi)).symm
  · push Not at h
    obtain ⟨i, hi, hni⟩ := h
    have hni' : () ∉ ⋂ j ∈ S, f j ⁻¹' sets j := fun hm => hni (mem_iInter₂.1 hm i hi)
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hni']
    refine (Finset.prod_eq_zero hi ?_).symm
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hni]

example : IsSpatialMutationModel (Measure.dirac ()) 1 (fun _ _ => 0)
    (fun _ _ (_ : Unit) => (0 : Measure (SpaceTime 1))) :=
  ⟨fun _ _ _ => zero_isMutationProcess 1 _, fun _ => iIndepFun_unit _⟩

example : ¬ IsSpatialMutationModel (Measure.dirac ()) 1 (fun _ _ => 0)
    (fun _ _ (_ : Unit) => Measure.dirac ((0 : Fin 1 → ℝ), (0 : ℝ))) := fun h =>
  not_isMutationProcess_dirac 1 _ (h.poisson 1 1 le_rfl)

/-! ### Waiting times and distances of a sample -/

noncomputable def η0 : ℕ → ℕ → Unit → Measure (SpaceTime 0) := fun _ i _ =>
  if i = 1 then Measure.dirac ((0 : Fin 0 → ℝ), (1 : ℝ)) else 0

theorem atoms_η0 (N : ℕ) : (fun i => atoms (η0 N i ())) = ev0 := by
  funext i
  ext p
  by_cases hi : i = 1
  · simp only [η0, ev0, hi, ite_true, atoms, mem_ofPred_eq, mem_singleton_iff]
    rw [Measure.dirac_apply' _ (measurableSet_singleton p)]
    simp [Set.indicator, eq_comm]
  · simp [η0, ev0, hi, atoms]

example : waitingTime (fun _ => 1) η0 3 1 () = 1 := by
  rw [waitingTime, atoms_η0]
  exact firstTime_ev0 _

example : waitingTime (fun _ => 1) η0 3 1 () ≠ 2 := by
  rw [waitingTime, atoms_η0, firstTime_ev0]
  norm_num

example : firstMutationDistance (fun _ => 1) η0 3 1 2 () = 0 := torusDist0 _ _ _

example : firstMutationDistance (fun _ => 1) η0 3 1 2 () ≠ 1 := by
  rw [firstMutationDistance, mutationDistance, torusDist0]
  norm_num

/-! ### Asymptotic relations -/

example : MuchLess (fun _ => 1) (fun N => (N : ℝ)) := by
  change Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0)
  simpa only [one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))

example : ¬ MuchLess (fun N => (N : ℝ)) (fun _ => 1) := fun h => by
  have h' : Tendsto (fun N : ℕ => (N : ℝ) / 1) atTop (𝓝 0) := h
  simp only [div_one] at h'
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) 0 h'

example : MuchGreater (fun N => (N : ℝ)) (fun _ => 1) := by
  change Tendsto (fun N : ℕ => (N : ℝ) / 1) atTop atTop
  simpa only [div_one] using tendsto_natCast_atTop_atTop (R := ℝ)

example : ¬ MuchGreater (fun _ => 1) (fun N => (N : ℝ)) := fun h => by
  have h' : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop atTop := h
  simp only [one_div] at h'
  exact not_tendsto_atTop_of_tendsto_nhds
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))) h'

example : AsympLE (fun _ => 2) (fun _ => 1) :=
  isBoundedUnder_of ⟨2, fun _ => by norm_num⟩

example : ¬ AsympLE (fun N => (N : ℝ)) (fun _ => 1) := fun h =>
  not_isBoundedUnder_of_tendsto_atTop (by simpa using tendsto_natCast_atTop_atTop) h

example : AsympIncreasing (fun _ i => (i : ℝ)) := fun i hi =>
  isBoundedUnder_of ⟨1, fun _ => by
    rw [div_le_one (by positivity)]
    push_cast
    linarith⟩

example : ¬ AsympIncreasing (fun N i => if i = 1 then (N : ℝ) else 1) := fun h => by
  have h1 := h 1 le_rfl
  have h2 : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => (N : ℝ)) := by
    simpa [AsympLE] using h1
  exact not_isBoundedUnder_of_tendsto_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) h2

/-! ### Time scales and thresholds -/

theorem beta_eight :
    beta 1 (fun _ => 1) (fun _ _ => 1) 2 8 = 1 / 2 := by
  rw [beta]
  norm_num

example : beta 1 (fun _ => 1) (fun _ _ => 1) 2 8 = 1 / 2 := beta_eight

example : beta 1 (fun _ => 1) (fun _ _ => 1) 2 8 ≠ 1 := by rw [beta_eight]; norm_num

example (d N : ℕ) (α : ℕ → ℝ) (μ : ℕ → ℕ → ℝ) : beta d α μ 0 N = 1 := by
  simp [beta]

example : kappa 1 (fun _ => 1) (fun _ _ => 4) 1 0 = 1 / 2 := by
  rw [kappa]
  norm_num

example : kappa 1 (fun _ => 1) (fun _ _ => 4) 1 0 ≠ 1 := by
  rw [kappa]
  norm_num

theorem ballVolume_two : ballVolume 2 = Real.pi := by
  rw [ballVolume, EuclideanSpace.volume_ball_fin_two]
  simp [Real.pi_pos.le]

example : ballVolume 2 = Real.pi := ballVolume_two

example : ballVolume 2 ≠ 3 := by rw [ballVolume_two]; exact Real.pi_gt_three.ne'

example : fillingThreshold 1 (fun _ => 1) 2 = 1 / 4 := by
  rw [fillingThreshold]
  norm_num

example : fillingThreshold 1 (fun _ => 1) 2 ≠ 1 / 2 := by
  rw [fillingThreshold]
  norm_num

example : sweepThreshold 1 (fun _ => 1) (fun _ _ => 1) 3 = 9 := by
  norm_num [sweepThreshold]

example : sweepThreshold 1 (fun _ => 1) (fun _ _ => 1) 3 ≠ 3 := by
  norm_num [sweepThreshold]

example : nucleationThreshold 1 (fun _ => 1) (fun _ _ => 1) 2 8 = 4 := by
  rw [nucleationThreshold, beta_eight]
  norm_num

example : nucleationThreshold 1 (fun _ => 1) (fun _ _ => 1) 2 8 ≠ 1 := by
  rw [nucleationThreshold, beta_eight]
  norm_num

theorem beta_one (μ : ℕ → ℕ → ℝ) (hμ : ∀ N, μ N 1 = 1) (N : ℕ) :
    beta 1 (fun _ => 1) μ 1 N = (N : ℝ)⁻¹ := by
  simp [beta, hμ, Real.rpow_neg_one]

example : 2 ∈ nucleationSet 1 (fun _ => 1) (fun _ _ => 1) := by
  refine ⟨le_rfl, ?_⟩
  have h : (fun N : ℕ => (fun _ _ => (1 : ℝ)) N 2 /
      nucleationThreshold 1 (fun _ => 1) (fun _ _ => 1) (2 - 1) N) =
        fun N : ℕ => ((N : ℝ)⁻¹) ^ 2 := by
    funext N
    rw [nucleationThreshold, show 2 - 1 = 1 from rfl, beta_one _ (fun _ => rfl)]
    simp
  rw [MuchLess, h]
  have := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow 2
  simpa [Function.comp_def] using this

example : 2 ∉ nucleationSet 1 (fun _ => 1) (fun N i => if i = 2 then (N : ℝ) ^ 3 else 1) := by
  rintro ⟨-, h⟩
  have he : (fun N : ℕ => (fun N i => if i = 2 then (N : ℝ) ^ 3 else 1) N 2 /
      nucleationThreshold 1 (fun _ => 1) (fun N i => if i = 2 then (N : ℝ) ^ 3 else 1)
        (2 - 1) N) = fun N : ℕ => (N : ℝ) := by
    funext N
    rw [nucleationThreshold, show 2 - 1 = 1 from rfl, beta_one _ (fun _ => by simp)]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have : (N : ℝ) ≠ 0 := by positivity
      simp
      field_simp
  rw [MuchLess, he] at h
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop 0 h

example : 1 ∉ nucleationSet 1 (fun _ => 1) (fun _ _ => 1) := fun h => by
  have := h.1
  omega

/-! ### Limit laws and volumes -/

example (d : ℕ) (t : ℝ) : nucleationLimit d 1 t = Real.exp (-t) := by
  simp [nucleationLimit]

example : nucleationLimit 2 2 1 ≠ 1 := by
  rw [nucleationLimit, ballVolume_two, Ne, Real.exp_eq_one_iff]
  norm_num

example (d : ℕ) (hd : 1 ≤ d) : radiusCDF d 0 = 0 := by
  rw [radiusCDF]
  refine (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_).trans (integral_zero _ _)
  simp only [min_eq_right (le_of_lt (mem_Ioi.1 ht)), zero_pow (by omega : d ≠ 0), mul_zero,
    zero_mul]

example (d : ℕ) : ∃ s, radiusCDF d s ≠ 0 := by
  obtain ⟨s, hs⟩ := ((tendsto_radiusCDF_atTop d).eventually
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  exact ⟨s, by linarith⟩

example (t : ℝ) : volumeApprox 2 5 1 (fun _ => 1) 0 t = 5 := rfl

theorem volumeApprox_two : volumeApprox 2 1 1 (fun _ => 1) 1 1 = Real.pi / 3 := by
  rw [volumeApprox_eq, ballVolume_two]
  norm_num [Nat.factorial]
  ring

example : volumeApprox 2 1 1 (fun _ => 1) 1 1 = Real.pi / 3 := volumeApprox_two

example : volumeApprox 2 1 1 (fun _ => 1) 1 1 ≠ 1 := by
  rw [volumeApprox_two]
  have := Real.pi_gt_three
  intro h
  linarith

end DomainsTest.Biology.CancerGenomics.SpatialMutationModel
