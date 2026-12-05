/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.UncertainSIRDFeedback
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Tests for linear feedback control of the uncertain discrete-time SIRD model

Direct checks of the definitions of `Domains.Biology.Epidemiology.UncertainSIRDFeedback`
with asymmetric values: the bounds `δ_max = 1/10`, `v_min = 1/2`, `v_max = 4/5`,
`d_max = 1/20`; the ranges at their endpoints and just outside them; one model step; a two-day
trajectory with rates that change between days; the daily multiplier; the reproduction ratio;
and the random rates, with a constant instance under a point mass and negative instances that
break the ranges, the identical laws, the independence over days and the independence within a
day. The penultimate section applies the theorems to the concrete trajectory; the last adds further
checks of the random model.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open Domains.Biology.Epidemiology.UncertainSIRDFeedback

namespace DomainsTest.Biology.Epidemiology.UncertainSIRDFeedback

/-! ## Bounds and ranges -/

/-- **Test bounds.** `δ_max = 1/10`, `v_min = 1/2`, `v_max = 4/5` and `d_max = 1/20`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Section 2.1.
https://doi.org/10.48550/arXiv.2011.00790 -/
noncomputable def B₀ : Bounds where
  δmax := 1 / 10
  vmin := 1 / 2
  vmax := 4 / 5
  dmax := 1 / 20
  δmax_nonneg := by norm_num
  vmin_pos := by norm_num
  vmin_le_vmax := by norm_num
  vmax_le_one := by norm_num
  dmax_nonneg := by norm_num
  dmax_lt_one := by norm_num

example : B₀.δmax = 1 / 10 ∧ B₀.vmin = 1 / 2 ∧ B₀.vmax = 4 / 5 ∧ B₀.dmax = 1 / 20 :=
  ⟨rfl, rfl, rfl, rfl⟩

example : ¬ ∃ B : Bounds, B.δmax = -1 := fun ⟨B, h⟩ => by linarith [B.δmax_nonneg]

example : ¬ ∃ B : Bounds, B.vmin = 0 := fun ⟨B, h⟩ => by linarith [B.vmin_pos]

example : ¬ ∃ B : Bounds, B.vmin = 1 / 2 ∧ B.vmax = 1 / 4 :=
  fun ⟨B, h1, h2⟩ => by linarith [B.vmin_le_vmax]

example : ¬ ∃ B : Bounds, B.vmax = 2 := fun ⟨B, h⟩ => by linarith [B.vmax_le_one]

example : ¬ ∃ B : Bounds, B.dmax = -1 := fun ⟨B, h⟩ => by linarith [B.dmax_nonneg]

example : ¬ ∃ B : Bounds, B.dmax = 1 := fun ⟨B, h⟩ => by linarith [B.dmax_lt_one]

/-- **Test growth rates.** `δs 0 = 1/10` and `δs j = 1/20` for `j ≥ 1`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Section 2.1.
https://doi.org/10.48550/arXiv.2011.00790 -/
noncomputable def δs (j : ℕ) : ℝ := if j = 0 then 1 / 10 else 1 / 20

/-- **Test control effectiveness.** `vs 0 = 1/2` and `vs j = 4/5` for `j ≥ 1`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Section 2.1.
https://doi.org/10.48550/arXiv.2011.00790 -/
noncomputable def vs (j : ℕ) : ℝ := if j = 0 then 1 / 2 else 4 / 5

/-- **Test death rates.** `ds 0 = 0` and `ds j = 1/20` for `j ≥ 1`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Section 2.1.
https://doi.org/10.48550/arXiv.2011.00790 -/
noncomputable def ds (j : ℕ) : ℝ := if j = 0 then 0 else 1 / 20

private theorem inRanges_s : InRanges B₀ δs vs ds := by
  intro k
  unfold δs vs ds
  split_ifs <;> norm_num [B₀]

/-- Both ends of every range are allowed. -/
example : InRanges B₀ (fun _ => 1 / 10) (fun _ => 4 / 5) (fun _ => 1 / 20) ∧
    InRanges B₀ (fun _ => 0) (fun _ => 1 / 2) (fun _ => 0) :=
  ⟨fun _ => by norm_num [B₀], fun _ => by norm_num [B₀]⟩

example : ¬ InRanges B₀ (fun _ => 11 / 100) vs ds := fun h => by
  have := (h 0).1.2
  norm_num [B₀] at this

example : ¬ InRanges B₀ (fun _ => -(1 / 100)) vs ds := fun h => by
  have := (h 0).1.1
  norm_num at this

example : ¬ InRanges B₀ δs (fun _ => 49 / 100) ds := fun h => by
  have := (h 0).2.1.1
  norm_num [B₀] at this

example : ¬ InRanges B₀ δs (fun _ => 81 / 100) ds := fun h => by
  have := (h 0).2.1.2
  norm_num [B₀] at this

example : ¬ InRanges B₀ δs vs (fun _ => 3 / 50) := fun h => by
  have := (h 0).2.2.2
  norm_num [B₀] at this

example : ¬ InRanges B₀ δs vs (fun _ => -(1 / 100)) := fun h => by
  have := (h 0).2.2.1
  norm_num at this

/-- A range violation on a later day counts. -/
example : ¬ InRanges B₀ (fun j => if j = 3 then 11 / 100 else 1 / 10) vs ds := fun h => by
  have := (h 3).1.2
  norm_num [B₀] at this

/-! ## One step, the multiplier, the trajectory and the ratio -/

/-- One step with `δ = 1/10`, `v = 1/2`, `d = 1/20`, `u = 4` from `(100, 10, 3, 2)`:
`S = 100 - 1`, `I = 11 - 2 - 1/2`, `R = 3 + 2`, `D = 2 + 1/2`. -/
example : step (1 / 10) (1 / 2) (1 / 20) 4 ⟨100, 10, 3, 2⟩ = ⟨99, 17 / 2, 5, 5 / 2⟩ := by
  simp only [step, State.mk.injEq]
  norm_num

/-- A step in which every rate and the control differ from the counts it updates. -/
example : step (1 / 5) (3 / 4) (1 / 10) 6 ⟨50, 20, 7, 1⟩ = ⟨46, 35 / 2, 23 / 2, 3⟩ := by
  simp only [step, State.mk.injEq]
  norm_num

example : step (1 / 10) (1 / 2) (1 / 20) 4 ⟨100, 10, 3, 2⟩ ≠ ⟨99, 17 / 2, 5, 2⟩ := by
  simp only [step, ne_eq, State.mk.injEq]
  norm_num

example : multiplier (1 / 10) (1 / 2) (1 / 20) (1 / 2) = 4 / 5 := by
  norm_num [multiplier]

example : multiplier (1 / 5) (3 / 4) (1 / 10) 2 = -(2 / 5) := by
  norm_num [multiplier]

example : multiplier (1 / 10) (1 / 2) (1 / 20) (1 / 2) ≠ 13 / 10 := by
  norm_num [multiplier]

private theorem trajectory_s_zero : trajectory δs vs ds (1 / 2) 100 10 0 = ⟨100, 10, 0, 0⟩ :=
  rfl

private theorem trajectory_s_one :
    trajectory δs vs ds (1 / 2) 100 10 1 = ⟨99, 17 / 2, 5 / 2, 0⟩ := by
  simp only [trajectory, step, δs, vs, ds, State.mk.injEq]
  norm_num

private theorem trajectory_s_two :
    trajectory δs vs ds (1 / 2) 100 10 2 = ⟨3943 / 40, 51 / 10, 59 / 10, 17 / 40⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, trajectory, trajectory_s_one]
  simp only [step, δs, vs, ds, State.mk.injEq]
  norm_num

/-- Day `0` is `(100, 10, 0, 0)`; day `1` uses `u = 5`: `S = 100 - 1`, `I = 11 - 5/2`,
`R = 5/2`, `D = 0`; day `2` uses the day-`1` rates `1/20`, `4/5`, `1/20` and `u = 17/4`. -/
example : trajectory δs vs ds (1 / 2) 100 10 0 = ⟨100, 10, 0, 0⟩ ∧
    trajectory δs vs ds (1 / 2) 100 10 1 = ⟨99, 17 / 2, 5 / 2, 0⟩ ∧
    trajectory δs vs ds (1 / 2) 100 10 2 = ⟨3943 / 40, 51 / 10, 59 / 10, 17 / 40⟩ :=
  ⟨trajectory_s_zero, trajectory_s_one, trajectory_s_two⟩

/-- The gain enters the control: with `K = 1` the day-`1` infected count is `11 - 5`. -/
example : (trajectory δs vs ds 1 100 10 1).I = 6 := by
  simp only [trajectory, step, δs, vs, ds]
  norm_num

/-- The day-`2` infected count is the product of the two daily multipliers `17/20` and `3/5`. -/
example : (trajectory δs vs ds (1 / 2) 100 10 2).I =
    10 * (multiplier (δs 0) (vs 0) (ds 0) (1 / 2) * multiplier (δs 1) (vs 1) (ds 1) (1 / 2)) := by
  rw [trajectory_s_two]
  norm_num [multiplier, δs, vs, ds]

example : reproductionRatio (1 / 10) (1 / 2) (1 / 20) (1 / 2) 100 10 = 11 / 30 := by
  norm_num [reproductionRatio]

example : reproductionRatio (1 / 10) (1 / 2) (1 / 20) (1 / 2) 100 10 ≠ 1 / 3 := by
  norm_num [reproductionRatio]

/-- Division by a zero susceptible count gives `0`. -/
example : reproductionRatio (1 / 10) (1 / 2) (1 / 20) (1 / 2) 0 10 = 0 := by
  simp [reproductionRatio]

/-! ## Random rates -/

/-- **Coin-driven test growth rate.** `δc k ω = 1/10` if `ω` is `true` and `0` otherwise, on
every day `k`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Section 2.1.
https://doi.org/10.48550/arXiv.2011.00790 -/
noncomputable def δc (_ : ℕ) (ω : Bool) : ℝ := if ω then 1 / 10 else 0

example : randomTrajectory δc (fun _ _ => 1 / 2) (fun _ _ => 1 / 20) (1 / 2) 100 10 1 true =
    ⟨99, 8, 5 / 2, 1 / 2⟩ := by
  simp only [randomTrajectory, trajectory, step, δc, State.mk.injEq]
  norm_num

example : randomTrajectory δc (fun _ _ => 1 / 2) (fun _ _ => 1 / 20) (1 / 2) 100 10 1 false =
    ⟨100, 7, 5 / 2, 1 / 2⟩ := by
  simp only [randomTrajectory, trajectory, step, δc, State.mk.injEq]
  norm_num

private theorem iIndepFun_unit {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (f : ∀ i, Unit → β i) : iIndepFun f (Measure.dirac ()) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  simp [Set.indicator_apply, Finset.prod_boole]

private theorem isUncertainNoise_const :
    IsUncertainNoise (Measure.dirac ()) B₀ (fun _ _ => 1 / 10) (fun _ _ => 1 / 2)
      (fun _ _ => 1 / 20) where
  measurable_δ _ := measurable_const
  measurable_v _ := measurable_const
  measurable_d _ := measurable_const
  ae_mem _ := Eventually.of_forall fun _ => by norm_num [B₀]
  iIndepFun_days := iIndepFun_unit _
  iIndepFun_rates _ := iIndepFun_unit _
  identDistrib_δ _ := IdentDistrib.refl measurable_const.aemeasurable
  identDistrib_v _ := IdentDistrib.refl measurable_const.aemeasurable
  identDistrib_d _ := IdentDistrib.refl measurable_const.aemeasurable

/-- Constant rates `1/10`, `1/2`, `1/20` under a point mass form a noise model. -/
example : IsUncertainNoise (Measure.dirac ()) B₀ (fun _ _ => 1 / 10) (fun _ _ => 1 / 2)
    (fun _ _ => 1 / 20) :=
  isUncertainNoise_const

/-- For the constant instance, the mean formula gives `10 * (4/5) ^ 3`, the direct value. -/
example : ∫ ω, (randomTrajectory (fun _ _ => 1 / 10) (fun _ _ => 1 / 2) (fun _ _ => 1 / 20)
    (1 / 2) 100 10 3 ω).I ∂Measure.dirac () = 128 / 25 := by
  rw [integral_infected isUncertainNoise_const]
  norm_num [multiplier]

example : ∫ ω, (randomTrajectory (fun _ _ => 1 / 10) (fun _ _ => 1 / 2) (fun _ _ => 1 / 20)
    (1 / 2) 100 10 3 ω).I ∂Measure.dirac () = 128 / 25 := by
  simp only [integral_dirac, randomTrajectory, trajectory, step]
  norm_num

/-- A growth rate just past its range bound breaks the noise model. -/
example : ¬ IsUncertainNoise (Measure.dirac ()) B₀ (fun _ _ => 11 / 100) (fun _ _ => 1 / 2)
    (fun _ _ => 1 / 20) := fun hn => by
  obtain ⟨_, h, -⟩ := (hn.ae_mem 0).exists
  norm_num [B₀] at h

/-- A growth rate whose law changes between days breaks the noise model. -/
example : ¬ IsUncertainNoise (Measure.dirac ()) B₀ (fun k _ => δs k) (fun _ _ => 1 / 2)
    (fun _ _ => 1 / 20) := fun hn => by
  have h := (hn.identDistrib_δ 1).integral_eq
  simp [δs] at h

example : ¬ IsUncertainNoise (Measure.dirac ()) B₀ (fun _ _ => 1 / 10) (fun k _ => vs k)
    (fun _ _ => 1 / 20) := fun hn => by
  have h := (hn.identDistrib_v 1).integral_eq
  simp [vs] at h
  norm_num at h

example : ¬ IsUncertainNoise (Measure.dirac ()) B₀ (fun _ _ => 1 / 10) (fun _ _ => 1 / 2)
    (fun k _ => ds k) := fun hn => by
  have h := (hn.identDistrib_d 1).integral_eq
  simp [ds] at h

/-- **Fair test coin.** The measure `2⁻¹ • count` on `Bool`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Section 2.1 (rates with arbitrary laws).
https://doi.org/10.48550/arXiv.2011.00790 -/
noncomputable def coin : Measure Bool := (2 : ENNReal)⁻¹ • Measure.count

instance : IsProbabilityMeasure coin := by
  constructor
  rw [coin, smul_apply, ← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ,
    Fintype.card_bool, smul_eq_mul, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem coin_true : coin {true} = 2⁻¹ := by
  simp [coin]

private theorem half_ne_half_mul_half : (2 : ENNReal)⁻¹ ≠ 2⁻¹ * 2⁻¹ := fun h => by
  have := congrArg ENNReal.toReal h
  norm_num at this

/-- The same coin drives the growth rate of every day, so the daily triples are not
independent over days; the ranges, the identical laws and the independence within each day
hold. -/
example : ¬ IsUncertainNoise coin B₀ δc (fun _ _ => 1 / 2) (fun _ _ => 1 / 20) := fun hn => by
  have hind : IndepFun (fun ω : Bool => (δc 0 ω, (1 / 2 : ℝ), (1 / 20 : ℝ)))
      (fun ω : Bool => (δc 1 ω, (1 / 2 : ℝ), (1 / 20 : ℝ))) coin :=
    hn.iIndepFun_days.indepFun (by norm_num)
  have hs : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 = 1 / 10} :=
    measurable_fst (measurableSet_singleton _)
  have hpre : ∀ k, (fun ω : Bool => (δc k ω, (1 / 2 : ℝ), (1 / 20 : ℝ))) ⁻¹'
      {p : ℝ × ℝ × ℝ | p.1 = 1 / 10} = {true} := fun k => by
    ext ω
    cases ω <;> norm_num [δc]
  have h := hind.measure_inter_preimage_eq_mul _ _ hs hs
  rw [hpre, hpre, Set.inter_self, coin_true] at h
  exact half_ne_half_mul_half h

/-- On the product of fair coins, day `k` reads coin `k` for both its growth rate and its
control effectiveness, so the two rates of a day are not independent; the ranges, the
identical laws and the independence over days hold. -/
example : ¬ IsUncertainNoise (Measure.infinitePi fun _ : ℕ => coin) B₀ (fun k ω => δc k (ω k))
    (fun k ω => if ω k then 4 / 5 else 1 / 2) (fun _ _ => 1 / 20) := fun hn => by
  have hind : IndepFun (fun ω : ℕ → Bool => δc 0 (ω 0))
      (fun ω : ℕ → Bool => if ω 0 then (4 / 5 : ℝ) else 1 / 2)
      (Measure.infinitePi fun _ : ℕ => coin) :=
    (hn.iIndepFun_rates 0).indepFun (show (0 : Fin 3) ≠ 1 by decide)
  have hA : (fun ω : ℕ → Bool => δc 0 (ω 0)) ⁻¹' {1 / 10} = (fun ω => ω 0) ⁻¹' {true} := by
    ext ω
    cases h : ω 0 <;> norm_num [δc, h]
  have hB : (fun ω : ℕ → Bool => if ω 0 then (4 / 5 : ℝ) else 1 / 2) ⁻¹' {4 / 5} =
      (fun ω => ω 0) ⁻¹' {true} := by
    ext ω
    cases h : ω 0 <;> norm_num [h]
  have hP : (Measure.infinitePi fun _ : ℕ => coin) ((fun ω => ω 0) ⁻¹' {true}) = 2⁻¹ := by
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true)]
    change ((Measure.infinitePi fun _ : ℕ => coin).map (Function.eval 0)) {true} = 2⁻¹
    rw [Measure.infinitePi_map_eval, coin_true]
  have h := hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton (1 / 10 : ℝ))
    (measurableSet_singleton (4 / 5 : ℝ))
  rw [hA, hB, Set.inter_self, hP] at h
  exact half_ne_half_mul_half h

/-! ## The theorems on the concrete trajectory -/

private theorem gain_mem : B₀.δmax / B₀.vmin < 1 / 2 ∧ (1 / 2 : ℝ) < (1 - B₀.dmax) / B₀.vmax := by
  norm_num [B₀]

/-- `K = 1/2` lies in the gain window `(1/5, 19/16)` of `B₀`. -/
example : B₀.δmax / B₀.vmin = 1 / 5 ∧ (1 - B₀.dmax) / B₀.vmax = 19 / 16 := by
  norm_num [B₀]

example : (trajectory δs vs ds (1 / 2) 100 10 2).I < 10 :=
  infected_lt_initial B₀ inRanges_s (by norm_num) gain_mem.1 gain_mem.2 (by norm_num)

/-- The theorem's geometric bound with rate `1 + 1/10 - 1/4 = 17/20`. -/
example : (trajectory δs vs ds (1 / 2) 100 10 2).I ≤ 10 * (17 / 20) ^ 2 := by
  have h := (infected_le_geometric (S₀ := 100) (I₀ := 10) B₀ inRanges_s (by norm_num) gain_mem.1
    gain_mem.2 2).1
  norm_num [B₀] at h ⊢
  linarith

/-- The direct day-`2` value `51/10` is at most that bound and exceeds `10 * (1/2) ^ 2`, so the
bound's rate cannot be lowered to `1/2` here. -/
example : (trajectory δs vs ds (1 / 2) 100 10 2).I ≤ 10 * (17 / 20) ^ 2 ∧
    ¬ (trajectory δs vs ds (1 / 2) 100 10 2).I ≤ 10 * (1 / 2) ^ 2 := by
  rw [trajectory_s_two]
  norm_num

example : ∃ K, B₀.δmax / B₀.vmin < K ∧ K < (1 - B₀.dmax) / B₀.vmax :=
  (gain_window_nonempty_iff B₀).2 (by norm_num [B₀])

/-- With `δ_max = 1/4`, `v_min = 1/2`, `v_max = 1` and `d_max = 1/2`, the window `(1/2, 1/2)` is
empty. -/
example : ¬ ∃ K, (1 / 4 : ℝ) / (1 / 2) < K ∧ K < (1 - 1 / 2) / 1 := by
  rintro ⟨K, h1, h2⟩
  norm_num at h1 h2
  linarith

example : ∃ K, B₀.δmax / B₀.vmin < K ∧ K < (1 - B₀.dmax) / B₀.vmax ∧
    1 < reproductionRatio B₀.δmax B₀.vmin 0 K
      (trajectory (fun _ => B₀.δmax) (fun _ => B₀.vmin) (fun _ => 0) K 100 10 0).S
      (trajectory (fun _ => B₀.δmax) (fun _ => B₀.vmin) (fun _ => 0) K 100 10 0).I :=
  (exists_gain_window_one_lt_reproductionRatio B₀ (by norm_num [B₀]) (by norm_num [B₀])
    (by norm_num) (by norm_num [B₀])).2

/-! ## Additional checks of the random model -/

/-- Day `k` of the random trajectory reads the rates of day `k`: for deterministic rates that
change between days, it is the deterministic trajectory computed above. -/
example : randomTrajectory (fun k (_ : Unit) => δs k) (fun k _ => vs k) (fun k _ => ds k)
    (1 / 2) 100 10 2 () = ⟨3943 / 40, 51 / 10, 59 / 10, 17 / 40⟩ :=
  trajectory_s_two

/-- A control effectiveness above its range bound breaks the noise model. -/
example : ¬ IsUncertainNoise (Measure.dirac ()) B₀ (fun _ _ => 1 / 10) (fun _ _ => 81 / 100)
    (fun _ _ => 1 / 20) := fun hn => by
  obtain ⟨_, -, h, -⟩ := (hn.ae_mem 0).exists
  norm_num [B₀] at h

/-- A control effectiveness below its range bound breaks the noise model. -/
example : ¬ IsUncertainNoise (Measure.dirac ()) B₀ (fun _ _ => 1 / 10) (fun _ _ => 49 / 100)
    (fun _ _ => 1 / 20) := fun hn => by
  obtain ⟨_, -, h, -⟩ := (hn.ae_mem 0).exists
  norm_num [B₀] at h

/-- A death rate above its range bound, though below `1`, breaks the noise model. -/
example : ¬ IsUncertainNoise (Measure.dirac ()) B₀ (fun _ _ => 1 / 10) (fun _ _ => 1 / 2)
    (fun _ _ => 3 / 50) := fun hn => by
  obtain ⟨_, -, -, h⟩ := (hn.ae_mem 0).exists
  norm_num [B₀] at h

/-- The independence within a day is asked on every day: the two rates of day `0` read the
coins `0` and `1`, but both rates of day `1` read coin `2`; the ranges, the identical laws and
the independence over days hold. -/
example : ¬ IsUncertainNoise (Measure.infinitePi fun _ : ℕ => coin) B₀
    (fun k ω => δc k (ω (2 * k)))
    (fun k ω => if ω (if k = 0 then 1 else 2 * k) then 4 / 5 else 1 / 2) (fun _ _ => 1 / 20) :=
    fun hn => by
  have hind : IndepFun (fun ω : ℕ → Bool => δc 1 (ω 2))
      (fun ω : ℕ → Bool => if ω 2 then (4 / 5 : ℝ) else 1 / 2)
      (Measure.infinitePi fun _ : ℕ => coin) :=
    (hn.iIndepFun_rates 1).indepFun (show (0 : Fin 3) ≠ 1 by decide)
  have hA : (fun ω : ℕ → Bool => δc 1 (ω 2)) ⁻¹' {1 / 10} = (fun ω => ω 2) ⁻¹' {true} := by
    ext ω
    cases h : ω 2 <;> norm_num [δc, h]
  have hB : (fun ω : ℕ → Bool => if ω 2 then (4 / 5 : ℝ) else 1 / 2) ⁻¹' {4 / 5} =
      (fun ω => ω 2) ⁻¹' {true} := by
    ext ω
    cases h : ω 2 <;> norm_num [h]
  have hP : (Measure.infinitePi fun _ : ℕ => coin) ((fun ω => ω 2) ⁻¹' {true}) = 2⁻¹ := by
    rw [← Measure.map_apply (measurable_pi_apply 2) (measurableSet_singleton true)]
    change ((Measure.infinitePi fun _ : ℕ => coin).map (Function.eval 2)) {true} = 2⁻¹
    rw [Measure.infinitePi_map_eval, coin_true]
  have h := hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton (1 / 10 : ℝ))
    (measurableSet_singleton (4 / 5 : ℝ))
  rw [hA, hB, Set.inter_self, hP] at h
  exact half_ne_half_mul_half h

end DomainsTest.Biology.Epidemiology.UncertainSIRDFeedback
