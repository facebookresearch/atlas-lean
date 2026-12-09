/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.AverageReplaceOneIdentity
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Tests for the on-average replace-one stability identity

Constant learner, two-point memorizer sign pin, and continuous memorizer checks
for `integral_risk_sub_empiricalRisk_eq` and its stability corollary.
-/

open MeasureTheory ProbabilityTheory

namespace CSLibExt.MachineLearning.GeneralizationBounds

-- A learner ignoring its sample has zero expected gap: both loss terms agree.
example {𝒵 H R : Type*} [MeasurableSpace 𝒵] [MeasurableSpace R] {m : ℕ} [NeZero m]
    (L : H → 𝒵 → ℝ) (A : (Fin m → 𝒵) → R → H) (a : R → H)
    (hA : ∀ S r, A S r = a r) (ρ : Measure R) [IsProbabilityMeasure ρ]
    (ν : Measure 𝒵) [IsProbabilityMeasure ν]
    (horig : Integrable (fun x : (Fin m → 𝒵) × 𝒵 × Fin m × R =>
      L (A x.1 x.2.2.2) (x.1 x.2.2.1))
      ((Measure.pi fun _ : Fin m => ν).prod
        (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ)))) :
    (∫ x, (risk L ν (A x.1 x.2) - empiricalRisk L x.1 (A x.1 x.2))
      ∂((Measure.pi fun _ : Fin m => ν).prod ρ)) = 0 := by
  have hR : (fun x : (Fin m → 𝒵) × 𝒵 × Fin m × R =>
      L (A (Function.update x.1 x.2.2.1 x.2.1) x.2.2.2) (x.1 x.2.2.1)) =
      (fun x : (Fin m → 𝒵) × 𝒵 × Fin m × R =>
      L (A x.1 x.2.2.2) (x.1 x.2.2.1)) := by
    funext ⟨S, z', i, r⟩
    simp only [hA]
  have hrepl : Integrable (fun x : (Fin m → 𝒵) × 𝒵 × Fin m × R =>
      L (A (Function.update x.1 x.2.2.1 x.2.1) x.2.2.2) (x.1 x.2.2.1))
      ((Measure.pi fun _ : Fin m => ν).prod
        (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))) := by
    rw [hR]
    exact horig
  have hident := integral_risk_sub_empiricalRisk_eq L A ρ ν hrepl horig
  rw [hident]
  change ∫ x : (Fin m → 𝒵) × 𝒵 × Fin m × R,
      (L (A (Function.update x.1 x.2.2.1 x.2.1) x.2.2.2) (x.1 x.2.2.1) -
      L (A x.1 x.2.2.2) (x.1 x.2.2.1))
      ∂((Measure.pi fun _ : Fin m => ν).prod
        (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))) = 0
  have hpt : ∀ x : (Fin m → 𝒵) × 𝒵 × Fin m × R,
      L (A (Function.update x.1 x.2.2.1 x.2.1) x.2.2.2) (x.1 x.2.2.1) -
      L (A x.1 x.2.2.2) (x.1 x.2.2.1) = 0 := by
    rintro ⟨S, z', i, r⟩
    simp only [hA, sub_self]
  have hae : (fun x : (Fin m → 𝒵) × 𝒵 × Fin m × R =>
      L (A (Function.update x.1 x.2.2.1 x.2.1) x.2.2.2) (x.1 x.2.2.1) -
      L (A x.1 x.2.2.2) (x.1 x.2.2.1)) =ᵐ[
      ((Measure.pi fun _ : Fin m => ν).prod
        (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ)))] 0 :=
    Filter.Eventually.of_forall hpt
  simp only [integral_congr_ae hae]
  exact integral_zero _ _

-- At size one, remembering the bit has expected gap 1/2 under fair bits,
-- so the learner is not 0-stable: the positive gap pins the sign convention.
example : (∫ x : (Fin 1 → Fin 2) × Fin 1,
      (risk (fun (w z : Fin 2) => if w = z then (0 : ℝ) else 1) (uniformOn Set.univ)
        ((fun (S : Fin 1 → Fin 2) (_ : Fin 1) => S 0) x.1 x.2) -
      empiricalRisk (fun (w z : Fin 2) => if w = z then (0 : ℝ) else 1) x.1
        ((fun (S : Fin 1 → Fin 2) (_ : Fin 1) => S 0) x.1 x.2))
      ∂((Measure.pi fun _ : Fin 1 => (uniformOn Set.univ)).prod (uniformOn Set.univ))) =
      1 / 2 ∧
    ¬ IsOnAverageReplaceOneStable (fun (w z : Fin 2) => if w = z then (0 : ℝ) else 1)
      (fun (S : Fin 1 → Fin 2) (_ : Fin 1) => S 0) (uniformOn Set.univ) 0 := by
  have hrisk : ∀ S : Fin 1 → Fin 2, ∀ r : Fin 1,
      risk (fun (w z : Fin 2) => if w = z then (0 : ℝ) else 1) (uniformOn Set.univ)
        ((fun (S : Fin 1 → Fin 2) (_ : Fin 1) => S 0) S r) = 1 / 2 := by
    intro S r
    change (∫ z : Fin 2, (if S 0 = z then (0 : ℝ) else 1) ∂(uniformOn Set.univ)) = 1 / 2
    have hint : Integrable (fun z : Fin 2 => (if S 0 = z then (0 : ℝ) else 1))
        (uniformOn Set.univ) := by
      apply Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable 1
      exact Filter.Eventually.of_forall fun z => by
        change ‖(if S 0 = z then (0 : ℝ) else 1)‖ ≤ 1
        split <;> simp
    rw [integral_fintype hint]
    have hmass : ∀ z : Fin 2, (uniformOn Set.univ).real {z} = 1 / 2 := by
      intro z
      rw [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
        ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
      norm_num
    simp only [hmass, smul_eq_mul]
    rw [Fin.sum_univ_two]
    match hS0 : S 0 with
    | 0 => rw [ite_eq_left rfl, ite_eq_right (by decide)]; norm_num
    | 1 => rw [ite_eq_right (by decide), ite_eq_left rfl]; norm_num
  have hemp : ∀ S : Fin 1 → Fin 2, ∀ r : Fin 1,
      empiricalRisk (fun (w z : Fin 2) => if w = z then (0 : ℝ) else 1) S
        ((fun (S : Fin 1 → Fin 2) (_ : Fin 1) => S 0) S r) = 0 := by
    intro S r
    change (1 / ((1 : ℕ) : ℝ)) * ∑ i, (if S 0 = S i then (0 : ℝ) else 1) = 0
    rw [Fin.sum_univ_one]
    simp
  have hgap : (∫ x : (Fin 1 → Fin 2) × Fin 1,
      (risk (fun (w z : Fin 2) => if w = z then (0 : ℝ) else 1) (uniformOn Set.univ)
        ((fun (S : Fin 1 → Fin 2) (_ : Fin 1) => S 0) x.1 x.2) -
      empiricalRisk (fun (w z : Fin 2) => if w = z then (0 : ℝ) else 1) x.1
        ((fun (S : Fin 1 → Fin 2) (_ : Fin 1) => S 0) x.1 x.2))
      ∂((Measure.pi fun _ : Fin 1 => (uniformOn Set.univ)).prod (uniformOn Set.univ))) =
      1 / 2 := by
    have hpt : ∀ x : (Fin 1 → Fin 2) × Fin 1,
        (risk (fun (w z : Fin 2) => if w = z then (0 : ℝ) else 1) (uniformOn Set.univ)
          ((fun (S : Fin 1 → Fin 2) (_ : Fin 1) => S 0) x.1 x.2) -
        empiricalRisk (fun (w z : Fin 2) => if w = z then (0 : ℝ) else 1) x.1
          ((fun (S : Fin 1 → Fin 2) (_ : Fin 1) => S 0) x.1 x.2)) = 1 / 2 - 0 := by
      rintro ⟨S, r⟩
      rw [hrisk S r, hemp S r]
    calc (∫ x : (Fin 1 → Fin 2) × Fin 1,
        (risk (fun (w z : Fin 2) => if w = z then (0 : ℝ) else 1) (uniformOn Set.univ)
          ((fun (S : Fin 1 → Fin 2) (_ : Fin 1) => S 0) x.1 x.2) -
        empiricalRisk (fun (w z : Fin 2) => if w = z then (0 : ℝ) else 1) x.1
          ((fun (S : Fin 1 → Fin 2) (_ : Fin 1) => S 0) x.1 x.2))
        ∂((Measure.pi fun _ : Fin 1 => (uniformOn Set.univ)).prod (uniformOn Set.univ))) =
          ∫ _, ((1 / 2 : ℝ) - 0)
          ∂((Measure.pi fun _ : Fin 1 => (uniformOn Set.univ)).prod (uniformOn Set.univ)) :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = 1 / 2 := by
        have hconst : ∫ _ : (Fin 1 → Fin 2) × Fin 1, ((1 / 2 : ℝ) - 0)
            ∂((Measure.pi fun _ : Fin 1 => (uniformOn Set.univ)).prod
              (uniformOn Set.univ)) =
            (((Measure.pi fun _ : Fin 1 => (uniformOn Set.univ)).prod
              (uniformOn Set.univ)).real Set.univ) • ((1 / 2 : ℝ) - 0) :=
          integral_const _
        rw [hconst]
        have h1 : (((Measure.pi fun _ : Fin 1 => (uniformOn (Set.univ : Set (Fin 2)))).prod
            (uniformOn (Set.univ : Set (Fin 1)))).real
            (Set.univ : Set ((Fin 1 → Fin 2) × Fin 1))) = 1 := by
          rw [measureReal_def]
          simp
        rw [h1, one_smul]
        norm_num
  refine ⟨hgap, ?_⟩
  intro hstab
  let ν : Measure (Fin 2) := uniformOn Set.univ
  let ρ : Measure (Fin 1) := uniformOn Set.univ
  let μ := (Measure.pi fun _ : Fin 1 => ν).prod (ν.prod (ρ.prod ρ))
  let replaced : (Fin 1 → Fin 2) × Fin 2 × Fin 1 × Fin 1 → ℝ :=
    fun (S, z', i, _) => if Function.update S i z' 0 = S i then 0 else 1
  have hreplaced : Integrable replaced μ := by
    apply Integrable.of_bound (measurable_of_finite replaced).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun ⟨S, z', i, r⟩ => by
      change ‖(if Function.update S i z' 0 = S i then (0 : ℝ) else 1)‖ ≤ 1
      split <;> simp
  have horiginal : Integrable (fun (x : (Fin 1 → Fin 2) × Fin 2 × Fin 1 × Fin 1) =>
      if x.1 0 = x.1 x.2.2.1 then (0 : ℝ) else 1) μ := by
    convert (integrable_const (μ := μ) (0 : ℝ)) using 1
    ext x
    simp [Subsingleton.elim (0 : Fin 1) x.2.2.1]
  have hle := IsOnAverageReplaceOneStable.integral_risk_sub_empiricalRisk_le hstab ν
    hreplaced horiginal
  rw [hgap] at hle
  norm_num at hle

-- Memorizing a finite sample from the unit interval has empirical risk 0 and
-- risk 1, hence expected gap 1: a fresh point almost surely misses the sample,
-- so stability below rate 1 fails.
example {m : ℕ} [NeZero m] : (∫ x : (Fin m → ↥unitInterval) × Fin 1,
      (risk (fun (F : Finset ↥unitInterval) (z : ↥unitInterval) =>
        if z ∈ F then (0 : ℝ) else 1) volume
        ((fun (S : Fin m → ↥unitInterval) (_ : Fin 1) =>
          Finset.image S Finset.univ) x.1 x.2) -
      empiricalRisk (fun (F : Finset ↥unitInterval) (z : ↥unitInterval) =>
        if z ∈ F then (0 : ℝ) else 1) x.1
        ((fun (S : Fin m → ↥unitInterval) (_ : Fin 1) =>
          Finset.image S Finset.univ) x.1 x.2))
      ∂((Measure.pi fun _ : Fin m => (volume : Measure ↥unitInterval)).prod
        (uniformOn Set.univ))) = 1 ∧
    ∀ ε : ℝ, ε < 1 →
      ¬ IsOnAverageReplaceOneStable
        (fun (F : Finset ↥unitInterval) (z : ↥unitInterval) =>
          if z ∈ F then (0 : ℝ) else 1)
        (fun (S : Fin m → ↥unitInterval) (_ : Fin 1) =>
          Finset.image S Finset.univ) (uniformOn Set.univ) ε := by
  have hemp : ∀ S : Fin m → ↥unitInterval, ∀ r : Fin 1,
      empiricalRisk (fun (F : Finset ↥unitInterval) (z : ↥unitInterval) =>
        if z ∈ F then (0 : ℝ) else 1) S
        ((fun (S : Fin m → ↥unitInterval) (_ : Fin 1) =>
          Finset.image S Finset.univ) S r) = 0 := by
    intro S r
    change (1 / (m : ℝ)) * ∑ i,
      (if S i ∈ Finset.image S Finset.univ then (0 : ℝ) else 1) = 0
    have hmem : ∀ i : Fin m, S i ∈ Finset.image S Finset.univ :=
      fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [Finset.sum_eq_zero (fun i _ => ite_eq_left (hmem i)), mul_zero]
  have hrisk : ∀ S : Fin m → ↥unitInterval, ∀ r : Fin 1,
      risk (fun (F : Finset ↥unitInterval) (z : ↥unitInterval) =>
        if z ∈ F then (0 : ℝ) else 1) volume
        ((fun (S : Fin m → ↥unitInterval) (_ : Fin 1) =>
          Finset.image S Finset.univ) S r) = 1 := by
    intro S r
    change (∫ z : ↥unitInterval,
      (if z ∈ Finset.image S Finset.univ then (0 : ℝ) else 1) ∂volume) = 1
    have hae : ∀ᵐ z : ↥unitInterval ∂volume,
        z ∉ (↑(Finset.image S Finset.univ) : Set ↥unitInterval) :=
      Set.Countable.ae_notMem (Finset.image S Finset.univ).finite_toSet.countable volume
    have hEq : ∀ᵐ z : ↥unitInterval ∂volume,
        (if z ∈ Finset.image S Finset.univ then (0 : ℝ) else 1) = 1 := by
      filter_upwards [hae] with z hz
      simp only [Finset.mem_coe] at hz
      exact ite_eq_right hz
    calc (∫ z : ↥unitInterval,
        (if z ∈ Finset.image S Finset.univ then (0 : ℝ) else 1) ∂volume)
        = ∫ _ : ↥unitInterval, (1 : ℝ) ∂volume := integral_congr_ae hEq
      _ = 1 := by
        have hconst : ∫ _ : ↥unitInterval, (1 : ℝ) ∂volume =
            (volume : Measure ↥unitInterval).real Set.univ • (1 : ℝ) :=
          integral_const _
        rw [hconst]
        have h1 : (volume : Measure ↥unitInterval).real Set.univ = 1 := by
          rw [measureReal_def]
          simp
        rw [h1, one_smul]
  have hpt : ∀ x : (Fin m → ↥unitInterval) × Fin 1,
      (risk (fun (F : Finset ↥unitInterval) (z : ↥unitInterval) =>
        if z ∈ F then (0 : ℝ) else 1) volume
        ((fun (S : Fin m → ↥unitInterval) (_ : Fin 1) =>
          Finset.image S Finset.univ) x.1 x.2) -
      empiricalRisk (fun (F : Finset ↥unitInterval) (z : ↥unitInterval) =>
        if z ∈ F then (0 : ℝ) else 1) x.1
        ((fun (S : Fin m → ↥unitInterval) (_ : Fin 1) =>
          Finset.image S Finset.univ) x.1 x.2)) = 1 - 0 := by
    rintro ⟨S, r⟩
    rw [hrisk S r, hemp S r]
  have hgap : (∫ x : (Fin m → ↥unitInterval) × Fin 1,
      (risk (fun (F : Finset ↥unitInterval) (z : ↥unitInterval) =>
        if z ∈ F then (0 : ℝ) else 1) volume
        ((fun (S : Fin m → ↥unitInterval) (_ : Fin 1) =>
          Finset.image S Finset.univ) x.1 x.2) -
      empiricalRisk (fun (F : Finset ↥unitInterval) (z : ↥unitInterval) =>
        if z ∈ F then (0 : ℝ) else 1) x.1
        ((fun (S : Fin m → ↥unitInterval) (_ : Fin 1) =>
          Finset.image S Finset.univ) x.1 x.2))
      ∂((Measure.pi fun _ : Fin m => (volume : Measure ↥unitInterval)).prod
        (uniformOn Set.univ))) = 1 := by
    calc (∫ x : (Fin m → ↥unitInterval) × Fin 1,
        (risk (fun (F : Finset ↥unitInterval) (z : ↥unitInterval) =>
          if z ∈ F then (0 : ℝ) else 1) volume
          ((fun (S : Fin m → ↥unitInterval) (_ : Fin 1) =>
            Finset.image S Finset.univ) x.1 x.2) -
        empiricalRisk (fun (F : Finset ↥unitInterval) (z : ↥unitInterval) =>
          if z ∈ F then (0 : ℝ) else 1) x.1
          ((fun (S : Fin m → ↥unitInterval) (_ : Fin 1) =>
            Finset.image S Finset.univ) x.1 x.2))
        ∂((Measure.pi fun _ : Fin m => (volume : Measure ↥unitInterval)).prod
          (uniformOn Set.univ))) =
          ∫ _ : (Fin m → ↥unitInterval) × Fin 1, ((1 : ℝ) - 0)
          ∂((Measure.pi fun _ : Fin m => (volume : Measure ↥unitInterval)).prod
            (uniformOn Set.univ)) :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = 1 := by
        have hconst : ∫ _ : (Fin m → ↥unitInterval) × Fin 1, ((1 : ℝ) - 0)
            ∂((Measure.pi fun _ : Fin m => (volume : Measure ↥unitInterval)).prod
              (uniformOn Set.univ)) =
            (((Measure.pi fun _ : Fin m => (volume : Measure ↥unitInterval)).prod
              (uniformOn Set.univ)).real Set.univ) • ((1 : ℝ) - 0) :=
          integral_const _
        rw [hconst]
        have h1 : (((Measure.pi fun _ : Fin m => (volume : Measure ↥unitInterval)).prod
            (uniformOn Set.univ)).real
            (Set.univ : Set ((Fin m → ↥unitInterval) × Fin 1))) = 1 := by
          rw [measureReal_def]
          simp
        rw [h1, one_smul]
        norm_num
  refine ⟨hgap, ?_⟩
  intro ε hε hstab
  let ν : Measure ↥unitInterval := volume
  let ρ : Measure (Fin 1) := uniformOn Set.univ
  let μ := (Measure.pi fun _ : Fin m => ν).prod
    (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))
  let replaced : (Fin m → ↥unitInterval) × ↥unitInterval × Fin m × Fin 1 → ℝ :=
    fun (S, z', i, _) =>
      if S i ∈ Finset.image (Function.update S i z') Finset.univ then (0 : ℝ) else 1
  have hIdx : Measurable
      (fun (x : (Fin m → ↥unitInterval) × ↥unitInterval × Fin m × Fin 1) => x.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hEv : ∀ k : Fin m, Measurable
      (fun (x : (Fin m → ↥unitInterval) × ↥unitInterval × Fin m × Fin 1) => x.1 k) :=
    fun k => (measurable_pi_apply k).comp measurable_fst
  have hUpd : ∀ k j : Fin m, Measurable
      (fun (x : (Fin m → ↥unitInterval) × ↥unitInterval × Fin m × Fin 1) =>
        Function.update x.1 k x.2.1 j) :=
    fun k j => (measurable_pi_apply j).comp
      ((measurable_update' (a := k)).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hset : MeasurableSet
      {x : (Fin m → ↥unitInterval) × ↥unitInterval × Fin m × Fin 1 |
        x.1 x.2.2.1 ∈ Finset.image (Function.update x.1 x.2.2.1 x.2.1) Finset.univ} := by
    have hEq : {x : (Fin m → ↥unitInterval) × ↥unitInterval × Fin m × Fin 1 |
          x.1 x.2.2.1 ∈ Finset.image (Function.update x.1 x.2.2.1 x.2.1) Finset.univ} =
        ⋃ k : Fin m, ({x : (Fin m → ↥unitInterval) × ↥unitInterval × Fin m × Fin 1 |
          x.2.2.1 = k} ∩
          ⋃ j : Fin m, {x : (Fin m → ↥unitInterval) × ↥unitInterval × Fin m × Fin 1 |
            Function.update x.1 k x.2.1 j = x.1 k}) := by
      ext ⟨S, z', i, r⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨i, rfl, j, hj⟩
      · rintro ⟨k, rfl, j, hj⟩
        exact ⟨j, hj⟩
    rw [hEq]
    refine MeasurableSet.iUnion fun k => ?_
    refine ((measurableSet_singleton k).preimage hIdx).inter ?_
    exact MeasurableSet.iUnion fun j => measurableSet_eq_fun (hUpd k j) (hEv k)
  have hmeas : Measurable replaced := by
    show Measurable fun (x : (Fin m → ↥unitInterval) × ↥unitInterval × Fin m × Fin 1) =>
      if x.1 x.2.2.1 ∈ Finset.image (Function.update x.1 x.2.2.1 x.2.1) Finset.univ
        then (0 : ℝ) else 1
    exact Measurable.ite hset measurable_const measurable_const
  have hreplaced : Integrable replaced μ := by
    apply Integrable.of_bound hmeas.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun ⟨S, z', i, r⟩ => by
      change ‖(if S i ∈ Finset.image (Function.update S i z') Finset.univ
        then (0 : ℝ) else 1)‖ ≤ 1
      split <;> simp
  have horiginal : Integrable
      (fun (x : (Fin m → ↥unitInterval) × ↥unitInterval × Fin m × Fin 1) =>
        if x.1 x.2.2.1 ∈ Finset.image x.1 Finset.univ then (0 : ℝ) else 1) μ := by
    convert (integrable_const (μ := μ) (0 : ℝ)) using 1
    ext x
    exact ite_eq_left (Finset.mem_image.mpr ⟨x.2.2.1, Finset.mem_univ _, rfl⟩)
  have hle := IsOnAverageReplaceOneStable.integral_risk_sub_empiricalRisk_le hstab ν
    hreplaced horiginal
  rw [hgap] at hle
  exact (not_le_of_gt hε) hle

#print axioms map_update_eval_prod_pi
#print axioms integral_risk_sub_empiricalRisk_eq
#print axioms IsOnAverageReplaceOneStable.integral_risk_sub_empiricalRisk_le

end CSLibExt.MachineLearning.GeneralizationBounds

