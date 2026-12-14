/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.PoissonRandomMeasure
import MathlibExt.Probability.Process.PoissonPointProcess
import MathlibExt.Probability.Distributions.PoissonKernel
import MathlibExt.Probability.Independence.SequenceConsequences
import Mathlib.Probability.Independence.InfinitePi

/-! # A Poisson random measure of infinite total intensity -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

-- Give each natural-number site its own independent unit-rate Poisson multiplicity.
private abbrev Ω := ℕ → ℕ
private noncomputable abbrev P := Measure.infinitePi (fun _ : ℕ ↦ poissonMeasure 1)
private noncomputable abbrev mass (ω : Ω) : Measure ℕ :=
  Measure.sum fun i ↦ (ω i : ℝ≥0) • Measure.dirac i

private lemma mass_apply (ω : Ω) (A : Set ℕ) : mass ω A = ∑' i : A, (ω i : ℝ≥0∞) := by
  classical
  rw [mass, Measure.sum_apply _ (.of_discrete), tsum_subtype A (fun i ↦ (ω i : ℝ≥0∞))]
  apply tsum_congr; intro i; by_cases h : i ∈ A <;> simp [Measure.dirac_apply', Set.indicator, h]

private lemma coords : iIndepFun (fun i (ω : Ω) ↦ ω i) P :=
  iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℕ) ↦ x) fun _ ↦ measurable_id

private lemma finite_law (A : Set ℕ) (hA : Measure.count A < ∞) :
    HasLaw (fun ω ↦ mass ω A) ((poissonMeasure (Measure.count A).toNNReal).map
      (Nat.cast : ℕ → ℝ≥0∞)) P := by
  classical
  have hfin : A.Finite := Measure.count_apply_lt_top.mp hA
  let s := hfin.toFinset
  have hcoord (i : ℕ) : HasLaw (fun ω : Ω ↦ ω i) (poissonMeasure 1) P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ poissonMeasure 1) i).hasLaw
  have hl := coords.hasLaw_sum_poissonMeasure hcoord s
  have he : (Measure.count A).toNNReal = (s.card : ℝ≥0) := by
    simp [Measure.count_apply_finite A hfin, s]
  rw [he]; apply HasLaw.congr (Y := fun ω ↦ mass ω A) ((hasLaw_map (measurable_of_countable
    (Nat.cast : ℕ → ℝ≥0∞)).aemeasurable).fun_comp (by simpa using hl))
  apply Filter.Eventually.of_forall; intro ω
  have hc : (s : Set ℕ) = A := hfin.coe_toFinset
  change mass ω A = _; rw [← hc, mass_apply]
  exact (s.tsum_subtype (fun i ↦ (ω i : ℝ≥0∞))).trans (by simp [Finset.sum_apply])

private lemma independent_blocks (k : ℕ) (A : Fin k → Set ℕ)
    (hd : Pairwise fun i j ↦ Disjoint (A i) (A j)) : iIndepFun (fun i ω ↦ mass ω (A i)) P := by
  have hb : iIndepFun (fun i (ω : Ω) (j : A i) ↦ ω j) P := by
    rw [iIndepFun_iff_iIndep]; convert CDIS.iIndep_biSup_of_pairwise_disjoint
      (fun j : ℕ ↦ (measurable_pi_apply j).comap_le) coords.iIndep hd using 1
    funext i
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    exact (iSup_subtype' (p := fun j ↦ j ∈ A i)
      (f := fun j _ ↦ MeasurableSpace.comap (fun ω : Ω ↦ ω j) inferInstance)).symm
  simp_rw [mass_apply]; exact hb.comp (fun i (x : A i → ℕ) ↦ ∑' j, (x j : ℝ≥0∞))
    fun i ↦ Measurable.tsum fun j ↦ (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
      (measurable_pi_apply j)

private lemma is_poisson : (IsPoissonRandomMeasure.{0,0,0} Measure.count P).val mass := by
  refine ⟨Measure.measurable_of_measurable_coe _ (fun A _ ↦ ?_), fun ω ↦ ?_,
    fun A _ hA ↦ finite_law A hA, fun k A _ ↦ independent_blocks k A⟩
  · simp_rw [mass_apply]; exact Measurable.tsum fun i ↦
      (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp (measurable_pi_apply i.val)
  · refine ⟨ℕ, inferInstance, fun i ↦ (ω i : ℝ≥0) • Measure.dirac i, fun _ ↦ inferInstance,
      fun i A hA ↦ ?_, rfl⟩
    classical
    by_cases h : i ∈ A
    · exact ⟨ω i, by simp [Measure.dirac_apply' i hA, h]⟩
    · exact ⟨0, by simp [Measure.dirac_apply' i hA, h]⟩

-- Every individual multiplicity is finite, yet on each infinite set the total is infinite a.s.
example (A : Set ℕ) (hA : A.Infinite) :
    (∀ ω i, mass ω {i} = (ω i : ℝ≥0∞)) ∧ ∀ᵐ ω ∂P, mass ω A = ∞ := by
  refine ⟨fun ω i ↦ ?_, ((IsPoissonRandomMeasure.{0,0,0} Measure.count P).property mass).mp
    is_poisson |>.2.2.2.1 A .of_discrete (Measure.count_apply_eq_top.mpr hA)⟩
  rw [show ({i} : Set ℕ) = ↑({i} : Finset ℕ) by simp, mass_apply]
  exact (({i} : Finset ℕ).tsum_subtype (fun j ↦ (ω j : ℝ≥0∞))).trans (by simp)

-- A finite-configuration realization of the Poisson point-process law satisfies the predicate.
-- The realization hypothesis is pointwise, not merely an assertion about a distribution.
open MathlibExt.Probability.PoissonPointProcess in
example {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Measure E) (hN : Measurable N)
    (law : HasLaw N (poissonPointProcess μ) P)
    (counting : ∀ ω, ∃ (n : ℕ) (x : Fin n → E), N ω = countingMeasure x) :
    (IsPoissonRandomMeasure.{_, _, 0} μ P).val N := by
  classical
  let counts (B : Set E) := (poissonMeasure (μ B).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)
  have marginal (B : Set E) (hB : MeasurableSet B) : HasLaw (fun ω ↦ N ω B) (counts B) P :=
    (show HasLaw (fun η : Measure E ↦ η B) (counts B) (poissonPointProcess μ) from
      ⟨(Measure.measurable_coe hB).aemeasurable, map_apply_eq_poissonMeasure μ hB⟩).fun_comp law
  apply ((IsPoissonRandomMeasure.{_, _, 0} μ P).property N).mpr
  refine ⟨fun B hB ↦ (Measure.measurable_coe hB).comp hN, ?_, fun B hB _ ↦ marginal B hB,
    fun A _ hA ↦ (measure_ne_top μ A hA).elim, ?_⟩
  · intro ω; obtain ⟨n, x, hx⟩ := counting ω
    refine ⟨Fin n, inferInstance, fun i ↦ Measure.dirac (x i), fun _ ↦ inferInstance, ?_, ?_⟩
    · intro i A hA; by_cases ha : x i ∈ A
      · exact ⟨1, by simp [Measure.dirac_apply' _ hA, ha]⟩
      · exact ⟨0, by simp [Measure.dirac_apply' _ hA, ha]⟩
    · simpa [countingMeasure, Measure.sum_fintype] using hx
  · intro k A hA hd
    apply (iIndepFun_iff_hasLaw_pi_pi (fun i ↦ marginal (A i) (hA i))).mpr
    have joint : HasLaw (fun (η : Measure E) i ↦ η (A i)) (Measure.pi fun i ↦ counts (A i))
        (poissonPointProcess μ) :=
      ⟨(Measurable.of_eval fun i ↦ Measure.measurable_coe (hA i)).aemeasurable,
        map_apply_pi μ A hA hd⟩
    exact joint.fun_comp law
