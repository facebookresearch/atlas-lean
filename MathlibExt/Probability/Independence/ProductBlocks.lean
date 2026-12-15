/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Events on disjoint blocks of coordinates, and a second-moment count bound

Under a product `Measure.pi μ` of probability measures, the coordinates are independent
(`ProbabilityTheory.iIndepFun_pi`), so events that only look at disjoint blocks of coordinates
are independent. This file records that consequence for events given as sets of points of a
countable type, the probability that a block of coordinates takes a given value, and the
second-moment (Chebyshev) bound for the number of events of a finite family that occur.

## Main results

* `MeasureTheory.Measure.pi_inter_eq_mul_of_dependsOn`: events determined by disjoint blocks of
  coordinates are independent under a product of probability measures.
* `MeasureTheory.Measure.pi_setOf_forall_mem_eq`: the probability that every coordinate in a
  finite set takes a given value is the product of the masses of that value.
* `ProbabilityTheory.measureReal_card_filter_lt_le`: if the events `F i`, `i ∈ S`, satisfy
  `P (F i ∩ F j) ≤ c P (F i) P (F j)` for `i ≠ j`, then fewer than `K₀ < μ = ∑ P (F i)` of them
  occur with probability at most `(μ + (c - 1) μ²) / (μ - K₀)²`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace MeasureTheory.Measure

variable {ι β : Type*} [Fintype ι] [MeasurableSpace β]

/-- **Events determined by disjoint blocks of coordinates are independent.** Let `μ i` be
probability measures on a countable type `β` with measurable singletons, and let `s` and `t` be
disjoint finite sets of coordinates. If membership in `A` depends only on the coordinates in `s`
and membership in `B` only on the coordinates in `t`, then under the product measure
`Measure.pi μ (A ∩ B) = Measure.pi μ A * Measure.pi μ B`. -/
theorem pi_inter_eq_mul_of_dependsOn [Countable β] [MeasurableSingletonClass β]
    (μ : ι → Measure β) [∀ i, IsProbabilityMeasure (μ i)] {s t : Finset ι} (hst : Disjoint s t)
    {A B : Set (ι → β)}
    (hA : ∀ w w' : ι → β, (∀ i ∈ s, w i = w' i) → w ∈ A → w' ∈ A)
    (hB : ∀ w w' : ι → β, (∀ i ∈ t, w i = w' i) → w ∈ B → w' ∈ B) :
    Measure.pi μ (A ∩ B) = Measure.pi μ A * Measure.pi μ B := by
  set rs : (ι → β) → (s → β) := fun w i => w i
  set rt : (ι → β) → (t → β) := fun w i => w i
  have hA' : A = rs ⁻¹' (rs '' A) := by
    ext w
    refine ⟨fun h => ⟨w, h, rfl⟩, ?_⟩
    rintro ⟨w₀, hw₀, he⟩
    exact hA w₀ w (fun i hi => congrFun he ⟨i, hi⟩) hw₀
  have hB' : B = rt ⁻¹' (rt '' B) := by
    ext w
    refine ⟨fun h => ⟨w, h, rfl⟩, ?_⟩
    rintro ⟨w₀, hw₀, he⟩
    exact hB w₀ w (fun i hi => congrFun he ⟨i, hi⟩) hw₀
  have hind : iIndepFun (fun i (w : ι → β) => w i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have h := hind.indepFun_finset s t hst (fun i => measurable_pi_apply i)
  rw [hA', hB']
  exact h.measure_inter_preimage_eq_mul _ _
    (Set.Countable.measurableSet (Set.to_countable _))
    (Set.Countable.measurableSet (Set.to_countable _))

/-- **A block of coordinates taking a given value.** Under a product of probability measures
`μ i` on a type with measurable singletons, the probability that every coordinate in a finite
set `s` equals `c` is `∏_{e ∈ s} μ e {c}`. -/
theorem pi_setOf_forall_mem_eq [MeasurableSingletonClass β] (μ : ι → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] (s : Finset ι) (c : β) :
    Measure.pi μ {w | ∀ e ∈ s, w e = c} = ∏ e ∈ s, μ e {c} := by
  classical
  have hset : {w : ι → β | ∀ e ∈ s, w e = c} =
      Set.univ.pi (fun e => if e ∈ s then ({c} : Set β) else Set.univ) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h e
      split_ifs with he
      · exact h e he
      · trivial
    · intro h e he
      simpa [he] using h e
  rw [hset, Measure.pi_pi]
  simp only [apply_ite, measure_univ]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

end MeasureTheory.Measure

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

open Classical in
/-- **Second-moment bound for the number of events that occur.** Let `F i`, `i ∈ S`, be
measurable events with `P (F i ∩ F j) ≤ c P (F i) P (F j)` whenever `i ≠ j`, for some `c ≥ 0`,
and let `μ = ∑_{i ∈ S} P (F i)`. If `K₀ < μ`, then fewer than `K₀` of the events occur with
probability at most `(μ + (c - 1) μ²) / (μ - K₀)²`. -/
theorem measureReal_card_filter_lt_le (S : Finset ι) (F : ι → Set Ω)
    (hF : ∀ i, MeasurableSet (F i)) {c : ℝ} (hc : 0 ≤ c)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → P.real (F i ∩ F j) ≤ c * (P.real (F i) * P.real (F j)))
    (K₀ : ℕ) (hμ : (K₀ : ℝ) < ∑ i ∈ S, P.real (F i)) :
    P.real {ω | (S.filter (fun i => ω ∈ F i)).card < K₀} ≤
      ((∑ i ∈ S, P.real (F i)) + (c - 1) * (∑ i ∈ S, P.real (F i)) ^ 2) /
        ((∑ i ∈ S, P.real (F i)) - K₀) ^ 2 := by
  classical
  set μ := ∑ i ∈ S, P.real (F i) with hμdef
  set Z : Ω → ℝ := fun ω => ∑ i ∈ S, (F i).indicator (fun _ => (1 : ℝ)) ω with hZdef
  have hZcard : ∀ ω, Z ω = (S.filter (fun i => ω ∈ F i)).card := by
    intro ω
    simp only [hZdef, Set.indicator_apply]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hind_meas : ∀ i, Measurable ((F i).indicator (fun _ : Ω => (1 : ℝ))) :=
    fun i => measurable_const.indicator (hF i)
  have hZmeas : Measurable Z := Finset.measurable_sum S (fun i _ => hind_meas i)
  have hZbdd : ∀ ω, ‖Z ω‖ ≤ S.card := by
    intro ω
    rw [hZcard, Real.norm_natCast]
    exact_mod_cast Finset.card_filter_le _ _
  have hZL2 : MemLp Z 2 P := memLp_of_bounded (Filter.Eventually.of_forall
    (fun ω => (abs_le.mp (by simpa [Real.norm_eq_abs] using hZbdd ω))))
    hZmeas.aestronglyMeasurable 2
  have hint : ∀ i, Integrable ((F i).indicator (fun _ : Ω => (1 : ℝ))) P :=
    fun i => (integrable_const (1 : ℝ)).indicator (hF i)
  have hEZ : P[Z] = μ := by
    simp only [hZdef]
    rw [integral_finsetSum _ (fun i _ => hint i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_indicator_one (hF i)
  have hZsq : ∀ ω, Z ω ^ 2 = ∑ i ∈ S, ∑ j ∈ S, (F i ∩ F j).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    simp only [hZdef, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Set.indicator_apply, Set.mem_inter_iff]
    split_ifs <;> simp_all
  have hEZ2 : P[Z ^ 2] = ∑ i ∈ S, ∑ j ∈ S, P.real (F i ∩ F j) := by
    have : (Z ^ 2) = fun ω => ∑ i ∈ S, ∑ j ∈ S, (F i ∩ F j).indicator (fun _ => (1 : ℝ)) ω := by
      funext ω; simp only [Pi.pow_apply]; exact hZsq ω
    rw [this, integral_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => (integrable_const (1 : ℝ)).indicator ((hF i).inter (hF j))))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => (integrable_const (1 : ℝ)).indicator
      ((hF i).inter (hF j)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact integral_indicator_one ((hF i).inter (hF j))
  have hEZ2le : P[Z ^ 2] ≤ μ + c * μ ^ 2 := by
    rw [hEZ2]
    have hrow : ∀ i ∈ S, ∑ j ∈ S, P.real (F i ∩ F j) ≤
        P.real (F i) + ∑ j ∈ S, c * (P.real (F i) * P.real (F j)) := by
      intro i hi
      rw [← Finset.add_sum_erase S _ hi, Set.inter_self]
      gcongr
      calc ∑ j ∈ S.erase i, P.real (F i ∩ F j)
          ≤ ∑ j ∈ S.erase i, c * (P.real (F i) * P.real (F j)) :=
            Finset.sum_le_sum fun j hj => hpair i hi j (Finset.mem_of_mem_erase hj)
              (Finset.ne_of_mem_erase hj).symm
        _ ≤ ∑ j ∈ S, c * (P.real (F i) * P.real (F j)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i S)
              (fun j _ _ => mul_nonneg hc (mul_nonneg measureReal_nonneg measureReal_nonneg))
    calc ∑ i ∈ S, ∑ j ∈ S, P.real (F i ∩ F j)
        ≤ ∑ i ∈ S, (P.real (F i) + ∑ j ∈ S, c * (P.real (F i) * P.real (F j))) :=
          Finset.sum_le_sum hrow
      _ = μ + c * μ ^ 2 := by
          rw [Finset.sum_add_distrib, hμdef, sq, Finset.sum_mul_sum, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  have hvar : variance Z P ≤ μ + (c - 1) * μ ^ 2 := by
    rw [variance_eq_sub hZL2, hEZ]
    linarith
  have hpos : 0 < μ - K₀ := by linarith
  have hsub : {ω | (S.filter (fun i => ω ∈ F i)).card < K₀} ⊆
      {ω | μ - K₀ ≤ |Z ω - P[Z]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hEZ, hZcard]
    have : ((S.filter (fun i => ω ∈ F i)).card : ℝ) < K₀ := by exact_mod_cast hω
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  have hcheb := meas_ge_le_variance_div_sq hZL2 hpos
  calc P.real {ω | (S.filter (fun i => ω ∈ F i)).card < K₀}
      ≤ P.real {ω | μ - K₀ ≤ |Z ω - P[Z]|} := measureReal_mono hsub
    _ ≤ variance Z P / (μ - K₀) ^ 2 := by
        rw [measureReal_def]
        refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
          hcheb
    _ ≤ (μ + (c - 1) * μ ^ 2) / (μ - K₀) ^ 2 := by
        gcongr

end ProbabilityTheory
