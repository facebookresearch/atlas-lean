/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonDeterministicShift
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.ProductMeasure

/-! # The joint law of a Poisson path before and after a fixed clock reading -/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace ProbabilityTheory

private structure TimeGrid where
  times : Finset ℝ≥0
  zero_mem : 0 ∈ times

namespace TimeGrid

private lemma card_pos (G : TimeGrid) : 0 < G.times.card :=
  Finset.card_pos.mpr ⟨0, G.zero_mem⟩

private noncomputable def position (G : TimeGrid) (t : G.times) : Fin G.times.card :=
  (G.times.orderIsoOfFin rfl).symm t

private noncomputable def time (G : TimeGrid) (j : ℕ) : ℝ≥0 :=
  (G.times.orderIsoOfFin rfl ⟨min j (G.times.card - 1),
    (min_le_right _ _).trans_lt (Nat.sub_lt G.card_pos (by decide))⟩).val

private lemma time_mono (G : TimeGrid) : Monotone G.time := by
  intro i j hij
  apply Subtype.coe_le_coe.mpr
  apply (G.times.orderIsoOfFin rfl).monotone
  exact min_le_min_right _ hij

private lemma time_position (G : TimeGrid) (t : G.times) : G.time (G.position t) = t := by
  unfold time
  have hval : min (G.position t).val (G.times.card - 1) = (G.position t).val :=
    min_eq_left (Nat.le_sub_one_of_lt (G.position t).isLt)
  have hl : min (G.position t).val (G.times.card - 1) < G.times.card :=
    (min_le_right _ _).trans_lt (Nat.sub_lt G.card_pos (by decide))
  have he : (⟨_, hl⟩ : Fin G.times.card) = G.position t := Fin.ext hval
  change ((G.times.orderIsoOfFin rfl) ⟨min (G.position t).val (G.times.card - 1), _⟩).val = t.val
  rw [he]
  exact congrArg Subtype.val ((G.times.orderIsoOfFin rfl).apply_symm_apply t)

private lemma position_mono (G : TimeGrid) : Monotone G.position :=
  (G.times.orderIsoOfFin rfl).symm.monotone

private lemma time_zero (G : TimeGrid) : G.time 0 = 0 := by
  have h := G.time_mono (Nat.zero_le (G.position ⟨0, G.zero_mem⟩).val)
  rw [G.time_position] at h
  exact le_antisymm h zero_le

-- Telescope a block of nondecreasing natural-valued counts without truncation loss.
private lemma sum_Ico_sub_eq {w : ℕ → ℕ} (hw : Monotone w) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (w (j + 1) - w j) = w b - w a := by
  have h := Finset.sum_range_add_sum_Ico (fun j ↦ w (j + 1) - w j) hab
  rw [Finset.sum_range_tsub hw, Finset.sum_range_tsub hw] at h
  have ha := hw (Nat.zero_le a)
  have hb := hw hab
  omega

end TimeGrid

private lemma indep_before_after_finite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonProcess N r P)
    (hm : ∀ t, Measurable (N t)) (s : ℝ≥0) (A B : Finset ℝ≥0) :
    IndepFun (fun ω (t : A) ↦ N (min s t.val) ω)
      (fun ω (t : B) ↦ N (s + t.val) ω - N s ω) P := by
  classical
  let U := insert 0 (insert s (A.image (min s) ∪ B.image (fun t ↦ s + t)))
  let G : TimeGrid := ⟨U, Finset.mem_insert_self _ _⟩
  let pivot : G.times := ⟨s, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  let past (t : A) : G.times :=
    ⟨min s t.val, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ t.property)))⟩
  let future (t : B) : G.times :=
    ⟨s + t.val, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ t.property)))⟩
  let p := (G.position pivot).val
  let S := Finset.range p
  let T := Finset.Ico p G.times.card
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun j hj hk ↦
    (Finset.mem_range.mp hj).not_ge (Finset.mem_Ico.mp hk).1
  have hA (t : A) : (G.position (past t)).val ≤ p :=
    G.position_mono (show min s t.val ≤ s from min_le_left ..)
  have hB (t : B) : p ≤ (G.position (future t)).val :=
    G.position_mono (show s ≤ s + t.val from le_add_of_nonneg_right zero_le)
  let D (j : ℕ) (ω : Ω) := N (G.time (j + 1)) ω - N (G.time j) ω
  have hD : iIndepFun D P := hN.hasIndepIncrements.nat G.time_mono
  have hb := hD.indepFun_finset S T hST (fun j ↦ (hm _).sub (hm _))
  let F (w : S → ℕ) (t : A) : ℕ :=
    ∑ j ∈ Finset.range (G.position (past t)).val, if h : j ∈ S then w ⟨j, h⟩ else 0
  let K (w : T → ℕ) (t : B) : ℕ :=
    ∑ j ∈ Finset.Ico p (G.position (future t)).val, if h : j ∈ T then w ⟨j, h⟩ else 0
  refine (hb.comp (measurable_of_countable F) (measurable_of_countable K)).congr ?_ ?_
  · filter_upwards [hN.ae_zero, hN.ae_monotone] with ω h0 hmono
    funext t
    change F (fun j ↦ D j.val ω) t = N (min s t.val) ω
    calc
      _ = ∑ j ∈ Finset.range (G.position (past t)).val, D j ω := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j ∈ S := Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le (hA t))
        simp [hj']
      _ = N (min s t.val) ω := by
        rw [show (∑ j ∈ Finset.range (G.position (past t)).val, D j ω) =
            N (G.time (G.position (past t))) ω - N (G.time 0) ω from
              Finset.sum_range_tsub (hmono.comp G.time_mono) _]
        rw [G.time_position, G.time_zero, h0, Nat.sub_zero]
  · filter_upwards [hN.ae_monotone] with ω hmono
    funext t
    change K (fun j ↦ D j.val ω) t = N (s + t.val) ω - N s ω
    calc
      _ = ∑ j ∈ Finset.Ico p (G.position (future t)).val, D j ω := by
        apply Finset.sum_congr rfl
        intro j hj
        have hp := Finset.mem_Ico.mp hj
        have hj' : j ∈ T := Finset.mem_Ico.mpr ⟨hp.1, hp.2.trans (G.position (future t)).isLt⟩
        simp [hj']
      _ = N (s + t.val) ω - N s ω := by
        have h := TimeGrid.sum_Ico_sub_eq (hmono.comp G.time_mono) (hB t)
        change (∑ j ∈ Finset.Ico p (G.position (future t)).val, D j ω) =
          N (G.time (G.position (future t))) ω - N (G.time (G.position pivot)) ω at h
        simpa only [G.time_position] using h

/-- **Independence of the entire future Poisson path at a deterministic cut.** For a Poisson
process $N$ with measurable evaluations and a deterministic cut $s$, the past count path
$t\mapsto N(\min(s,t))$ is independent of the whole shifted future path
$t\mapsto N(s+t)-N(s)$. Path spaces here carry the σ-algebras generated by evaluations.

Source: derived here by sorting any finite set of observation times and separating its
independent increment blocks at the cut. -/
theorem IsPoissonProcess.indep_before_after {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonProcess N r P)
    (hm : ∀ t, Measurable (N t)) (s : ℝ≥0) :
    IndepFun (fun ω t ↦ N (min s t) ω)
      (fun ω t ↦ N (s + t) ω - N s ω) P :=
  IndepFun.process_indepFun_process (fun t ↦ hm (min s t)) (fun t ↦ (hm (s + t)).sub (hm s))
    (indep_before_after_finite hN hm s)

private noncomputable def observationGrid (A : Finset ℝ≥0) : TimeGrid :=
  ⟨insert 0 A, Finset.mem_insert_self _ _⟩

private def observationPoint (A : Finset ℝ≥0) (t : A) : (observationGrid A).times :=
  ⟨t.val, Finset.mem_insert_of_mem t.property⟩

private noncomputable def decodeObservations (A : Finset ℝ≥0)
    (w : Fin (observationGrid A).times.card → ℕ) (t : A) : ℕ :=
  ∑ j ∈ Finset.range ((observationGrid A).position (observationPoint A t)).val,
    if hj : j < (observationGrid A).times.card then w ⟨j, hj⟩ else 0

private noncomputable def observationLaw (r : ℝ≥0) (A : Finset ℝ≥0) : Measure (A → ℕ) :=
  let G := observationGrid A
  Measure.map (decodeObservations A)
    (Measure.pi fun j : Fin G.times.card ↦ poissonMeasure (r * (G.time (j.val + 1) - G.time j.val)))

private lemma hasLaw_observations {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonProcess N r P) (A : Finset ℝ≥0) :
    HasLaw (fun ω (t : A) ↦ N t.val ω) (observationLaw r A) P := by
  let G := observationGrid A
  let D (j : ℕ) (ω : Ω) := N (G.time (j + 1)) ω - N (G.time j) ω
  have hD : iIndepFun D P := hN.hasIndepIncrements.nat G.time_mono
  have hl : ∀ j : Fin G.times.card, HasLaw (D j.val)
      (poissonMeasure (r * (G.time (j.val + 1) - G.time j.val))) P :=
    fun j ↦ hN.hasLaw_sub (G.time_mono (Nat.le_succ j.val))
  have hprod := (hD.precomp Fin.val_injective).hasLaw_pi hl
  refine ((hasLaw_map (measurable_of_countable (decodeObservations A)).aemeasurable).comp
    hprod).congr ?_
  filter_upwards [hN.ae_zero, hN.ae_monotone] with ω h0 hmono
  funext t
  change N t.val ω = decodeObservations A (fun j ↦ D j.val ω) t
  unfold decodeObservations
  let u := observationPoint A t
  have he : (∑ j ∈ Finset.range (G.position u).val,
      if hj : j < G.times.card then D j ω else 0) =
      ∑ j ∈ Finset.range (G.position u).val, D j ω := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < G.times.card := (Finset.mem_range.mp hj).trans (G.position u).isLt
    simp [hj']
  rw [he]
  have ht := Finset.sum_range_tsub (hmono.comp G.time_mono) (G.position u).val
  change (∑ j ∈ Finset.range (G.position u).val, D j ω) =
    N (G.time (G.position u)) ω - N (G.time 0) ω at ht
  rw [ht, G.time_position, G.time_zero, h0, Nat.sub_zero]
  rfl

/-- **The path law of a Poisson process is determined by its rate.** Let $N$ be a Poisson
process on a probability space, and $M$ a Poisson process of the same rate on a possibly
different measure space. If both have measurable evaluations, their laws on count paths
with the product σ-algebra agree.

Source: derived here from the common finite-observation laws on the measurable cylinders. -/
theorem IsPoissonProcess.identDistrib_count_path {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} {M : ℝ≥0 → Ω' → ℕ} {r : ℝ≥0}
    (hN : IsPoissonProcess N r P) (hM : IsPoissonProcess M r Q)
    (hn : ∀ t, Measurable (N t)) (hm : ∀ t, Measurable (M t)) :
    IdentDistrib (fun ω t ↦ N t ω) (fun ω t ↦ M t ω) P Q := by
  have hN' : Measurable (fun ω t ↦ N t ω) := Measurable.of_eval hn
  have hM' : Measurable (fun ω t ↦ M t ω) := Measurable.of_eval hm
  refine ⟨hN'.aemeasurable, hM'.aemeasurable, ?_⟩
  refine Measure.ext_of_generateFrom_of_iUnion (measurableCylinders fun _ : ℝ≥0 ↦ ℕ)
    (fun _ ↦ Set.univ) generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    (Set.iUnion_const (ι := ℕ) _) (fun _ ↦ univ_mem_measurableCylinders _)
    (fun _ ↦ measure_ne_top _ _) ?_
  intro S hS
  obtain ⟨A, V, hV, rfl⟩ := (mem_measurableCylinders S).mp hS
  rw [Measure.map_apply hN' (hV.cylinder A), Measure.map_apply hM' (hV.cylinder A)]
  change P ((fun ω (t : A) ↦ N t.val ω) ⁻¹' V) = Q ((fun ω (t : A) ↦ M t.val ω) ⁻¹' V)
  have hNeq := (hasLaw_observations hN A).map_eq
  have hMeq := (hasLaw_observations hM A).map_eq
  rw [← Measure.map_apply (Measurable.of_eval fun t : A ↦ hn t.val) hV,
    ← Measure.map_apply (Measurable.of_eval fun t : A ↦ hm t.val) hV, hNeq, hMeq]

-- Independent paired coordinates with product laws remain independent across the two arrays.
lemma hasLaw_transposed_pi_pairs {ι Ω E F : Type*} [Fintype ι] [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace F] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → E} {Y : ι → Ω → F} {μ : ι → Measure E} {ν : ι → Measure F}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hX : ∀ i, HasLaw (X i) (μ i) P) (hY : ∀ i, HasLaw (Y i) (ν i) P)
    (hXY : ∀ i, IndepFun (X i) (Y i) P)
    (hI : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) :
    HasLaw (fun ω ↦ ((fun i ↦ X i ω), (fun i ↦ Y i ω)))
      ((Measure.pi μ).prod (Measure.pi ν)) P :=
  (measurePreserving_arrowProdEquivProdArrow E F ι μ ν).hasLaw.comp
    (hI.hasLaw_pi fun i ↦ (hXY i).hasLaw_prod (hX i) (hY i))

/-- **Joint future law at a deterministic vector of Poisson clock readings.** For finitely many
independent Poisson count paths with measurable evaluations, cut each coordinate at its own fixed
time. The full array of shifted future paths is independent of the array of observed past paths
and has the product of the original count-path laws. The path σ-algebras are generated by
evaluations.

Source: derived here by splitting each Poisson path at its deterministic cut and regrouping
finite products of the resulting past–future laws. -/
theorem hasLaw_poisson_paths_at_deterministic_cuts {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ι → ℝ≥0 → Ω → ℕ} (r : ι → ℝ≥0)
    (hN : ∀ i, IsPoissonProcess (N i) (r i) P) (hm : ∀ i t, Measurable (N i t))
    (hind : iIndepFun (fun i ω t ↦ N i t ω) P) (s : ι → ℝ≥0) :
    HasLaw
      (fun ω ↦ ((fun i t ↦ N i (min (s i) t) ω),
        (fun i t ↦ N i (s i + t) ω - N i (s i) ω)))
      ((P.map fun ω i t ↦ N i (min (s i) t) ω).prod
        (Measure.pi fun i ↦ P.map fun ω t ↦ N i t ω)) P := by
  let X (i : ι) (ω : Ω) (t : ℝ≥0) := N i (min (s i) t) ω
  let Y (i : ι) (ω : Ω) (t : ℝ≥0) := N i (s i + t) ω - N i (s i) ω
  let μ (i : ι) := P.map (X i)
  let ν (i : ι) := P.map fun ω t ↦ N i t ω
  let (i : ι) : IsProbabilityMeasure (μ i) := inferInstanceAs (IsProbabilityMeasure (P.map (X i)))
  let (i : ι) : IsProbabilityMeasure (ν i) := inferInstanceAs
    (IsProbabilityMeasure (P.map fun ω t ↦ N i t ω))
  have hx (i : ι) : HasLaw (X i) (μ i) P :=
    hasLaw_map ((Measurable.of_eval fun t ↦ hm i (min (s i) t)).aemeasurable)
  have hy (i : ι) : HasLaw (Y i) (ν i) P := by
    have he := (hN i).identDistrib_count_path ((hN i).shift (s i)) (hm i)
      (fun t ↦ (hm i (s i + t)).sub (hm i (s i)))
    exact he.hasLaw (hasLaw_map ((Measurable.of_eval (hm i)).aemeasurable))
  have hpair : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P := by
    let f (i : ι) (w : ℝ≥0 → ℕ) :=
      ((fun t ↦ w (min (s i) t)), (fun t ↦ w (s i + t) - w (s i)))
    exact hind.comp f (fun i ↦
      (Measurable.of_eval fun t ↦ measurable_pi_apply (min (s i) t)).prodMk
        (Measurable.of_eval fun t ↦ (measurable_pi_apply (s i + t)).sub
          (measurable_pi_apply (s i))))
  have hxarray : HasLaw (fun ω i ↦ X i ω) (Measure.pi μ) P :=
    (hpair.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst).hasLaw_pi hx
  have htrans := hasLaw_transposed_pi_pairs hx hy
    (fun i ↦ (hN i).indep_before_after (hm i) (s i)) hpair
  rw [← hxarray.map_eq] at htrans
  exact htrans

end ProbabilityTheory
