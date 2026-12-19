/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.StochasticFoodChain.Model
public import Mathlib
public import Domains.Biology.Ecology.StochasticFoodChain.Equilibrium

/-! ## Part: Basic -/

@[expose] public section

open Domains.Biology.Ecology.StochasticFoodChain

section
open WantedExt.Biology.StochasticFoodChainWanted MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.FoodChainOcc
open FoodChainEq

variable {n : ℕ}

/-! ### Coordinates and the logarithmic drift -/

theorem continuous_coordinate (k : ℕ) : Continuous (fun y : State n => coordinate y k) := by
  unfold coordinate
  split_ifs with h
  · exact continuous_apply _
  · exact continuous_const

theorem measurable_coordinate (k : ℕ) : Measurable (fun y : State n => coordinate y k) :=
  (continuous_coordinate k).measurable

theorem abs_coordinate_le (y : State n) (k : ℕ) : |coordinate y k| ≤ ∑ i, |y i| := by
  unfold coordinate
  split_ifs with h
  · exact Finset.single_le_sum (f := fun i => |y i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ _)
  · simpa using Finset.sum_nonneg (fun i _ => abs_nonneg (y i))

theorem integrable_coordinate {ν : Measure (State n)} (hint : ∀ i : Fin n, Integrable (fun y => y
    i) ν)
    (k : ℕ) : Integrable (fun y : State n => coordinate y k) ν := by
  unfold coordinate
  split_ifs with h
  · exact hint _
  · exact integrable_zero _ _ _

theorem row_coordinate_eq (a : Coefficients n) (k : ℕ) (y : State n) :
    row a k (coordinate y) =
      (if k = 0 then a.selfLimitation * coordinate y 0
        else -coordinate a.efficiency k * coordinate y (k - 1)) +
      coordinate a.attack k * coordinate y (k + 1) := rfl

theorem continuous_row (a : Coefficients n) (k : ℕ) :
    Continuous (fun y : State n => row a k (coordinate y)) := by
  simp only [row_coordinate_eq]
  split_ifs
  · exact ((continuous_coordinate 0).const_mul _).add ((continuous_coordinate _).const_mul _)
  · exact ((continuous_coordinate _).const_mul _).add ((continuous_coordinate _).const_mul _)

theorem continuous_logDrift (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    Continuous (fun y : State n => logDrift a Γ y k) := by
  simp_rw [logDrift_eq_sub_row]
  exact continuous_const.sub (continuous_row a k.val)

theorem measurable_logDrift (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    Measurable (fun y : State n => logDrift a Γ y k) :=
  (continuous_logDrift a Γ k).measurable

/- A uniform affine bound on the logarithmic drift. -/
theorem abs_logDrift_le (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n)
    (y : State n) :
    |logDrift a Γ y k| ≤ |correctedGrowth a Γ k.val| +
      (|a.selfLimitation| + |coordinate a.efficiency k.val| + |coordinate a.attack k.val|) *
        ∑ i, |y i| := by
  rw [logDrift_eq_sub_row, row_coordinate_eq]
  have h1 := abs_coordinate_le y 0
  have h2 := abs_coordinate_le y (k.val - 1)
  have h3 := abs_coordinate_le y (k.val + 1)
  have hS : 0 ≤ ∑ i, |y i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hA := abs_nonneg a.selfLimitation
  have hE := abs_nonneg (coordinate a.efficiency k.val)
  have hC := abs_nonneg (coordinate a.attack k.val)
  split_ifs
  · calc |correctedGrowth a Γ k.val - (a.selfLimitation * coordinate y 0 +
          coordinate a.attack k.val * coordinate y (k.val + 1))|
        ≤ |correctedGrowth a Γ k.val| + (|a.selfLimitation| * |coordinate y 0| +
          |coordinate a.attack k.val| * |coordinate y (k.val + 1)|) := by
          rw [← abs_mul, ← abs_mul]
          exact (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h1 hA, mul_le_mul_of_nonneg_left h3 hC,
          mul_nonneg hE hS]
  · calc |correctedGrowth a Γ k.val - (-coordinate a.efficiency k.val * coordinate y (k.val - 1) +
          coordinate a.attack k.val * coordinate y (k.val + 1))|
        ≤ |correctedGrowth a Γ k.val| + (|coordinate a.efficiency k.val| *
            |coordinate y (k.val - 1)| +
          |coordinate a.attack k.val| * |coordinate y (k.val + 1)|) := by
          rw [← abs_mul, ← abs_mul, ← abs_neg (coordinate a.efficiency k.val * _), ← neg_mul]
          exact (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h2 hE, mul_le_mul_of_nonneg_left h3 hC,
          mul_nonneg hA hS]

theorem integrable_sum_abs {ν : Measure (State n)} (hint : ∀ i : Fin n, Integrable (fun y => y i)
    ν) :
    Integrable (fun y : State n => ∑ i, |y i|) ν :=
  integrable_finsetSum _ fun i _ => (hint i).abs

theorem integrable_logDrift {ν : Measure (State n)} [IsFiniteMeasure ν]
    (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n)
    (hint : ∀ i : Fin n, Integrable (fun y => y i) ν) :
    Integrable (fun y => logDrift a Γ y k) ν := by
  refine Integrable.mono' (g := fun y => |correctedGrowth a Γ k.val| +
      (|a.selfLimitation| + |coordinate a.efficiency k.val| + |coordinate a.attack k.val|) *
        ∑ i, |y i|) ((integrable_const _).add ((integrable_sum_abs hint).const_mul _))
    (measurable_logDrift a Γ k).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  exact abs_logDrift_le a Γ k y

/- Mean vector of a measure, indexed by `ℕ`. -/
noncomputable def meanVec (ν : Measure (State n)) : ℕ → ℝ := fun i => ∫ y, coordinate y i ∂ν

theorem integral_row {ν : Measure (State n)} (a : Coefficients n) (k : ℕ)
    (hint : ∀ i : Fin n, Integrable (fun y => y i) ν) :
    ∫ y, row a k (coordinate y) ∂ν = row a k (meanVec ν) := by
  have hc := integrable_coordinate hint
  simp only [row, meanVec]
  split_ifs
  · rw [integral_add ((hc 0).const_mul _) ((hc _).const_mul _), integral_const_mul,
      integral_const_mul]
  · rw [integral_add ((hc _).const_mul _) ((hc _).const_mul _), integral_const_mul,
      integral_const_mul]

theorem integral_logDrift {ν : Measure (State n)} [IsFiniteMeasure ν]
    (a : Coefficients n) (Γ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n)
    (hint : ∀ i : Fin n, Integrable (fun y => y i) ν) :
    ∫ y, logDrift a Γ y k ∂ν = correctedGrowth a Γ k.val * ν.real univ - row a k.val (meanVec ν) :=
        by
  simp_rw [logDrift_eq_sub_row]
  rw [integral_sub (integrable_const _) ?_, integral_const, integral_row a k.val hint, smul_eq_mul,
    mul_comm]
  have hc := integrable_coordinate hint
  simp only [row_coordinate_eq]
  split_ifs
  · exact ((hc 0).const_mul _).add ((hc _).const_mul _)
  · exact ((hc _).const_mul _).add ((hc _).const_mul _)

theorem row_smul (a : Coefficients n) (k : ℕ) (c : ℝ) (z : ℕ → ℝ) :
    row a k (c • z) = c * row a k z := by
  simp only [row, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-! ### Support patterns -/

/- The states whose positive coordinates are exactly those in `J`. -/
def pat (J : Finset (Fin n)) : Set (State n) :=
  {y | ∀ k, (k ∈ J → 0 < y k) ∧ (k ∉ J → y k = 0)}

theorem measurableSet_pat (J : Finset (Fin n)) : MeasurableSet (pat J) := by
  have : pat J = ⋂ k, {y : State n | (k ∈ J → 0 < y k) ∧ (k ∉ J → y k = 0)} := by
    ext; simp [pat]
  rw [this]
  refine MeasurableSet.iInter fun k => ?_
  by_cases hk : k ∈ J
  · simpa [hk] using measurableSet_lt measurable_const (measurable_pi_apply k)
  · simpa [hk] using measurableSet_eq_fun (measurable_pi_apply k) measurable_const

theorem pat_subset_closedOrthant (J : Finset (Fin n)) : pat J ⊆ closedOrthant n := by
  intro y hy k
  by_cases hk : k ∈ J
  · exact ((hy k).1 hk).le
  · exact ((hy k).2 hk).ge

/- The pattern of a state. -/
noncomputable def patOf (y : State n) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun k => 0 < y k)

theorem mem_pat_patOf {y : State n} (hy : y ∈ closedOrthant n) : y ∈ pat (patOf y) := by
  intro k
  classical
  simp only [patOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨id, fun h => le_antisymm (not_lt.mp h) (hy k)⟩

theorem pat_eq_of_mem {J J' : Finset (Fin n)} {y : State n} (h : y ∈ pat J) (h' : y ∈ pat J') :
    J = J' := by
  ext k
  constructor
  · intro hk
    by_contra hk'
    have := (h k).1 hk
    rw [(h' k).2 hk'] at this
    exact lt_irrefl _ this
  · intro hk
    by_contra hk'
    have := (h' k).1 hk
    rw [(h k).2 hk'] at this
    exact lt_irrefl _ this

theorem disjoint_pat {J J' : Finset (Fin n)} (hJ : J ≠ J') : Disjoint (pat J) (pat J') :=
  Set.disjoint_left.mpr fun _ h h' => hJ (pat_eq_of_mem h h')

/- The initial segment pattern `{0, …, j - 1}`. -/
noncomputable def initPat (j : ℕ) : Finset (Fin n) := Finset.univ.filter (fun k => k.val < j)

theorem face_eq_pat (j : ℕ) : face n j = pat (initPat (n := n) j) := by
  ext y
  simp only [face, pat, initPat, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
    Set.mem_ofPred_eq]

theorem measurableSet_face (j : ℕ) : MeasurableSet (face n j) := by
  rw [face_eq_pat]; exact measurableSet_pat _

theorem isClosed_closedOrthant : IsClosed (closedOrthant n) := by
  have : closedOrthant n = ⋂ k, {y : State n | 0 ≤ y k} := by ext; simp [closedOrthant]
  rw [this]
  exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)

theorem measurableSet_closedOrthant : MeasurableSet (closedOrthant n) :=
  isClosed_closedOrthant.measurableSet

/-! ### Measurability of the transition law -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X : ℝ≥0 → State n → Ω → State n}

theorem measurable_X (hXm : Measurable (fun z : ℝ≥0 × State n × Ω => X z.1 z.2.1 z.2.2))
    (t : ℝ≥0) (y : State n) : Measurable (X t y) :=
  hXm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem measurable_X_state (hXm : Measurable (fun z : ℝ≥0 × State n × Ω => X z.1 z.2.1 z.2.2))
    (t : ℝ≥0) : Measurable (fun z : State n × Ω => X t z.1 z.2) :=
  hXm.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))

theorem measurable_X_time (hXm : Measurable (fun z : ℝ≥0 × State n × Ω => X z.1 z.2.1 z.2.2))
    (x : State n) : Measurable (fun p : ℝ × Ω => X p.1.toNNReal x p.2) :=
  hXm.comp (measurable_fst.real_toNNReal.prodMk (measurable_const.prodMk measurable_snd))

theorem isProbabilityMeasure_transitionLaw [IsProbabilityMeasure P] (t : ℝ≥0) (y : State n) :
    IsProbabilityMeasure (transitionLaw P X t y) :=
  by unfold transitionLaw; infer_instance

theorem transitionLaw_apply (hXm : Measurable (fun z : ℝ≥0 × State n × Ω => X z.1 z.2.1 z.2.2))
    (t : ℝ≥0) (y : State n) {A : Set (State n)} (hA : MeasurableSet A) :
    transitionLaw P X t y A = P (X t y ⁻¹' A) :=
  Measure.map_apply (measurable_X hXm t y) hA

/- An invariant measure is the law of `X t` under `ν ⊗ P`. -/
theorem map_prod_eq_of_invariant [SFinite P]
    (hXm : Measurable (fun z : ℝ≥0 × State n × Ω => X z.1 z.2.1 z.2.2))
    {ν : Measure (State n)} (t : ℝ≥0)
    (hinv : ∀ A, MeasurableSet A → ∫⁻ y, transitionLaw P X t y A ∂ν = ν A) :
    Measure.map (fun z : State n × Ω => X t z.1 z.2) (ν.prod P) = ν := by
  ext A hA
  rw [Measure.map_apply (measurable_X_state hXm t) hA,
    Measure.prod_apply (measurable_X_state hXm t hA), ← hinv A hA]
  refine lintegral_congr fun y => ?_
  rw [transitionLaw_apply hXm t y hA]
  rfl

theorem lintegral_transitionLaw_eq_map [SFinite P]
    (hXm : Measurable (fun z : ℝ≥0 × State n × Ω => X z.1 z.2.1 z.2.2))
    {ν : Measure (State n)} (t : ℝ≥0) {A : Set (State n)} (hA : MeasurableSet A) :
    ∫⁻ y, transitionLaw P X t y A ∂ν =
      Measure.map (fun z : State n × Ω => X t z.1 z.2) (ν.prod P) A := by
  rw [Measure.map_apply (measurable_X_state hXm t) hA,
    Measure.prod_apply (measurable_X_state hXm t hA)]
  refine lintegral_congr fun y => ?_
  rw [transitionLaw_apply hXm t y hA]
  rfl

end Domains.Biology.Ecology.StochasticFoodChain.FoodChainOcc
end

/-! ## Part: Stat -/
section
open WantedExt.Biology.StochasticFoodChainWanted MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.FoodChainOcc
open FoodChainEq

/-! ### Truncation: equal laws and an integrable difference give a zero mean -/

/- Clamping to `[-M, M]`. -/
noncomputable def clampR (M r : ℝ) : ℝ := max (-M) (min M r)

theorem continuous_clampR (M : ℝ) : Continuous (clampR M) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem abs_clampR_sub_le (M a b : ℝ) : |clampR M a - clampR M b| ≤ |a - b| := by
  unfold clampR
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  exact max_le (abs_nonneg _) le_rfl

theorem abs_clampR_le {M : ℝ} (hM : 0 ≤ M) (r : ℝ) : |clampR M r| ≤ M := by
  unfold clampR
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem clampR_eq {M r : ℝ} (h : |r| ≤ M) : clampR M r = r := by
  unfold clampR
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

theorem integral_sub_eq_zero_of_map_eq {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [IsFiniteMeasure ρ] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hmap : ρ.map f = ρ.map g) (hint : Integrable (fun z => f z - g z) ρ) :
    ∫ z, (f z - g z) ∂ρ = 0 := by
  have hb : ∀ (m : ℕ) (h : α → ℝ), Measurable h → Integrable (fun z => clampR m (h z)) ρ := by
    intro m h hh
    refine Integrable.of_bound ((continuous_clampR _).measurable.comp hh).aestronglyMeasurable
      (m : ℝ) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact abs_clampR_le (Nat.cast_nonneg m) _
  have hzero : ∀ m : ℕ, ∫ z, (clampR m (f z) - clampR m (g z)) ∂ρ = 0 := by
    intro m
    rw [integral_sub (hb m f hf) (hb m g hg)]
    have e1 : ∫ z, clampR m (f z) ∂ρ = ∫ r, clampR m r ∂(ρ.map f) :=
      (integral_map hf.aemeasurable (continuous_clampR _).aestronglyMeasurable).symm
    have e2 : ∫ z, clampR m (g z) ∂ρ = ∫ r, clampR m r ∂(ρ.map g) :=
      (integral_map hg.aemeasurable (continuous_clampR _).aestronglyMeasurable).symm
    rw [e1, e2, hmap, sub_self]
  have hlim : Tendsto (fun m : ℕ => ∫ z, (clampR m (f z) - clampR m (g z)) ∂ρ) atTop
      (𝓝 (∫ z, (f z - g z) ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => |f z - g z|)
      (fun m => ((hb m f hf).sub (hb m g hg)).aestronglyMeasurable) hint.abs
      (fun m => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · rw [Real.norm_eq_abs]
      exact abs_clampR_sub_le _ _ _
    · obtain ⟨N, hN⟩ := exists_nat_ge (max |f z| |g z|)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      have hm' : max |f z| |g z| ≤ (m : ℝ) := hN.trans (by exact_mod_cast hm)
      rw [clampR_eq ((le_max_left _ _).trans hm'), clampR_eq ((le_max_right _ _).trans hm')]
  simp only [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-! ### Pattern preservation and invariance of restrictions -/

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ} {B : Fin n → ℝ≥0 → Ω → ℝ}
variable {X : ℝ≥0 → State n → Ω → State n}

/- A set whose membership, among states with nonnegative coordinates, depends only on which
coordinates are positive. -/
def PatternInvariant (S : Set (State n)) : Prop :=
  ∀ y z, y ∈ closedOrthant n → z ∈ closedOrthant n → (∀ i, 0 < y i ↔ 0 < z i) → (y ∈ S ↔ z ∈ S)

theorem ae_pattern (hX : IsFoodChain P a Γ B X) {y : State n} (hy : y ∈ closedOrthant n)
    (t : ℝ≥0) : ∀ᵐ ω ∂P, X t y ω ∈ closedOrthant n ∧ ∀ i, (0 < X t y ω i ↔ 0 < y i) := by
  filter_upwards [hX.2.2 y hy] with ω hω
  have key : ∀ i, (0 < X t y ω i ↔ 0 < y i) ∧ 0 ≤ X t y ω i := by
    intro i
    rcases (hy i).lt_or_eq with h | h
    · have := ((hω.2.2 t i).2 h).1
      exact ⟨⟨fun _ => h, fun _ => this⟩, this.le⟩
    · have := (hω.2.2 t i).1 h.symm
      rw [this, ← h]
      exact ⟨Iff.rfl, le_rfl⟩
  exact ⟨fun i => (key i).2, fun i => (key i).1⟩

theorem transitionLaw_compl_of_mem (hX : IsFoodChain P a Γ B X) {S : Set (State n)}
    (hSm : MeasurableSet S) (hS : PatternInvariant S) {y : State n} (hy : y ∈ closedOrthant n)
    (hyS : y ∈ S) (t : ℝ≥0) : transitionLaw P X t y Sᶜ = 0 := by
  rw [transitionLaw_apply hX.1 t y hSm.compl, measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_pattern hX hy t] with ω hω
  simp only [mem_preimage, mem_compl_iff, not_not]
  exact (hS _ _ hω.1 hy hω.2).mpr hyS

theorem transitionLaw_of_not_mem (hX : IsFoodChain P a Γ B X) {S : Set (State n)}
    (hSm : MeasurableSet S) (hS : PatternInvariant S) {y : State n} (hy : y ∈ closedOrthant n)
    (hyS : y ∉ S) (t : ℝ≥0) : transitionLaw P X t y S = 0 := by
  rw [transitionLaw_apply hX.1 t y hSm, measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_pattern hX hy t] with ω hω
  exact fun h => hyS ((hS _ _ hω.1 hy hω.2).mp h)

theorem invariant_restrict (hX : IsFoodChain P a Γ B X) {ν : Measure (State n)}
    (hνC : ν (closedOrthant n)ᶜ = 0)
    (hinv : ∀ t A, MeasurableSet A → ∫⁻ y, transitionLaw P X t y A ∂ν = ν A)
    {S : Set (State n)} (hSm : MeasurableSet S) (hS : PatternInvariant S) :
    ∀ t A, MeasurableSet A →
      ∫⁻ y, transitionLaw P X t y A ∂(ν.restrict S) = ν.restrict S A := by
  intro t A hA
  rw [Measure.restrict_apply hA, ← hinv t (A ∩ S) (hA.inter hSm), ← lintegral_indicator hSm]
  refine lintegral_congr_ae ?_
  have hC : ∀ᵐ y ∂ν, y ∈ closedOrthant n := mem_ae_iff.mpr hνC
  filter_upwards [hC] with y hy
  by_cases hyS : y ∈ S
  · rw [indicator_of_mem hyS]
    exact (measure_inter_conull (transitionLaw_compl_of_mem hX hSm hS hy hyS t)).symm
  · rw [indicator_of_notMem hyS]
    exact (measure_mono_null Set.inter_subset_right
      (transitionLaw_of_not_mem hX hSm hS hy hyS t)).symm

/-! ### The stationarity lemma -/

theorem integral_logDrift_eq_zero [IsProbabilityMeasure P] (hX : IsFoodChain P a Γ B X)
    (hB : ∀ k, IsBrownianReal (B k) P)
    {ν : Measure (State n)} [IsFiniteMeasure ν] {k : Fin n}
    (hpos : ∀ᵐ y ∂ν, y ∈ closedOrthant n ∧ 0 < y k)
    (hinv : ∀ t A, MeasurableSet A → ∫⁻ y, transitionLaw P X t y A ∂ν = ν A)
    (hint : ∀ i, Integrable (fun y => y i) ν) :
    ∫ y, logDrift a Γ y k ∂ν = 0 := by
  have hXm := hX.1
  set ρ := ν.prod P with hρ
  have hmap : ∀ s : ℝ≥0, ρ.map (fun z => X s z.1 z.2) = ν := fun s =>
    map_prod_eq_of_invariant hXm s (hinv s)
  choose B' hB'm hB'eq using fun l => (hB l).toIsPreBrownianReal.aemeasurable 1
  set τ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hτ
  set F : State n × Ω → ℝ → ℝ := fun z s => logDrift a Γ (X s.toNNReal z.1 z.2) k with hFdef
  have hFm : Measurable (Function.uncurry F) := by
    refine (measurable_logDrift a Γ k).comp ?_
    exact hXm.comp (measurable_snd.real_toNNReal.prodMk
      ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)))
  set D : State n × Ω → ℝ := fun z => ∫ s, F z s ∂τ with hDdef
  set N : State n × Ω → ℝ := fun z => ∑ l, Γ l k * B' l z.2 with hNdef
  set f : State n × Ω → ℝ := fun z => Real.log (X 1 z.1 z.2 k) with hfdef
  set g : State n × Ω → ℝ := fun z => Real.log (z.1 k) with hgdef
  have hfm : Measurable f :=
    Real.measurable_log.comp ((measurable_pi_apply k).comp (measurable_X_state hXm 1))
  have hgm : Measurable g :=
    Real.measurable_log.comp ((measurable_pi_apply k).comp measurable_fst)
  have hDm : Measurable D := hFm.stronglyMeasurable.integral_prod_right'.measurable
  have hNm : Measurable N :=
    Finset.measurable_sum _ fun l _ => ((hB'm l).comp measurable_snd).const_mul _
  -- the pathwise identity holds `ρ`-almost everywhere
  have hae : ∀ᵐ z ∂ρ, f z = g z + D z + N z := by
    have hS : MeasurableSet {z | f z = g z + D z + N z} :=
      measurableSet_eq_fun hfm ((hgm.add hDm).add hNm)
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hS).mpr ?_
    filter_upwards [hpos] with y hy
    have hyk : 0 < y k := hy.2
    filter_upwards [hX.2.2 y hy.1, ae_all_iff.mpr hB'eq] with ω hω hBω
    have h1 := ((hω.2.2 1 k).2 hyk).2
    simp only [hfdef, hgdef, hDdef, hNdef, hFdef, hτ]
    rw [h1, NNReal.coe_one, intervalIntegral.integral_of_le zero_le_one]
    simp only [hBω]
  -- integrability of the drift along the stationary process
  have hFint : ∀ s : ℝ, Integrable (fun z => F z s) ρ := by
    intro s
    have h := integrable_logDrift (ν := ν) a Γ k hint
    rw [← hmap s.toNNReal] at h
    exact (integrable_map_measure (measurable_logDrift a Γ k).aestronglyMeasurable
      (measurable_X_state hXm _).aemeasurable).mp h
  have hFnorm : ∀ s : ℝ, ∫ z, ‖F z s‖ ∂ρ = ∫ y, ‖logDrift a Γ y k‖ ∂ν := by
    intro s
    conv_rhs => rw [← hmap s.toNNReal]
    rw [integral_map (measurable_X_state hXm _).aemeasurable
      (measurable_logDrift a Γ k).norm.aestronglyMeasurable]
  have hFprod : Integrable (Function.uncurry F) (ρ.prod τ) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun s => hFint s, ?_⟩
    simp_rw [Function.uncurry_apply_pair, hFnorm]
    exact integrable_const _
  have hDint : Integrable D ρ := hFprod.integral_prod_left
  have hDval : ∫ z, D z ∂ρ = ∫ y, logDrift a Γ y k ∂ν := by
    rw [hDdef, integral_integral_swap hFprod]
    have : ∀ s, ∫ z, F z s ∂ρ = ∫ y, logDrift a Γ y k ∂ν := fun s => by
      conv_rhs => rw [← hmap s.toNNReal]
      rw [integral_map (measurable_X_state hXm _).aemeasurable
        (measurable_logDrift a Γ k).aestronglyMeasurable]
    simp_rw [this]
    rw [integral_const, hτ]
    simp
  have hB'int : ∀ l, Integrable (B' l) P := fun l =>
    ((hB l).toIsPreBrownianReal.integrable_eval 1).congr (hB'eq l)
  have hNint : Integrable N ρ :=
    integrable_finsetSum _ fun l _ => (((hB'int l).comp_snd ν).const_mul _)
  have hNval : ∫ z, N z ∂ρ = 0 := by
    rw [hNdef, integral_finsetSum _ (fun l _ => ((hB'int l).comp_snd ν).const_mul _)]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [integral_const_mul, integral_fun_snd, ← integral_congr_ae (hB'eq l),
      (hB l).toIsPreBrownianReal.integral_eval 1]
    simp
  have hfgae : (fun z => f z - g z) =ᵐ[ρ] fun z => D z + N z := by
    filter_upwards [hae] with z hz
    rw [hz]; ring
  have hfg : Integrable (fun z => f z - g z) ρ := (hDint.add hNint).congr hfgae.symm
  have hval : ∫ z, (f z - g z) ∂ρ = ∫ y, logDrift a Γ y k ∂ν := by
    rw [integral_congr_ae hfgae, integral_add hDint hNint, hDval, hNval, add_zero]
  have hmapfg : ρ.map f = ρ.map g := by
    have e1 : ρ.map f = (ρ.map (fun z => X 1 z.1 z.2)).map (fun y : State n => Real.log (y k)) := by
      rw [Measure.map_map (show Measurable fun y : State n => Real.log (y k) from
        Real.measurable_log.comp (measurable_pi_apply k)) (measurable_X_state hXm 1)]
      rfl
    have e2 : ρ.map g = (ρ.map Prod.fst).map (fun y : State n => Real.log (y k)) := by
      rw [Measure.map_map (show Measurable fun y : State n => Real.log (y k) from
        Real.measurable_log.comp (measurable_pi_apply k)) measurable_fst]
      rfl
    rw [e1, e2, hmap 1, hρ, Measure.map_fst_prod, measure_univ, one_smul]
  rw [← hval]
  exact integral_sub_eq_zero_of_map_eq hfm hgm hmapfg hfg

end Domains.Biology.Ecology.StochasticFoodChain.FoodChainOcc
end

/-! ## Part: Faces -/
section
open WantedExt.Biology.StochasticFoodChainWanted MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.FoodChainOcc
open FoodChainEq

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ} {B : Fin n → ℝ≥0 → Ω → ℝ}
variable {X : ℝ≥0 → State n → Ω → State n}

theorem coordinate_nonneg {y : State n} (hy : y ∈ closedOrthant n) (m : ℕ) :
    0 ≤ coordinate y m := by
  unfold coordinate; split_ifs
  · exact hy _
  · exact le_rfl

theorem coordinate_pos_iff {y z : State n} (h : ∀ i, 0 < y i ↔ 0 < z i) (m : ℕ) :
    0 < coordinate y m ↔ 0 < coordinate z m := by
  unfold coordinate; split_ifs
  · exact h _
  · exact Iff.rfl

theorem coordinate_eq_zero_iff {y : State n} (hy : y ∈ closedOrthant n) (m : ℕ) :
    coordinate y m = 0 ↔ ¬ 0 < coordinate y m := by
  have := coordinate_nonneg hy m
  constructor
  · intro h; rw [h]; exact lt_irrefl 0
  · intro h; exact le_antisymm (not_lt.mp h) this

theorem face_subset_closedOrthant (j : ℕ) : face n j ⊆ closedOrthant n := by
  rw [face_eq_pat]; exact pat_subset_closedOrthant _

/- States with a zero coordinate directly below a positive one. -/
def gap (k : Fin n) : Set (State n) :=
  {y | y ∈ closedOrthant n ∧ coordinate y (k.val - 1) = 0 ∧ 0 < y k}

theorem measurableSet_gap (k : Fin n) : MeasurableSet (gap k) := by
  have h1 : MeasurableSet {y : State n | coordinate y (k.val - 1) = 0} :=
    measurableSet_eq_fun (measurable_coordinate _) measurable_const
  have h2 : MeasurableSet {y : State n | 0 < y k} :=
    measurableSet_lt measurable_const (measurable_pi_apply k)
  exact measurableSet_closedOrthant.inter (h1.inter h2)

theorem patternInvariant_gap (k : Fin n) : PatternInvariant (gap k) := by
  intro y z hy hz h
  simp only [gap, Set.mem_ofPred_eq]
  rw [coordinate_eq_zero_iff hy, coordinate_eq_zero_iff hz, coordinate_pos_iff h, h k]
  tauto

theorem patternInvariant_face (j : ℕ) : PatternInvariant (face n j) := by
  intro y z hy hz h
  simp only [face, Set.mem_ofPred_eq]
  have hy0 : ∀ k, y k = 0 ↔ ¬ 0 < y k := fun k =>
    ⟨fun e => by rw [e]; exact lt_irrefl 0, fun e => le_antisymm (not_lt.mp e) (hy k)⟩
  have hz0 : ∀ k, z k = 0 ↔ ¬ 0 < z k := fun k =>
    ⟨fun e => by rw [e]; exact lt_irrefl 0, fun e => le_antisymm (not_lt.mp e) (hz k)⟩
  simp only [hy0, hz0, h]

theorem exists_face_of_no_gap {y : State n} (hy : y ∈ closedOrthant n)
    (hng : ∀ k : Fin n, 0 < k.val → y ∉ gap k) : ∃ j ≤ n, y ∈ face n j := by
  classical
  have hex : ∃ j, j = n ∨ (coordinate y j = 0 ∧ j < n) := ⟨n, Or.inl rfl⟩
  have hjn : Nat.find hex ≤ n := Nat.find_min' hex (Or.inl rfl)
  have hspec := Nat.find_spec hex
  refine ⟨Nat.find hex, hjn, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · have hmin := Nat.find_min hex hk
    have hk0 : coordinate y k.val ≠ 0 := fun h => hmin (Or.inr ⟨h, k.isLt⟩)
    rw [coordinate_of_lt y k.isLt] at hk0
    exact lt_of_le_of_ne (hy k) (Ne.symm hk0)
  · have key : ∀ d m, m = Nat.find hex + d → m < n → coordinate y m = 0 := by
      intro d
      induction d with
      | zero =>
        intro m hm hmn
        subst hm
        rcases hspec with h | h
        · omega
        · exact h.1
      | succ d ih =>
        intro m hm hmn
        have hprev := ih (Nat.find hex + d) rfl (by omega)
        by_contra hne
        have hpos : 0 < y ⟨m, hmn⟩ := by
          have := coordinate_nonneg hy m
          rw [coordinate_of_lt y hmn] at hne this
          exact lt_of_le_of_ne this (Ne.symm hne)
        refine hng ⟨m, hmn⟩ (by simp only; omega) ⟨hy, ?_, hpos⟩
        simp only
        rw [show m - 1 = Nat.find hex + d by omega]
        exact hprev
    have := key (k.val - Nat.find hex) k.val (by omega) k.isLt
    rwa [coordinate_of_lt y k.isLt] at this

theorem disjoint_face {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) (hne : j ≠ j') :
    Disjoint (face n j) (face n j') := by
  rw [Set.disjoint_left]
  intro y h h'
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 := (h' ⟨j, by omega⟩).1 hlt
    have h2 := (h ⟨j, by omega⟩).2 le_rfl
    rw [h2] at h1; exact lt_irrefl _ h1
  · have h1 := (h ⟨j', by omega⟩).1 hlt
    have h2 := (h' ⟨j', by omega⟩).2 le_rfl
    rw [h2] at h1; exact lt_irrefl _ h1

section Invariant

variable [IsProbabilityMeasure P] (ha : a.Positive) (hX : IsFoodChain P a Γ B X)
  (hB : ∀ k, IsBrownianReal (B k) P)
  {μ : Measure (State n)} [IsFiniteMeasure μ] (hμC : μ (closedOrthant n)ᶜ = 0)
  (hinv : ∀ t A, MeasurableSet A → ∫⁻ y, transitionLaw P X t y A ∂μ = μ A)
  (hint : ∀ i : Fin n, Integrable (fun y => y i) μ)

include ha hX hB hμC hinv hint

theorem measure_gap_eq_zero (k : Fin n) (hk : 0 < k.val) : μ (gap k) = 0 := by
  set ν := μ.restrict (gap k) with hνdef
  have hνinv := invariant_restrict hX hμC hinv (measurableSet_gap k) (patternInvariant_gap k)
  have hpos : ∀ᵐ y ∂ν, y ∈ closedOrthant n ∧ 0 < y k := by
    filter_upwards [ae_restrict_mem (measurableSet_gap k)] with y hy using ⟨hy.1, hy.2.2⟩
  have hνint : ∀ i, Integrable (fun y => y i) ν := fun i => (hint i).restrict
  have h0 := integral_logDrift_eq_zero hX hB hpos hνinv hνint
  have hcg : correctedGrowth a Γ k.val = -predatorDeath a Γ k.val := by
    simp [correctedGrowth, show k.val ≠ 0 by omega]
  have hbound : ∀ᵐ y ∂ν, logDrift a Γ y k ≤ -predatorDeath a Γ k.val := by
    filter_upwards [ae_restrict_mem (measurableSet_gap k)] with y hy
    rw [logDrift_eq_sub_row, row_coordinate_eq, ite_eq_right (by omega), hy.2.1, hcg]
    have := mul_nonneg (attack_nonneg ha k.val) (coordinate_nonneg hy.1 (k.val + 1))
    linarith
  have hle := integral_mono_ae (integrable_logDrift a Γ k hνint) (integrable_const _) hbound
  rw [h0, integral_const, smul_eq_mul] at hle
  have hd := predatorDeath_pos ha Γ k.isLt
  have hnn : 0 ≤ ν.real univ := measureReal_nonneg
  have h1 : ν.real univ = 0 := by nlinarith
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h1
  rcases h1 with h | h
  · rwa [hνdef, Measure.restrict_apply_univ] at h
  · exact absurd h (measure_ne_top _ _)

theorem ae_mem_faces : ∀ᵐ y ∂μ, y ∈ ⋃ j ∈ Finset.range (n + 1), face n j := by
  have hC : ∀ᵐ y ∂μ, y ∈ closedOrthant n := mem_ae_iff.mpr hμC
  have hG : ∀ᵐ y ∂μ, ∀ k : Fin n, 0 < k.val → y ∉ gap k := by
    rw [ae_all_iff]; intro k
    by_cases hk : 0 < k.val
    · have := measure_gap_eq_zero ha hX hB hμC hinv hint k hk
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with y hy using fun _ => hy
    · exact Eventually.of_forall fun y h => absurd h hk
  filter_upwards [hC, hG] with y hy hg
  obtain ⟨j, hjn, hj⟩ := exists_face_of_no_gap hy hg
  exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by omega), hj⟩

theorem meanVec_face (j : ℕ) (hjn : j ≤ n) :
    meanVec (μ.restrict (face n j)) = μ.real (face n j) • equilibrium a Γ j := by
  set ν := μ.restrict (face n j) with hνdef
  set w := μ.real (face n j) with hwdef
  have hνinv := invariant_restrict hX hμC hinv (measurableSet_face j) (patternInvariant_face j)
  have hνint : ∀ i, Integrable (fun y => y i) ν := fun i => (hint i).restrict
  have hzero : ∀ i, j ≤ i → meanVec ν i = 0 := by
    intro i hi
    unfold meanVec
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_face j)] with y hy
    unfold coordinate; split_ifs with h
    · exact (hy ⟨i, h⟩).2 hi
    · rfl
  have hνuniv : ν.real univ = w := by
    simp only [hνdef, hwdef, measureReal_def, Measure.restrict_apply_univ]
  have hstat : ∀ k : Fin n, k.val < j → row a k.val (meanVec ν) = correctedGrowth a Γ k.val * w :=
      by
    intro k hk
    have hpos : ∀ᵐ y ∂ν, y ∈ closedOrthant n ∧ 0 < y k := by
      filter_upwards [ae_restrict_mem (measurableSet_face j)] with y hy
      exact ⟨face_subset_closedOrthant j hy, (hy k).1 hk⟩
    have h0 := integral_logDrift_eq_zero hX hB hpos hνinv hνint
    rw [integral_logDrift a Γ k hνint, hνuniv] at h0
    linarith
  funext i
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · subst hj0
    rw [hzero i (Nat.zero_le _), Pi.smul_apply, equilibrium_of_le Γ (Nat.zero_le i), smul_zero]
  · by_cases hw : w = 0
    · have hν0 : ν = 0 := by
        rw [hνdef, Measure.restrict_eq_zero]
        rwa [hwdef, measureReal_eq_zero_iff] at hw
      simp [meanVec, hν0, hw]
    · have hm := eq_equilibrium_of_rows ha Γ hj0 hjn (w⁻¹ • meanVec ν)
        (fun i hi => by simp [hzero i hi]) (fun k hk => by
          rw [row_smul, hstat ⟨k, by omega⟩ hk]
          field_simp)
      have := hm i
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [← this]
      field_simp

theorem face_conclusion [IsProbabilityMeasure μ]
    (hneg : ∀ k : Fin n, ∫ y, logDrift a Γ y k ∂μ ≤ 0)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (hj₀n : j₀ ≤ n) (hI : 0 < invasion a Γ j₀)
    (hI' : j₀ < n → invasion a Γ (j₀ + 1) ≤ 0) :
    μ (face n j₀) = 1 ∧ ∀ k : Fin n, ∫ y, y k ∂μ = equilibrium a Γ j₀ k.val := by
  set w : ℕ → ℝ := fun j => μ.real (face n j) with hwdef
  set lam : ℕ → ℕ → ℝ := fun k j => correctedGrowth a Γ k - row a k (equilibrium a Γ j)
    with hlamdef
  have hU := ae_mem_faces ha hX hB hμC hinv hint
  have hrestrict : μ.restrict (⋃ j ∈ Finset.range (n + 1), face n j) = μ :=
    Measure.restrict_eq_self_of_ae_mem hU
  have hdisj : Set.Pairwise (↑(Finset.range (n + 1))) (Function.onFun Disjoint fun j => face n j)
      := by
    intro j hj j' hj' hne
    simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
    exact disjoint_face (by omega) (by omega) hne
  have hdecomp : ∀ f : State n → ℝ, Integrable f μ →
      ∫ y, f y ∂μ = ∑ j ∈ Finset.range (n + 1), ∫ y, f y ∂(μ.restrict (face n j)) := by
    intro f hf
    conv_lhs => rw [← hrestrict]
    exact integral_biUnion_finset _ (fun j _ => measurableSet_face j) hdisj
      (fun j _ => hf.integrableOn)
  have hface_ld : ∀ (k : Fin n) (j : ℕ), j ≤ n →
      ∫ y, logDrift a Γ y k ∂(μ.restrict (face n j)) = w j * lam k.val j := by
    intro k j hj
    rw [integral_logDrift a Γ k (fun i => (hint i).restrict),
      meanVec_face ha hX hB hμC hinv hint j hj, row_smul]
    simp only [hwdef, hlamdef, measureReal_def, Measure.restrict_apply_univ]
    ring
  have hsum : ∀ k : Fin n, ∑ j ∈ Finset.range (n + 1), w j * lam k.val j ≤ 0 := by
    intro k
    have := hneg k
    rw [hdecomp _ (integrable_logDrift a Γ k hint)] at this
    rwa [Finset.sum_congr rfl (fun j hj => hface_ld k j
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))] at this
  have hlam_lt : ∀ k j, k < j → j ≤ n → lam k j = 0 := fun k j hkj hjn => by
    simp only [hlamdef]; rw [row_equilibrium ha Γ (by omega) hjn hkj, sub_self]
  have hlam_eq : ∀ k, k < n → lam k k = invasion a Γ (k + 1) := by
    intro k hk
    simp only [hlamdef]
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      simp [row, correctedGrowth, invasion, equilibrium_of_le]
    · have e1 : k + 1 ≠ 1 := by omega
      have e2 : k + 1 - 1 = k := by omega
      have e3 : k + 1 - 2 = k - 1 := by omega
      simp only [invasion, e1, e2, e3, ite_false, row, correctedGrowth,
        show k ≠ 0 by omega, equilibrium_of_le Γ (show k ≤ k + 1 by omega)]
      ring
  have hw_nonneg : ∀ j, 0 ≤ w j := fun j => measureReal_nonneg
  have hlow : ∀ k, k < j₀ → w k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hkn : k < n := by omega
      have h := hsum ⟨k, hkn⟩
      simp only at h
      rw [Finset.sum_eq_single k (fun j hj hjk => ?_)
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h)] at h
      · rw [hlam_eq k hkn] at h
        have hinvpos := invasion_pos_of_le ha Γ hj₀n hI (k + 1) (by omega) (by omega)
        exact le_antisymm (by nlinarith [hw_nonneg k]) (hw_nonneg k)
      · rcases lt_or_gt_of_ne hjk with hlt | hgt
        · rw [ih j hlt (by omega), zero_mul]
        · rw [hlam_lt k j hgt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_zero]
  have hhigh : ∀ j, j₀ < j → j ≤ n → w j = 0 := by
    intro j hj hjn
    by_contra hw
    have hwpos : 0 < w j := lt_of_le_of_ne (hw_nonneg j) (Ne.symm hw)
    have hmean := congrFun (meanVec_face ha hX hB hμC hinv hint j hjn) (j - 1)
    have hpos : 0 < meanVec (μ.restrict (face n j)) (j - 1) := by
      unfold meanVec
      have hf : ∀ᵐ y ∂(μ.restrict (face n j)), 0 < coordinate y (j - 1) := by
        filter_upwards [ae_restrict_mem (measurableSet_face j)] with y hy
        rw [coordinate_of_lt y (by omega)]
        exact (hy _).1 (by simp only; omega)
      rw [integral_pos_iff_support_of_nonneg_ae (hf.mono fun y h => h.le)
        (integrable_coordinate (fun i => (hint i).restrict) _)]
      have hs : Function.support (fun y : State n => coordinate y (j - 1)) ∈
          ae (μ.restrict (face n j)) := hf.mono fun y h => h.ne'
      rw [measure_congr (ae_eq_univ.mpr (mem_ae_iff.mp hs)), Measure.restrict_apply_univ]
      have : 0 < μ.real (face n j) := hwpos
      rw [measureReal_def] at this
      exact ENNReal.toReal_pos_iff.mp this |>.1
    rw [hmean, Pi.smul_apply, smul_eq_mul] at hpos
    have heq : 0 < equilibrium a Γ j (j - 1) := pos_of_mul_pos_right hpos hwpos.le
    have h1 := invasion_pos_of_equilibrium_pos ha Γ (by omega) hjn heq
    have h2 := invasion_pos_of_le ha Γ hjn h1 (j₀ + 1) (by omega) (by omega)
    linarith [hI' (by omega)]
  have htot : ∑ j ∈ Finset.range (n + 1), w j = 1 := by
    have := hdecomp (fun _ => 1) (integrable_const 1)
    simp only [integral_const, smul_eq_mul, mul_one, probReal_univ,
      measureReal_restrict_apply_univ] at this
    rw [this]
  have hw0 : w j₀ = 1 := by
    rw [Finset.sum_eq_single j₀ (fun j hj hne => ?_)
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h)] at htot
    · exact htot
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlow j hlt
      · exact hhigh j hgt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hface1 : μ (face n j₀) = 1 := by
    have h : μ.real (face n j₀) = 1 := hw0
    rw [measureReal_def] at h
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), h, ENNReal.ofReal_one]
  refine ⟨hface1, fun k => ?_⟩
  have hμeq : μ.restrict (face n j₀) = μ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    have : μ (face n j₀)ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff (measurableSet_face j₀)]; exact hface1
    exact this
  have := congrFun (meanVec_face ha hX hB hμC hinv hint j₀ hj₀n) k.val
  rw [hμeq] at this
  rw [show μ.real (face n j₀) = 1 from hw0, one_smul] at this
  unfold meanVec at this
  rw [← this]
  simp only [coordinate_of_lt _ k.isLt]

end Invariant

end Domains.Biology.Ecology.StochasticFoodChain.FoodChainOcc
end

/-! ## Part: OccA -/
section
open WantedExt.Biology.StochasticFoodChainWanted MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.FoodChainOcc
open FoodChainEq

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ} {B : Fin n → ℝ≥0 → Ω → ℝ}
variable {X : ℝ≥0 → State n → Ω → State n}

/-! ### The moment function -/

/- The moment function `(1 + ∑ |y_k|) ^ (1 + δ)`. -/
noncomputable def V (δ : ℝ) (y : State n) : ℝ := (1 + ∑ k, |y k|) ^ (1 + δ)

theorem one_le_base (y : State n) : 1 ≤ 1 + ∑ k, |y k| :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem continuous_V (δ : ℝ) : Continuous (V (n := n) δ) := by
  unfold V
  exact (continuous_const.add (continuous_finsetSum _ fun k _ => (continuous_apply
      k).abs)).rpow_const
    (fun y => Or.inl (ne_of_gt (lt_of_lt_of_le one_pos (one_le_base y))))

theorem V_nonneg (δ : ℝ) (y : State n) : 0 ≤ V δ y :=
  Real.rpow_nonneg (by linarith [one_le_base y]) _

theorem base_le_V {δ : ℝ} (hδ : 0 ≤ δ) (y : State n) : 1 + ∑ k, |y k| ≤ V δ y := by
  unfold V
  calc 1 + ∑ k, |y k| = (1 + ∑ k, |y k|) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_base y) (by linarith)

theorem abs_le_base (y : State n) (i : Fin n) : |y i| ≤ 1 + ∑ k, |y k| :=
  (Finset.single_le_sum (f := fun k => |y k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem abs_le_V {δ : ℝ} (hδ : 0 ≤ δ) (y : State n) (i : Fin n) : |y i| ≤ V δ y :=
  (abs_le_base y i).trans (base_le_V hδ y)

theorem sum_abs_le_V {δ : ℝ} (hδ : 0 ≤ δ) (y : State n) : ∑ k, |y k| ≤ V δ y :=
  (le_add_of_nonneg_left zero_le_one).trans (base_le_V hδ y)

theorem abs_sub_clampR_le {δ : ℝ} (hδ : 0 ≤ δ) {M : ℝ} (hM : 0 < M) (y : State n) (i : Fin n) :
    |y i - clampR M (y i)| ≤ V δ y / M ^ δ := by
  by_cases h : |y i| ≤ M
  · rw [clampR_eq h, sub_self, abs_zero]
    exact div_nonneg (V_nonneg δ y) (Real.rpow_nonneg hM.le δ)
  · push Not at h
    set z := 1 + ∑ k, |y k| with hz
    have hz1 : |y i| ≤ z := abs_le_base y i
    have hzM : M < z := lt_of_lt_of_le h hz1
    have hz0 : 0 < z := by linarith
    have hV : V δ y = z * z ^ δ := by
      unfold V; rw [← hz, Real.rpow_add hz0, Real.rpow_one]
    have hMz : M ^ δ ≤ z ^ δ := Real.rpow_le_rpow hM.le hzM.le hδ
    have hclamp : |y i - clampR M (y i)| ≤ |y i| := by
      unfold clampR
      rcases le_or_gt 0 (y i) with h0 | h0
      · have : M < y i := by rw [abs_of_nonneg h0] at h; exact h
        rw [min_eq_left this.le, max_eq_right (by linarith), abs_of_nonneg (by linarith),
          abs_of_nonneg h0]
        linarith
      · have : y i < -M := by rw [abs_of_neg h0] at h; linarith
        rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith),
          abs_of_neg h0]
        linarith
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hM δ), hV]
    exact mul_le_mul (hclamp.trans hz1) hMz (Real.rpow_nonneg hM.le δ) hz0.le

/-! ### Occupation measures -/

/- The expected occupation measure `(1/t) ∫₀ᵗ P_s(x, ·) ds`. -/
noncomputable def occ (P : Measure Ω) (X : ℝ≥0 → State n → Ω → State n) (x : State n)
    (t : ℝ≥0) : Measure (State n) :=
  (t : ℝ≥0∞)⁻¹ • Measure.map (fun p : ℝ × Ω => X p.1.toNNReal x p.2)
    ((volume.restrict (Ioc (0 : ℝ) t)).prod P)

section Occ

variable [IsProbabilityMeasure P]
variable (hXm : Measurable (fun z : ℝ≥0 × State n × Ω => X z.1 z.2.1 z.2.2))
include hXm

theorem occ_apply (x : State n) (t : ℝ≥0) {A : Set (State n)} (hA : MeasurableSet A) :
    occ P X x t A = (t : ℝ≥0∞)⁻¹ * ∫⁻ s in Ioc (0 : ℝ) t, P (X s.toNNReal x ⁻¹' A) := by
  rw [occ, smul_apply, Measure.map_apply (measurable_X_time hXm x) hA,
    Measure.prod_apply (measurable_X_time hXm x hA), smul_eq_mul]
  rfl

theorem isProbabilityMeasure_occ (x : State n) {t : ℝ≥0} (ht : t ≠ 0) :
    IsProbabilityMeasure (occ P X x t) := by
  constructor
  rw [occ_apply hXm x t MeasurableSet.univ]
  simp only [preimage_univ, measure_univ, setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_coe_nnreal]
  exact ENNReal.inv_mul_cancel (by simpa using ht) ENNReal.coe_ne_top

theorem lintegral_occ (x : State n) (t : ℝ≥0) {f : State n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(occ P X x t) =
      (t : ℝ≥0∞)⁻¹ * ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ ω, f (X s.toNNReal x ω) ∂P := by
  rw [occ, lintegral_smul_measure, lintegral_map hf (measurable_X_time hXm x),
    lintegral_prod (fun p : ℝ × Ω => f (X p.1.toNNReal x p.2))
      (hf.comp (measurable_X_time hXm x)).aemeasurable, smul_eq_mul]

omit [IsProbabilityMeasure P] in
theorem integrable_base_of_occ (x : State n) {t : ℝ≥0} (ht : t ≠ 0) {f : State n → ℝ}
    (hf : Measurable f) (hfi : Integrable f (occ P X x t)) :
    Integrable (fun p : ℝ × Ω => f (X p.1.toNNReal x p.2))
      ((volume.restrict (Ioc (0 : ℝ) t)).prod P) := by
  rw [occ, integrable_smul_measure (by simp) (by simpa using ht)] at hfi
  exact (integrable_map_measure hf.aestronglyMeasurable
    (measurable_X_time hXm x).aemeasurable).mp hfi

theorem integral_occ (x : State n) {t : ℝ≥0} (ht : t ≠ 0) {f : State n → ℝ}
    (hf : Measurable f) (hfi : Integrable f (occ P X x t)) :
    ∫ y, f y ∂(occ P X x t) = (t : ℝ)⁻¹ * ∫ s in Ioc (0 : ℝ) t, ∫ ω, f (X s.toNNReal x ω) ∂P := by
  have hi := integrable_base_of_occ hXm x ht hf hfi
  rw [occ, integral_smul_measure, integral_map (measurable_X_time hXm x).aemeasurable
    hf.aestronglyMeasurable, integral_prod _ hi]
  simp [ENNReal.toReal_inv]

end Occ

section Moments

variable [IsProbabilityMeasure P] (hX : IsFoodChain P a Γ B X)
include hX

theorem occ_compl_closedOrthant {x : State n} (hx : x ∈ closedOrthant n) (t : ℝ≥0) :
    occ P X x t (closedOrthant n)ᶜ = 0 := by
  rw [occ_apply hX.1 x t measurableSet_closedOrthant.compl]
  have : ∀ s : ℝ, P (X s.toNNReal x ⁻¹' (closedOrthant n)ᶜ) = 0 := fun s => by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_pattern hX hx s.toNNReal] with ω hω
    simp [hω.1]
  simp only [this, lintegral_zero, mul_zero]

omit [IsProbabilityMeasure P] in
theorem V_X_ae {x : State n} (hx : x ∈ closedOrthant n) (s : ℝ≥0) (δ : ℝ) :
    (fun ω => V δ (X s x ω)) =ᵐ[P] fun ω => (1 + ∑ k, X s x ω k) ^ (1 + δ) := by
  filter_upwards [ae_pattern hX hx s] with ω hω
  simp only [V]
  rw [Finset.sum_congr rfl (fun k _ => abs_of_nonneg (hω.1 k))]

variable {δ K : ℝ} {x : State n} (hx : x ∈ closedOrthant n)
  (hK : ∀ s, Integrable (fun ω => (1 + ∑ k, X s x ω k) ^ (1 + δ)) P ∧
    ∫ ω, (1 + ∑ k, X s x ω k) ^ (1 + δ) ∂P ≤ K)
include hx hK

omit [IsProbabilityMeasure P] in
theorem integrable_V_X (s : ℝ≥0) : Integrable (fun ω => V δ (X s x ω)) P :=
  (hK s).1.congr (V_X_ae hX hx s δ).symm

omit [IsProbabilityMeasure P] in
theorem integral_V_X_le (s : ℝ≥0) : ∫ ω, V δ (X s x ω) ∂P ≤ K := by
  rw [integral_congr_ae (V_X_ae hX hx s δ)]; exact (hK s).2

omit [IsProbabilityMeasure P] in
theorem lintegral_V_X_le (s : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (V δ (X s x ω)) ∂P ≤ ENNReal.ofReal K := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_V_X hX hx hK s)
    (Eventually.of_forall fun ω => V_nonneg δ _)]
  exact ENNReal.ofReal_le_ofReal (integral_V_X_le hX hx hK s)

theorem lintegral_V_occ_le {t : ℝ≥0} (ht : t ≠ 0) :
    ∫⁻ y, ENNReal.ofReal (V δ y) ∂(occ P X x t) ≤ ENNReal.ofReal K := by
  rw [lintegral_occ hX.1 x t (f := fun y => ENNReal.ofReal (V δ y))
    (ENNReal.measurable_ofReal.comp (continuous_V δ).measurable)]
  calc (t : ℝ≥0∞)⁻¹ * ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ ω, ENNReal.ofReal (V δ (X s.toNNReal x ω)) ∂P
      ≤ (t : ℝ≥0∞)⁻¹ * ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal K := by
        gcongr with s
        exact lintegral_V_X_le hX hx hK _
    _ = ENNReal.ofReal K := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal,
          mul_comm (ENNReal.ofReal K), ← mul_assoc,
          ENNReal.inv_mul_cancel (by simpa using ht) ENNReal.coe_ne_top, one_mul]

theorem integrable_V_occ {t : ℝ≥0} (ht : t ≠ 0) : Integrable (V δ) (occ P X x t) := by
  refine ⟨(continuous_V δ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (V_nonneg δ))]
  exact lt_of_le_of_lt (lintegral_V_occ_le hX hx hK ht) ENNReal.ofReal_lt_top

theorem integrable_coord_occ (hδ : 0 ≤ δ) {t : ℝ≥0} (ht : t ≠ 0) (i : Fin n) :
    Integrable (fun y : State n => y i) (occ P X x t) :=
  (integrable_V_occ hX hx hK ht).mono' (measurable_pi_apply i).aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact abs_le_V hδ y i)

end Moments

/-! ### The logarithmic identity along the occupation measure -/

theorem integral_logDrift_occ_le [IsProbabilityMeasure P] (hX : IsFoodChain P a Γ B X)
    (hB : ∀ k, IsBrownianReal (B k) P) {x : State n} (hx : x ∈ openOrthant n) {δ K : ℝ}
    (hδ : 0 ≤ δ)
    (hK : ∀ s, Integrable (fun ω => (1 + ∑ k, X s x ω k) ^ (1 + δ)) P ∧
      ∫ ω, (1 + ∑ k, X s x ω k) ^ (1 + δ) ∂P ≤ K)
    {t : ℝ≥0} (ht : t ≠ 0) (k : Fin n) :
    (t : ℝ) * ∫ y, logDrift a Γ y k ∂(occ P X x t) ≤ K - Real.log (x k) := by
  have hxC : x ∈ closedOrthant n := fun i => (hx i).le
  have hXm := hX.1
  have := isProbabilityMeasure_occ (P := P) hXm x ht
  have hint_occ := integrable_coord_occ hX hxC hK hδ ht
  have hLD := integrable_logDrift a Γ k hint_occ
  set τ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) t) with hτ
  set F : ℝ → Ω → ℝ := fun s ω => logDrift a Γ (X s.toNNReal x ω) k with hFdef
  have hFint : Integrable (Function.uncurry F) (τ.prod P) :=
    integrable_base_of_occ hXm x ht (measurable_logDrift a Γ k) hLD
  have hocc_eq : ∫ y, logDrift a Γ y k ∂(occ P X x t) = (t : ℝ)⁻¹ * ∫ s, ∫ ω, F s ω ∂P ∂τ :=
    integral_occ hXm x ht (measurable_logDrift a Γ k) hLD
  have hswap : ∫ s, ∫ ω, F s ω ∂P ∂τ = ∫ ω, ∫ s, F s ω ∂τ ∂P := integral_integral_swap hFint
  have hae : ∀ᵐ ω ∂P, Real.log (X t x ω k) =
      Real.log (x k) + ∫ s, F s ω ∂τ + ∑ l, Γ l k * B l t ω := by
    filter_upwards [hX.2.2 x hxC] with ω hω
    rw [((hω.2.2 t k).2 (hx k)).2, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  have hDint : Integrable (fun ω => ∫ s, F s ω ∂τ) P := hFint.integral_prod_right
  have hBint : ∀ l, Integrable (fun ω => Γ l k * B l t ω) P := fun l =>
    ((hB l).toIsPreBrownianReal.integrable_eval t).const_mul _
  have hNint : Integrable (fun ω => ∑ l, Γ l k * B l t ω) P :=
    integrable_finsetSum _ fun l _ => hBint l
  have hNval : ∫ ω, ∑ l, Γ l k * B l t ω ∂P = 0 := by
    rw [integral_finsetSum _ (fun l _ => hBint l)]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [integral_const_mul]
    have := (hB l).toIsPreBrownianReal.integral_eval t
    rw [this, mul_zero]
  have hI1 : Integrable (fun ω => Real.log (x k) + ∫ s, F s ω ∂τ) P :=
    (integrable_const _).add hDint
  have hlogint : Integrable (fun ω => Real.log (X t x ω k)) P :=
    (hI1.add hNint).congr (hae.mono fun ω h => h.symm)
  have hlogval : ∫ ω, Real.log (X t x ω k) ∂P =
      Real.log (x k) + (t : ℝ) * ∫ y, logDrift a Γ y k ∂(occ P X x t) := by
    rw [integral_congr_ae hae, integral_add hI1 hNint,
      integral_add (integrable_const _) hDint, hNval, integral_const, ← hswap, hocc_eq]
    have ht' : (t : ℝ) ≠ 0 := by simpa using ht
    simp only [probReal_univ, one_smul, add_zero]
    field_simp
  have hle : ∫ ω, Real.log (X t x ω k) ∂P ≤ K := by
    have h1 : ∀ᵐ ω ∂P, Real.log (X t x ω k) ≤ V δ (X t x ω) := by
      filter_upwards [ae_pattern hX hxC t] with ω hω
      have hpos : 0 < X t x ω k := (hω.2 k).mpr (hx k)
      calc Real.log (X t x ω k) ≤ X t x ω k - 1 := Real.log_le_sub_one_of_pos hpos
        _ ≤ |X t x ω k| := by rw [abs_of_pos hpos]; linarith
        _ ≤ V δ (X t x ω) := abs_le_V hδ _ k
    exact (integral_mono_ae hlogint (integrable_V_X hX hxC hK t) h1).trans
      (integral_V_X_le hX hxC hK t)
  linarith

end Domains.Biology.Ecology.StochasticFoodChain.FoodChainOcc
end

/-! ## Part: OccB -/
section
open WantedExt.Biology.StochasticFoodChainWanted MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.FoodChainOcc
open FoodChainEq

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ} {B : Fin n → ℝ≥0 → Ω → ℝ}
variable {X : ℝ≥0 → State n → Ω → State n}

/- The transition operator applied to a function. -/
noncomputable def Pf (P : Measure Ω) (X : ℝ≥0 → State n → Ω → State n) (s : ℝ≥0)
    (f : State n → ℝ) (y : State n) : ℝ :=
  ∫ z, f z ∂(transitionLaw P X s y)

section Transition

variable [IsProbabilityMeasure P]
variable (hXm : Measurable (fun z : ℝ≥0 × State n × Ω => X z.1 z.2.1 z.2.2))
include hXm

omit [IsProbabilityMeasure P] in
theorem Pf_eq (s : ℝ≥0) {f : State n → ℝ} (hf : Measurable f) (y : State n) :
    Pf P X s f y = ∫ ω, f (X s y ω) ∂P := by
  unfold Pf transitionLaw
  rw [integral_map (measurable_X hXm s y).aemeasurable hf.aestronglyMeasurable]

theorem measurable_Pf (s : ℝ≥0) {f : State n → ℝ} (hf : Measurable f) :
    Measurable (Pf P X s f) := by
  have : Pf P X s f = fun y => ∫ ω, f (X s y ω) ∂P := funext (Pf_eq hXm s hf)
  rw [this]
  exact (hf.comp (measurable_X_state hXm s)).stronglyMeasurable.integral_prod_right'.measurable

omit hXm in
theorem norm_Pf_le (s : ℝ≥0) (f : State n →ᵇ ℝ) (y : State n) : ‖Pf P X s f y‖ ≤ ‖f‖ := by
  have := isProbabilityMeasure_transitionLaw (P := P) (X := X) s y
  exact f.norm_integral_le_norm _

/- Chapman–Kolmogorov as an identity of measures. -/
theorem transitionLaw_add_eq
    (hCK : ∀ x ∈ closedOrthant n, ∀ t s, ∀ A, MeasurableSet A →
      transitionLaw P X (t + s) x A = ∫⁻ y, transitionLaw P X s y A ∂(transitionLaw P X t x))
    {x : State n} (hx : x ∈ closedOrthant n) (u s : ℝ≥0) :
    transitionLaw P X (u + s) x =
      Measure.map (fun z : State n × Ω => X s z.1 z.2) ((transitionLaw P X u x).prod P) := by
  have := isProbabilityMeasure_transitionLaw (P := P) (X := X) u x
  ext A hA
  rw [hCK x hx u s A hA, lintegral_transitionLaw_eq_map hXm s hA]

theorem integral_Pf_comp
    (hCK : ∀ x ∈ closedOrthant n, ∀ t s, ∀ A, MeasurableSet A →
      transitionLaw P X (t + s) x A = ∫⁻ y, transitionLaw P X s y A ∂(transitionLaw P X t x))
    {x : State n} (hx : x ∈ closedOrthant n) (u s : ℝ≥0) (f : State n →ᵇ ℝ) :
    ∫ ω, Pf P X s f (X u x ω) ∂P = ∫ ω, f (X (u + s) x ω) ∂P := by
  have := isProbabilityMeasure_transitionLaw (P := P) (X := X) u x
  have h1 : ∫ ω, Pf P X s f (X u x ω) ∂P = ∫ y, Pf P X s f y ∂(transitionLaw P X u x) :=
    (integral_map (measurable_X hXm u x).aemeasurable
      (measurable_Pf hXm s f.continuous.measurable).aestronglyMeasurable).symm
  have h2 : ∫ ω, f (X (u + s) x ω) ∂P = ∫ z, f z ∂(transitionLaw P X (u + s) x) :=
    (integral_map (measurable_X hXm _ x).aemeasurable f.continuous.aestronglyMeasurable).symm
  have hint : Integrable (fun z : State n × Ω => f (X s z.1 z.2)) ((transitionLaw P X u x).prod P)
      :=
    Integrable.of_bound (f.continuous.measurable.comp (measurable_X_state hXm
        s)).aestronglyMeasurable
      ‖f‖ (Eventually.of_forall fun z => f.norm_coe_le_norm _)
  rw [h1, h2, transitionLaw_add_eq hXm hCK hx u s, integral_map (measurable_X_state hXm
      s).aemeasurable
    f.continuous.aestronglyMeasurable, integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact Pf_eq hXm s f.continuous.measurable y

/- **Near invariance of the occupation measures.** -/
theorem near_invariance
    (hCK : ∀ x ∈ closedOrthant n, ∀ t s, ∀ A, MeasurableSet A →
      transitionLaw P X (t + s) x A = ∫⁻ y, transitionLaw P X s y A ∂(transitionLaw P X t x))
    {x : State n} (hx : x ∈ closedOrthant n) (s : ℝ≥0) (f : State n →ᵇ ℝ) {t : ℝ≥0} (ht : t ≠ 0) :
    |∫ y, Pf P X s f y ∂(occ P X x t) - ∫ y, f y ∂(occ P X x t)| ≤ 2 * s * ‖f‖ / t := by
  have := isProbabilityMeasure_occ (P := P) hXm x ht
  set φ : ℝ → ℝ := fun v => ∫ ω, f (X v.toNNReal x ω) ∂P with hφ
  have hφm : Measurable φ :=
    (f.continuous.measurable.comp (measurable_X_time hXm
        x)).stronglyMeasurable.integral_prod_right'.measurable
  have hφb : ∀ v, ‖φ v‖ ≤ ‖f‖ := fun v => by
    have := isProbabilityMeasure_transitionLaw (P := P) (X := X) v.toNNReal x
    have : φ v = ∫ z, f z ∂(transitionLaw P X v.toNNReal x) :=
      (integral_map (measurable_X hXm _ x).aemeasurable f.continuous.aestronglyMeasurable).symm
    rw [this]; exact f.norm_integral_le_norm _
  have hφi : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b => by
    refine (intervalIntegrable_const (c := ‖f‖)).mono_fun hφm.aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    simpa using hφb v
  have hPfi : Integrable (Pf P X s f) (occ P X x t) :=
    Integrable.of_bound (measurable_Pf hXm s f.continuous.measurable).aestronglyMeasurable ‖f‖
      (Eventually.of_forall (norm_Pf_le (P := P) (X := X) s f))
  have h1 : ∫ y, Pf P X s f y ∂(occ P X x t) = (t : ℝ)⁻¹ * ∫ u in (0 : ℝ)..t, φ (u + s) := by
    rw [integral_occ hXm x ht (measurable_Pf hXm s f.continuous.measurable) hPfi,
      intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    simp only [hφ]
    rw [integral_Pf_comp hXm hCK hx u.toNNReal s f, Real.toNNReal_add hu.1.le (NNReal.coe_nonneg s),
      Real.toNNReal_coe]
  have h2 : ∫ y, f y ∂(occ P X x t) = (t : ℝ)⁻¹ * ∫ u in (0 : ℝ)..t, φ u := by
    rw [integral_occ hXm x ht f.continuous.measurable (f.integrable _),
      intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  have htpos : (0 : ℝ) < t := by
    rcases eq_or_lt_of_le (NNReal.coe_nonneg t) with h | h
    · exact absurd (NNReal.coe_eq_zero.mp h.symm) ht
    · exact h
  rw [h1, h2, ← mul_sub, intervalIntegral.integral_comp_add_right φ (s : ℝ), zero_add,
    intervalIntegral.integral_interval_sub_interval_comm' (hφi _ _) (hφi _ _) (hφi _ _)]
  have e1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (t : ℝ)) (b := t + s)
    (fun v _ => hφb v)
  have e2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (s : ℝ))
    (fun v _ => hφb v)
  rw [Real.norm_eq_abs] at e1 e2
  rw [show (t : ℝ) + s - t = s by ring, abs_of_nonneg (NNReal.coe_nonneg s)] at e1
  rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg s)] at e2
  rw [abs_mul, abs_inv, abs_of_pos htpos, div_eq_inv_mul]
  gcongr
  calc |(∫ v in (t : ℝ)..t + s, φ v) - ∫ v in (0 : ℝ)..s, φ v|
      ≤ |∫ v in (t : ℝ)..t + s, φ v| + |∫ v in (0 : ℝ)..s, φ v| := abs_sub _ _
    _ ≤ ‖f‖ * s + ‖f‖ * s := add_le_add e1 e2
    _ = 2 * s * ‖f‖ := by ring

theorem occ_toReal_eq (x : State n) (t : ℝ≥0) {A : Set (State n)} (hA : MeasurableSet A) :
    (occ P X x t A).toReal = (t : ℝ)⁻¹ * ∫ s in (0 : ℝ)..t, (P (X s.toNNReal x ⁻¹' A)).toReal := by
  rw [occ_apply hXm x t hA, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal,
    intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  congr 1
  have hmeas : Measurable fun s : ℝ => P (X s.toNNReal x ⁻¹' A) :=
    measurable_measure_prodMk_left (measurable_X_time hXm x hA)
  rw [integral_toReal hmeas.aemeasurable (Eventually.of_forall fun s => measure_lt_top _ _)]

end Transition

theorem averagedMean_eq_integral [IsProbabilityMeasure P] (hX : IsFoodChain P a Γ B X)
    {x : State n} (hx : x ∈ closedOrthant n) {δ K : ℝ} (hδ : 0 ≤ δ)
    (hK : ∀ s, Integrable (fun ω => (1 + ∑ k, X s x ω k) ^ (1 + δ)) P ∧
      ∫ ω, (1 + ∑ k, X s x ω k) ^ (1 + δ) ∂P ≤ K)
    {t : ℝ≥0} (ht : t ≠ 0) (k : ℕ) :
    averagedMean P X x k t = ∫ y, coordinate y k ∂(occ P X x t) := by
  rw [integral_occ hX.1 x ht (measurable_coordinate k)
    (integrable_coordinate (integrable_coord_occ hX hx hK hδ ht) k), averagedMean,
    intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]

end Domains.Biology.Ecology.StochasticFoodChain.FoodChainOcc
end

/-! ## Part: LimitA -/
section
open WantedExt.Biology.StochasticFoodChainWanted MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.FoodChainOcc
open FoodChainEq

variable {n : ℕ}

/-! ### Tightness and Prokhorov -/

theorem norm_le_sum_abs (y : State n) : ‖y‖ ≤ ∑ k, |y k| := by
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)]
  intro i
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun k => |y k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)

/- A uniform bound on `∫ V` gives uniform tightness. -/
theorem tight_of_V {ι : Type*} {μs : ι → Measure (State n)} {δ K : ℝ} (hδ : 0 ≤ δ)
    (hV : ∀ m, ∫⁻ y, ENNReal.ofReal (V δ y) ∂(μs m) ≤ ENNReal.ofReal K) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : Set (State n), IsCompact C ∧ ∀ m, μs m Cᶜ ≤ ε := by
  intro ε hε
  by_cases htop : ε = ⊤
  · exact ⟨∅, isCompact_empty, fun m => by rw [htop]; exact le_top⟩
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  set R : ℝ := max 1 (max K 1 / ε.toReal) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, fun m => ?_⟩
  have hsub : (Metric.closedBall (0 : State n) R)ᶜ ⊆
      {y | ENNReal.ofReal R ≤ ENNReal.ofReal (V δ y)} := by
    intro y hy
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
    exact ENNReal.ofReal_le_ofReal (hy.le.trans ((norm_le_sum_abs y).trans (sum_abs_le_V hδ y)))
  refine (measure_mono hsub).trans ?_
  refine (meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp
    (continuous_V δ).measurable).aemeasurable (by simp; linarith) ENNReal.ofReal_ne_top).trans ?_
  refine (ENNReal.div_le_div_right (hV m) _).trans ?_
  rw [ENNReal.div_le_iff (by simp; linarith) ENNReal.ofReal_ne_top]
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hεr.le]
  apply ENNReal.ofReal_le_ofReal
  have h1 : max K 1 / ε.toReal ≤ R := le_max_right _ _
  have h2 : max K 1 ≤ ε.toReal * R := by
    rw [div_le_iff₀ hεr] at h1; linarith
  exact (le_max_left K 1).trans h2

theorem exists_tendsto_subseq (μs : ℕ → ProbabilityMeasure (State n))
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : Set (State n), IsCompact C ∧
      ∀ m, (μs m : Measure (State n)) Cᶜ ≤ ε) :
    ∃ μ : ProbabilityMeasure (State n), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (μs ∘ φ) atTop (𝓝 μ) := by
  have hT : IsTightMeasureSet
      {((μ : ProbabilityMeasure (State n)) : Measure (State n)) | μ ∈ range μs} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨C, hC, h⟩ := htight ε hε
    refine ⟨C, hC, ?_⟩
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact h m
  have hc := isCompact_closure_of_isTightMeasureSet hT
  obtain ⟨μ, -, φ, hφ, hlim⟩ := hc.tendsto_subseq (fun m => subset_closure (mem_range_self m))
  exact ⟨μ, φ, hφ, hlim⟩

/-! ### Uniform integrability of the coordinates -/

theorem integrable_of_lintegral_V {ν : Measure (State n)} {δ K : ℝ}
    (hν : ∫⁻ y, ENNReal.ofReal (V δ y) ∂ν ≤ ENNReal.ofReal K) : Integrable (V δ) ν := by
  refine ⟨(continuous_V δ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (V_nonneg δ))]
  exact lt_of_le_of_lt hν ENNReal.ofReal_lt_top

theorem integral_V_le {ν : Measure (State n)} {δ K : ℝ} (hK : 0 ≤ K)
    (hν : ∫⁻ y, ENNReal.ofReal (V δ y) ∂ν ≤ ENNReal.ofReal K) : ∫ y, V δ y ∂ν ≤ K := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (V_nonneg δ))
    (continuous_V δ).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hK hν

theorem abs_integral_sub_clamp_le {ν : Measure (State n)} [IsFiniteMeasure ν] {δ K : ℝ}
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hν : ∫⁻ y, ENNReal.ofReal (V δ y) ∂ν ≤ ENNReal.ofReal K)
    {M : ℝ} (hM : 0 < M) (i : Fin n) :
    |∫ y, y i ∂ν - ∫ y, clampR M (y i) ∂ν| ≤ K / M ^ δ := by
  have hVi := integrable_of_lintegral_V hν
  have hci : Integrable (fun y : State n => y i) ν :=
    hVi.mono' (measurable_pi_apply i).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact abs_le_V hδ y i)
  have hcl : Integrable (fun y : State n => clampR M (y i)) ν :=
    Integrable.of_bound ((continuous_clampR M).comp (continuous_apply i)).aestronglyMeasurable M
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact abs_clampR_le hM.le _)
  rw [← integral_sub hci hcl]
  have hMδ : 0 < M ^ δ := Real.rpow_pos_of_pos hM δ
  calc |∫ y, (y i - clampR M (y i)) ∂ν| ≤ ∫ y, |y i - clampR M (y i)| ∂ν :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, V δ y / M ^ δ ∂ν := integral_mono_of_nonneg
        (Eventually.of_forall fun y => abs_nonneg _) (hVi.div_const _)
        (Eventually.of_forall fun y => abs_sub_clampR_le hδ hM y i)
    _ = (∫ y, V δ y ∂ν) / M ^ δ := integral_div _ _
    _ ≤ K / M ^ δ := div_le_div_of_nonneg_right (integral_V_le hK hν) hMδ.le

theorem tendsto_integral_coord {μs : ℕ → ProbabilityMeasure (State n)}
    {μ : ProbabilityMeasure (State n)} (hlim : Tendsto μs atTop (𝓝 μ)) {δ K : ℝ} (hδ : 0 < δ)
    (hK : 0 ≤ K)
    (hV : ∀ m, ∫⁻ y, ENNReal.ofReal (V δ y) ∂(μs m : Measure (State n)) ≤ ENNReal.ofReal K)
    (hVμ : ∫⁻ y, ENNReal.ofReal (V δ y) ∂(μ : Measure (State n)) ≤ ENNReal.ofReal K)
    (i : Fin n) :
    Tendsto (fun m => ∫ y, y i ∂(μs m : Measure (State n))) atTop
      (𝓝 (∫ y, y i ∂(μ : Measure (State n)))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlimM : Tendsto (fun M : ℝ => K / M ^ δ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hδ)
  obtain ⟨M, hM1, hM0⟩ := ((hlimM.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))).and
    (eventually_gt_atTop 0)).exists
  set g : State n →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => clampR M (y i)) ((continuous_clampR M).comp (continuous_apply i)) M
    (fun y => by rw [Real.norm_eq_abs]; exact abs_clampR_le hM0.le _) with hg
  have hgl := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) g
  rw [Metric.tendsto_atTop] at hgl
  obtain ⟨N, hN⟩ := hgl (ε / 3) (by linarith)
  refine ⟨N, fun m hm => ?_⟩
  have h1 := abs_integral_sub_clamp_le hδ.le hK (hV m) hM0 i
  have h2 := abs_integral_sub_clamp_le hδ.le hK hVμ hM0 i
  have h3 := hN m hm
  rw [Real.dist_eq] at h3 ⊢
  simp only [hg, BoundedContinuousFunction.coe_ofNormedAddCommGroup] at h3
  calc |∫ y, y i ∂(μs m : Measure (State n)) - ∫ y, y i ∂(μ : Measure (State n))|
      ≤ |∫ y, y i ∂(μs m : Measure (State n)) - ∫ y, clampR M (y i) ∂(μs m : Measure (State n))|
        + |∫ y, clampR M (y i) ∂(μs m : Measure (State n)) -
            ∫ y, clampR M (y i) ∂(μ : Measure (State n))|
        + |∫ y, clampR M (y i) ∂(μ : Measure (State n)) - ∫ y, y i ∂(μ : Measure (State n))| := by
        apply (abs_sub_le _ (∫ y, clampR M (y i) ∂(μ : Measure (State n))) _).trans
        exact add_le_add (abs_sub_le _ _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [abs_sub_comm (∫ y, clampR M (y i) ∂(μ : Measure (State n)))]
        have := lt_of_le_of_lt h1 hM1
        have := lt_of_le_of_lt h2 hM1
        linarith
    _ = ε := by ring

/- Lower semicontinuity of `∫ V` along weak convergence. -/
theorem lintegral_V_limit_le {μs : ℕ → ProbabilityMeasure (State n)}
    {μ : ProbabilityMeasure (State n)} (hlim : Tendsto μs atTop (𝓝 μ)) {δ K : ℝ}
    (hV : ∀ m, ∫⁻ y, ENNReal.ofReal (V δ y) ∂(μs m : Measure (State n)) ≤ ENNReal.ofReal K) :
    ∫⁻ y, ENNReal.ofReal (V δ y) ∂(μ : Measure (State n)) ≤ ENNReal.ofReal K := by
  refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μs := fun m => (μs m : Measure (State n))) (continuous_V δ) (V_nonneg δ)
    (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG)).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall hV)

end Domains.Biology.Ecology.StochasticFoodChain.FoodChainOcc
end

/-! ## Part: LimitB -/
section
open WantedExt.Biology.StochasticFoodChainWanted MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.FoodChainOcc
open FoodChainEq

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ} {B : Fin n → ℝ≥0 → Ω → ℝ}
variable {X : ℝ≥0 → State n → Ω → State n}

/- Projection onto the closed orthant. -/
noncomputable def projC (y : State n) : State n := fun k => max (y k) 0

theorem continuous_projC : Continuous (projC (n := n)) :=
  continuous_pi fun k => (continuous_apply k).max continuous_const

theorem projC_mem (y : State n) : projC y ∈ closedOrthant n := fun _ => le_max_right _ _

theorem projC_eq {y : State n} (hy : y ∈ closedOrthant n) : projC y = y :=
  funext fun k => max_eq_left (hy k)

theorem tendsto_real_of_nnreal {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop) :
    Tendsto (fun m => (t m : ℝ)) atTop atTop :=
  NNReal.tendsto_coe_atTop.mpr ht

/- **Invariance of weak limits of occupation measures.** -/
theorem invariant_of_limit [IsProbabilityMeasure P]
    (hXm : Measurable (fun z : ℝ≥0 × State n × Ω => X z.1 z.2.1 z.2.2))
    (hCK : ∀ x ∈ closedOrthant n, ∀ t s, ∀ A, MeasurableSet A →
      transitionLaw P X (t + s) x A = ∫⁻ y, transitionLaw P X s y A ∂(transitionLaw P X t x))
    (hFel : ∀ t, ∀ f : State n →ᵇ ℝ,
      ContinuousOn (fun y => ∫ z, f z ∂(transitionLaw P X t y)) (closedOrthant n))
    {x : State n} (hx : x ∈ closedOrthant n) (t : ℕ → ℝ≥0) (ht0 : ∀ m, t m ≠ 0)
    (ht : Tendsto t atTop atTop)
    (μs : ℕ → ProbabilityMeasure (State n))
    (hμs : ∀ m, (μs m : Measure (State n)) = occ P X x (t m))
    (hμsC : ∀ m, occ P X x (t m) (closedOrthant n)ᶜ = 0)
    {μ : ProbabilityMeasure (State n)} (hlim : Tendsto μs atTop (𝓝 μ))
    (hμC : (μ : Measure (State n)) (closedOrthant n)ᶜ = 0) :
    ∀ s A, MeasurableSet A →
      ∫⁻ y, transitionLaw P X s y A ∂(μ : Measure (State n)) = (μ : Measure (State n)) A := by
  intro s A hA
  rw [lintegral_transitionLaw_eq_map hXm s hA]
  have hmeq : Measure.map (fun z : State n × Ω => X s z.1 z.2) ((μ : Measure (State n)).prod P) =
      (μ : Measure (State n)) := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure (fun f => ?_)
    have hint : Integrable (fun z : State n × Ω => f (X s z.1 z.2))
        ((μ : Measure (State n)).prod P) :=
      Integrable.of_bound (f.continuous.measurable.comp
        (measurable_X_state hXm s)).aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun z => f.norm_coe_le_norm _)
    rw [integral_map (measurable_X_state hXm s).aemeasurable f.continuous.aestronglyMeasurable,
      integral_prod _ hint]
    have hPf : ∀ y, ∫ ω, f (X s y ω) ∂P = Pf P X s f y := fun y =>
      (Pf_eq hXm s f.continuous.measurable y).symm
    simp_rw [hPf]
    have hGc : Continuous (fun y => Pf P X s f (projC y)) :=
      (hFel s f).comp_continuous continuous_projC projC_mem
    set G : State n →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y => Pf P X s f (projC y)) hGc ‖f‖ (fun y => norm_Pf_le (P := P) (X := X) s f _) with hG
    have hGeq : ∀ ν : Measure (State n), ν (closedOrthant n)ᶜ = 0 →
        ∫ y, G y ∂ν = ∫ y, Pf P X s f y ∂ν := fun ν hν =>
      integral_congr_ae (by
        filter_upwards [mem_ae_iff.mpr hν] with y hy
        simp [hG, projC_eq hy])
    have hconv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
    have hdiff : Tendsto (fun m => ∫ y, G y ∂(μs m : Measure (State n)) -
        ∫ y, f y ∂(μs m : Measure (State n))) atTop
        (𝓝 (∫ y, G y ∂(μ : Measure (State n)) - ∫ y, f y ∂(μ : Measure (State n)))) :=
      (hconv G).sub (hconv f)
    have hzero : Tendsto (fun m => ∫ y, G y ∂(μs m : Measure (State n)) -
        ∫ y, f y ∂(μs m : Measure (State n))) atTop (𝓝 0) := by
      have hb : ∀ m, ‖∫ y, G y ∂(μs m : Measure (State n)) -
          ∫ y, f y ∂(μs m : Measure (State n))‖ ≤ 2 * s * ‖f‖ / t m := fun m => by
        rw [Real.norm_eq_abs, hGeq _ (by rw [hμs m]; exact hμsC m), hμs m]
        exact near_invariance hXm hCK hx s f (ht0 m)
      have hlim0 : Tendsto (fun m => 2 * (s : ℝ) * ‖f‖ / (t m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_real_of_nnreal ht)
      exact squeeze_zero_norm hb hlim0
    have := tendsto_nhds_unique hdiff hzero
    rw [hGeq _ hμC] at this
    linarith
  rw [hmeq]

theorem logDrift_limit_nonpos [IsProbabilityMeasure P] (hX : IsFoodChain P a Γ B X)
    (hB : ∀ k, IsBrownianReal (B k) P) {x : State n} (hx : x ∈ openOrthant n) {δ K : ℝ}
    (hδ : 0 < δ) (hK0 : 0 ≤ K)
    (hK : ∀ s, Integrable (fun ω => (1 + ∑ k, X s x ω k) ^ (1 + δ)) P ∧
      ∫ ω, (1 + ∑ k, X s x ω k) ^ (1 + δ) ∂P ≤ K)
    (t : ℕ → ℝ≥0) (ht0 : ∀ m, t m ≠ 0) (ht : Tendsto t atTop atTop)
    (μs : ℕ → ProbabilityMeasure (State n))
    (hμs : ∀ m, (μs m : Measure (State n)) = occ P X x (t m))
    {μ : ProbabilityMeasure (State n)} (hlim : Tendsto μs atTop (𝓝 μ)) (k : Fin n) :
    ∫ y, logDrift a Γ y k ∂(μ : Measure (State n)) ≤ 0 := by
  have hxC : x ∈ closedOrthant n := fun i => (hx i).le
  have hV : ∀ m, ∫⁻ y, ENNReal.ofReal (V δ y) ∂(μs m : Measure (State n)) ≤ ENNReal.ofReal K :=
    fun m => by rw [hμs m]; exact lintegral_V_occ_le hX hxC hK (ht0 m)
  have hVμ := lintegral_V_limit_le hlim hV
  have hcoord := tendsto_integral_coord hlim hδ hK0 hV hVμ
  have hci : ∀ (ν : Measure (State n)), ∫⁻ y, ENNReal.ofReal (V δ y) ∂ν ≤ ENNReal.ofReal K →
      ∀ i : Fin n, Integrable (fun y : State n => y i) ν := fun ν hν i =>
    (integrable_of_lintegral_V hν).mono' (measurable_pi_apply i).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact abs_le_V hδ.le y i)
  have hmean : ∀ j : ℕ, Tendsto (fun m => meanVec (μs m : Measure (State n)) j) atTop
      (𝓝 (meanVec (μ : Measure (State n)) j)) := by
    intro j
    unfold meanVec coordinate
    split_ifs with h
    · exact hcoord ⟨j, h⟩
    · simp only [integral_zero]; exact tendsto_const_nhds
  have hrow : Tendsto (fun m => row a k.val (meanVec (μs m : Measure (State n)))) atTop
      (𝓝 (row a k.val (meanVec (μ : Measure (State n))))) := by
    simp only [row]
    split_ifs
    · exact ((hmean 0).const_mul _).add ((hmean _).const_mul _)
    · exact ((hmean _).const_mul _).add ((hmean _).const_mul _)
  have hLD : Tendsto (fun m => ∫ y, logDrift a Γ y k ∂(μs m : Measure (State n))) atTop
      (𝓝 (∫ y, logDrift a Γ y k ∂(μ : Measure (State n)))) := by
    simp_rw [integral_logDrift a Γ k (hci _ (hV _)), integral_logDrift a Γ k (hci _ hVμ),
      probReal_univ]
    exact tendsto_const_nhds.sub hrow
  have hbound : ∀ m, ∫ y, logDrift a Γ y k ∂(μs m : Measure (State n)) ≤
      (K - Real.log (x k)) / t m := fun m => by
    have htpos : (0 : ℝ) < t m := by
      rcases eq_or_lt_of_le (NNReal.coe_nonneg (t m)) with h | h
      · exact absurd (NNReal.coe_eq_zero.mp h.symm) (ht0 m)
      · exact h
    rw [hμs m, le_div_iff₀ htpos, mul_comm]
    exact integral_logDrift_occ_le hX hB hx hδ.le hK (ht0 m) k
  have hlim0 : Tendsto (fun m => (K - Real.log (x k)) / (t m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_real_of_nnreal ht)
  exact le_of_tendsto_of_tendsto' hLD hlim0 hbound

/- **Limit points of occupation measures.** Along any sequence of times tending to infinity,
a subsequence of occupation measures converges weakly to an invariant probability measure that
lives on the face `j₀` and has mean `equilibrium a Γ j₀`. -/
theorem limit_point [IsProbabilityMeasure P] (ha : a.Positive) (hX : IsFoodChain P a Γ B X)
    (hB : ∀ k, IsBrownianReal (B k) P)
    (hCK : ∀ x ∈ closedOrthant n, ∀ t s, ∀ A, MeasurableSet A →
      transitionLaw P X (t + s) x A = ∫⁻ y, transitionLaw P X s y A ∂(transitionLaw P X t x))
    (hFel : ∀ t, ∀ f : State n →ᵇ ℝ,
      ContinuousOn (fun y => ∫ z, f z ∂(transitionLaw P X t y)) (closedOrthant n))
    {x : State n} (hx : x ∈ openOrthant n) {δ K : ℝ} (hδ : 0 < δ) (hK0 : 0 ≤ K)
    (hK : ∀ s, Integrable (fun ω => (1 + ∑ k, X s x ω k) ^ (1 + δ)) P ∧
      ∫ ω, (1 + ∑ k, X s x ω k) ^ (1 + δ) ∂P ≤ K)
    (t : ℕ → ℝ≥0) (ht1 : ∀ m, 1 ≤ t m) (ht : Tendsto t atTop atTop)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (hj₀n : j₀ ≤ n) (hI : 0 < invasion a Γ j₀)
    (hI' : j₀ < n → invasion a Γ (j₀ + 1) ≤ 0) :
    ∃ μ : Measure (State n), IsProbabilityMeasure μ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ G, IsOpen G → μ G ≤ liminf (fun m => occ P X x (t (φ m)) G) atTop) ∧
      (∀ i : Fin n, Tendsto (fun m => ∫ y, y i ∂(occ P X x (t (φ m)))) atTop
        (𝓝 (∫ y, y i ∂μ))) ∧
      (∀ s A, MeasurableSet A → ∫⁻ y, transitionLaw P X s y A ∂μ = μ A) ∧
      (∀ i : Fin n, Integrable (fun y => y i) μ) ∧
      μ (face n j₀) = 1 ∧ ∀ k : Fin n, ∫ y, y k ∂μ = equilibrium a Γ j₀ k.val := by
  have hxC : x ∈ closedOrthant n := fun i => (hx i).le
  have hXm := hX.1
  have ht0 : ∀ m, t m ≠ 0 := fun m h => by have := ht1 m; rw [h] at this; exact absurd this (by
      simp)
  set μs : ℕ → ProbabilityMeasure (State n) := fun m =>
    ⟨occ P X x (t m), isProbabilityMeasure_occ hXm x (ht0 m)⟩ with hμsdef
  have hμs : ∀ m, (μs m : Measure (State n)) = occ P X x (t m) := fun m => rfl
  have hV : ∀ m, ∫⁻ y, ENNReal.ofReal (V δ y) ∂(μs m : Measure (State n)) ≤ ENNReal.ofReal K :=
    fun m => by rw [hμs m]; exact lintegral_V_occ_le hX hxC hK (ht0 m)
  obtain ⟨μ, φ, hφ, hlim⟩ := exists_tendsto_subseq μs (tight_of_V hδ.le hV)
  have htφ : Tendsto (t ∘ φ) atTop atTop := ht.comp hφ.tendsto_atTop
  have hVφ : ∀ m, ∫⁻ y, ENNReal.ofReal (V δ y) ∂((μs ∘ φ) m : Measure (State n)) ≤
      ENNReal.ofReal K := fun m => hV (φ m)
  have hVμ := lintegral_V_limit_le hlim hVφ
  have hμC : (μ : Measure (State n)) (closedOrthant n)ᶜ = 0 := by
    have hle := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim isClosed_closedOrthant
    have hone : ∀ m, ((μs ∘ φ) m : Measure (State n)) (closedOrthant n) = 1 := fun m => by
      simp only [Function.comp_apply, hμs]
      have := isProbabilityMeasure_occ (P := P) hXm x (ht0 (φ m))
      rw [← prob_compl_eq_zero_iff measurableSet_closedOrthant]
      exact occ_compl_closedOrthant hX hxC _
    simp only [hone, limsup_const] at hle
    rw [prob_compl_eq_zero_iff measurableSet_closedOrthant]
    exact le_antisymm prob_le_one hle
  have hinv := invariant_of_limit hXm hCK hFel hxC (t ∘ φ) (fun m => ht0 (φ m)) htφ (μs ∘ φ)
    (fun m => hμs (φ m)) (fun m => occ_compl_closedOrthant hX hxC _) hlim hμC
  have hint : ∀ i : Fin n, Integrable (fun y => y i) (μ : Measure (State n)) := fun i =>
    (integrable_of_lintegral_V hVμ).mono' (measurable_pi_apply i).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact abs_le_V hδ.le y i)
  have hneg := logDrift_limit_nonpos hX hB hx hδ hK0 hK (t ∘ φ) (fun m => ht0 (φ m)) htφ
    (μs ∘ φ) (fun m => hμs (φ m)) hlim
  obtain ⟨hface, hmean⟩ := face_conclusion ha hX hB hμC hinv hint hneg hj₀ hj₀n hI hI'
  refine ⟨μ, inferInstance, φ, hφ, fun G hG => ?_, fun i => ?_, hinv, hint, hface, hmean⟩
  · exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG
  · exact tendsto_integral_coord hlim hδ hK0 hVφ hVμ i

end Domains.Biology.Ecology.StochasticFoodChain.FoodChainOcc
end

/-! ## Part: Main -/
section
open WantedExt.Biology.StochasticFoodChainWanted MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.FoodChainOcc
open FoodChainEq

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ} {B : Fin n → ℝ≥0 → Ω → ℝ}
variable {X : ℝ≥0 → State n → Ω → State n}

section Conclusions

variable [IsProbabilityMeasure P] (ha : a.Positive) (hX : IsFoodChain P a Γ B X)
  (hB : ∀ k, IsBrownianReal (B k) P)
  (hCK : ∀ x ∈ closedOrthant n, ∀ t s, ∀ A, MeasurableSet A →
    transitionLaw P X (t + s) x A = ∫⁻ y, transitionLaw P X s y A ∂(transitionLaw P X t x))
  (hFel : ∀ t, ∀ f : State n →ᵇ ℝ,
    ContinuousOn (fun y => ∫ z, f z ∂(transitionLaw P X t y)) (closedOrthant n))
  {x : State n} (hx : x ∈ openOrthant n) {δ K : ℝ} (hδ : 0 < δ) (hK0 : 0 ≤ K)
  (hK : ∀ s, Integrable (fun ω => (1 + ∑ k, X s x ω k) ^ (1 + δ)) P ∧
    ∫ ω, (1 + ∑ k, X s x ω k) ^ (1 + δ) ∂P ≤ K)
  {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (hj₀n : j₀ ≤ n) (hI : 0 < invasion a Γ j₀)
  (hI' : j₀ < n → invasion a Γ (j₀ + 1) ≤ 0)

include ha hX hB hCK hFel hx hδ hK0 hK hj₀ hj₀n hI hI'

theorem averagedMean_tendsto (k : Fin n) :
    Tendsto (averagedMean P X x k.val) atTop (𝓝 (equilibrium a Γ j₀ k.val)) := by
  have hxC : x ∈ closedOrthant n := fun i => (hx i).le
  refine tendsto_of_subseq_tendsto (fun ns hns => ?_)
  set t : ℕ → ℝ≥0 := fun m => max (ns m) 1 with htdef
  have ht1 : ∀ m, 1 ≤ t m := fun m => le_max_right _ _
  have ht : Tendsto t atTop atTop := tendsto_atTop_mono (fun m => le_max_left _ _) hns
  obtain ⟨μ, hμP, φ, hφ, -, hcoord, -, -, -, hmean⟩ :=
    limit_point ha hX hB hCK hFel hx hδ hK0 hK t ht1 ht hj₀ hj₀n hI hI'
  refine ⟨φ, ?_⟩
  rw [← hmean k]
  refine (hcoord k).congr' ?_
  have hev : ∀ᶠ m in atTop, 1 ≤ ns (φ m) :=
    (hns.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hev] with m hm
  have htm : t (φ m) = ns (φ m) := max_eq_left hm
  have hne : ns (φ m) ≠ 0 := fun h => by rw [h] at hm; exact absurd hm (by simp)
  rw [averagedMean_eq_integral hX hxC hδ.le hK hne k.val, ← htm]
  simp only [coordinate_of_lt _ k.isLt]

theorem timeAveragePersistent : TimeAveragePersistent P X x j₀ := by
  have hxC : x ∈ closedOrthant n := fun i => (hx i).le
  set proj : State n → State j₀ := fun y i => coordinate y i.val with hprojdef
  have hproj : Continuous proj := continuous_pi fun i => continuous_coordinate i.val
  set Kc : ℕ → Set (State j₀) := fun N => Set.pi univ (fun _ => Icc ((N + 1 : ℝ)⁻¹) (N + 1))
    with hKcdef
  set Gc : ℕ → Set (State j₀) := fun N => Set.pi univ (fun _ => Ioo ((N + 1 : ℝ)⁻¹) (N + 1))
    with hGcdef
  have hKc : ∀ N, IsCompact (Kc N) := fun N => isCompact_univ_pi fun _ => isCompact_Icc
  have hKpos : ∀ N, Kc N ⊆ openOrthant j₀ := fun N z hz i =>
    lt_of_lt_of_le (inv_pos.mpr (by positivity)) (hz i (mem_univ i)).1
  have hGK : ∀ N, Gc N ⊆ Kc N := fun N z hz i hi => Ioo_subset_Icc_self (hz i hi)
  have hGopen : ∀ N, IsOpen (proj ⁻¹' Gc N) := fun N =>
    (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).preimage hproj
  have hKmono : ∀ N M, N ≤ M → Kc N ⊆ Kc M := by
    intro N M hNM z hz i hi
    have h1 : ((M : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hNM 1)
    have h2 : (N : ℝ) + 1 ≤ M + 1 := by exact_mod_cast Nat.add_le_add_right hNM 1
    exact ⟨h1.trans (hz i hi).1, (hz i hi).2.trans h2⟩
  have hGmono : Monotone (fun N => proj ⁻¹' Gc N) := by
    intro N M hNM y hy i hi
    have h1 : ((M : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hNM 1)
    have h2 : (N : ℝ) + 1 ≤ M + 1 := by exact_mod_cast Nat.add_le_add_right hNM 1
    exact ⟨h1.trans_lt (hy i hi).1, (hy i hi).2.trans_le h2⟩
  have hface_sub : face n j₀ ⊆ ⋃ N, proj ⁻¹' Gc N := by
    intro y hy
    have hpos : ∀ i : Fin j₀, 0 < proj y i := fun i => by
      simp only [hprojdef]
      rw [coordinate_of_lt y (lt_of_lt_of_le i.isLt hj₀n)]
      exact (hy _).1 i.isLt
    have hev : ∀ᶠ N : ℕ in atTop, ∀ i : Fin j₀, ((N : ℝ) + 1)⁻¹ < proj y i ∧ proj y i < N + 1 := by
      rw [eventually_all]
      intro i
      have h1 : ∀ᶠ N : ℕ in atTop, ((N : ℝ) + 1)⁻¹ < proj y i := by
        have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simp only [one_div] at this
        exact this.eventually (gt_mem_nhds (hpos i))
      have h2 : ∀ᶠ N : ℕ in atTop, proj y i < N + 1 :=
        ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (proj y i))).mono
          fun N hN => by linarith
      exact h1.and h2
    obtain ⟨N, hN⟩ := hev.exists
    exact mem_iUnion.mpr ⟨N, fun i _ => hN i⟩
  intro ε hε
  by_contra hcon
  push Not at hcon
  have hchoice : ∀ N : ℕ, ∃ s : ℝ≥0, (N : ℝ≥0) + 1 ≤ s ∧
      (s : ℝ)⁻¹ * ∫ u in (0 : ℝ)..(s : ℝ),
        (P {ω | (fun i : Fin j₀ => coordinate (X u.toNNReal x ω) i.val) ∈ Kc N}).toReal
        < 1 - ε := by
    intro N
    obtain ⟨δ', hδ', hfreq⟩ := hcon (Kc N) (hKc N) (hKpos N)
    obtain ⟨s, hs, hq⟩ := frequently_atTop.mp hfreq ((N : ℝ≥0) + 1)
    exact ⟨s, hs, by linarith⟩
  choose t ht1 hq using hchoice
  have ht1' : ∀ N, 1 ≤ t N := fun N => le_trans (by simp) (ht1 N)
  have ht : Tendsto t atTop atTop := by
    exact tendsto_atTop_mono (fun N => (le_add_of_nonneg_right zero_le_one).trans (ht1 N))
      (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  have hmeasK : ∀ N, MeasurableSet (proj ⁻¹' Kc N) := fun N =>
    ((isClosed_set_pi fun _ _ => isClosed_Icc).preimage hproj).measurableSet
  have hq' : ∀ N, (occ P X x (t N) (proj ⁻¹' Kc N)).toReal < 1 - ε := fun N => by
    rw [occ_toReal_eq hX.1 x (t N) (hmeasK N)]
    exact hq N
  obtain ⟨μ, hμP, φ, hφ, hopen, -, -, -, hface, -⟩ :=
    limit_point ha hX hB hCK hFel hx hδ hK0 hK t ht1' ht hj₀ hj₀n hI hI'
  have hU : μ (⋃ N, proj ⁻¹' Gc N) = 1 :=
    le_antisymm prob_le_one (hface ▸ measure_mono hface_sub)
  have hlimG : Tendsto (fun N => μ (proj ⁻¹' Gc N)) atTop (𝓝 (μ (⋃ N, proj ⁻¹' Gc N))) :=
    tendsto_measure_iUnion_atTop hGmono
  rw [hU] at hlimG
  have hε1 : ENNReal.ofReal (1 - ε) < 1 := by
    rw [ENNReal.ofReal_lt_one]; linarith
  obtain ⟨M, hM⟩ := (hlimG.eventually (lt_mem_nhds hε1)).exists
  have hlim_le : liminf (fun m => occ P X x (t (φ m)) (proj ⁻¹' Gc M)) atTop ≤
      ENNReal.ofReal (1 - ε) := by
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop M)] with m hm
    have := isProbabilityMeasure_occ (P := P) hX.1 x
      (show t (φ m) ≠ 0 from fun h => by have := ht1' (φ m); rw [h] at this; simp at this)
    calc occ P X x (t (φ m)) (proj ⁻¹' Gc M)
        ≤ occ P X x (t (φ m)) (proj ⁻¹' Kc (φ m)) :=
          measure_mono (preimage_mono ((hGK M).trans (hKmono M (φ m) hm)))
      _ ≤ ENNReal.ofReal (1 - ε) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal (hq' (φ m)).le
  have := (hopen _ (hGopen M)).trans hlim_le
  exact absurd (lt_of_lt_of_le hM this) (lt_irrefl _)

end Conclusions

end Domains.Biology.Ecology.StochasticFoodChain.FoodChainOcc
end

/-! ## Part: Final -/
section
open WantedExt.Biology.StochasticFoodChainWanted MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Ecology.StochasticFoodChain.FoodChainOcc
open FoodChainEq

/- **Occupation-measure persistence for the stochastic food chain (conditional).**
Under the hypotheses of `persistence_extinction`, together with the Chapman–Kolmogorov
identity `hCK`, the Feller property `hFel` and a uniform `(1 + δ)`-moment bound `hMom`,
the persistence conclusions (A) (without uniqueness and total-variation convergence of the
invariant measure) and the truncation clause (B) hold. -/
theorem occupation_persistence {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : Coefficients n) (ha : a.Positive) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ k, IsBrownianReal (B k) P)
    (X : ℝ≥0 → State n → Ω → State n) (hX : IsFoodChain P a Γ B X)
    (hCK : ∀ x ∈ closedOrthant n, ∀ t s, ∀ A, MeasurableSet A →
      transitionLaw P X (t + s) x A = ∫⁻ y, transitionLaw P X s y A ∂(transitionLaw P X t x))
    (hFel : ∀ t, ∀ f : State n →ᵇ ℝ,
      ContinuousOn (fun y => ∫ z, f z ∂(transitionLaw P X t y)) (closedOrthant n))
    (hMom : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closedOrthant n, ∃ K, ∀ t,
      Integrable (fun ω => (1 + ∑ k, X t x ω k) ^ (1 + δ)) P ∧
        ∫ ω, (1 + ∑ k, X t x ω k) ^ (1 + δ) ∂P ≤ K) :
    (0 < invasion a Γ n →
      (∀ x ∈ openOrthant n, TimeAveragePersistent P X x n) ∧
      (∀ x ∈ openOrthant n, ∀ k : Fin n,
        0 < equilibrium a Γ n k.val ∧
        Tendsto (averagedMean P X x k.val) atTop (𝓝 (equilibrium a Γ n k.val))) ∧
      (∃ π : Measure (State n), InvariantOnFace P X n π ∧
        ∀ k : Fin n, Integrable (fun y => y k) π ∧ (∫ y, y k ∂π) = equilibrium a Γ n k.val)) ∧
    (∀ j : ℕ, 1 ≤ j → j < n → 0 < invasion a Γ j → invasion a Γ (j + 1) ≤ 0 →
      (∀ x ∈ openOrthant n, TimeAveragePersistent P X x j) ∧
      ∀ x ∈ openOrthant n,
        (∀ k : Fin n, k.val < j → 0 < equilibrium a Γ j k.val ∧
          Tendsto (averagedMean P X x k.val) atTop (𝓝 (equilibrium a Γ j k.val))) ∧
        (∀ k : Fin n, j ≤ k.val → Tendsto (averagedMean P X x k.val) atTop (𝓝 0))) := by
  obtain ⟨δ, hδ, hMomx⟩ := hMom
  -- a nonnegative moment constant for every starting point in the open orthant
  have hKx : ∀ x ∈ openOrthant n, ∃ K : ℝ, 0 ≤ K ∧ ∀ s,
      Integrable (fun ω => (1 + ∑ k, X s x ω k) ^ (1 + δ)) P ∧
        ∫ ω, (1 + ∑ k, X s x ω k) ^ (1 + δ) ∂P ≤ K := by
    intro x hx
    obtain ⟨K, hK⟩ := hMomx x (fun i => (hx i).le)
    exact ⟨max K 0, le_max_right _ _, fun s => ⟨(hK s).1, (hK s).2.trans (le_max_left _ _)⟩⟩
  refine ⟨fun hI => ⟨fun x hx => ?_, fun x hx k => ?_, ?_⟩, fun j hj hjn hIj hIj1 => ⟨fun x hx =>
      ?_,
    fun x hx => ⟨fun k hk => ?_, fun k hk => ?_⟩⟩⟩
  · obtain ⟨K, hK0, hK⟩ := hKx x hx
    exact timeAveragePersistent ha hX hB hCK hFel hx hδ hK0 hK hn le_rfl hI
      (fun h => absurd h (lt_irrefl n))
  · obtain ⟨K, hK0, hK⟩ := hKx x hx
    exact ⟨equilibrium_pos ha Γ hn le_rfl hI k.val k.isLt,
      averagedMean_tendsto ha hX hB hCK hFel hx hδ hK0 hK hn le_rfl hI
        (fun h => absurd h (lt_irrefl n)) k⟩
  · -- an invariant probability measure from any limit point of occupation measures
    set x₁ : State n := fun _ => 1 with hx₁
    have hx₁o : x₁ ∈ openOrthant n := fun i => one_pos
    obtain ⟨K, hK0, hK⟩ := hKx x₁ hx₁o
    obtain ⟨μ, hμP, φ, -, -, -, hinv, hint, hface, hmean⟩ :=
      limit_point ha hX hB hCK hFel hx₁o hδ hK0 hK (fun m => (m : ℝ≥0) + 1)
        (fun m => le_add_of_nonneg_left (by positivity))
        (tendsto_atTop_mono (fun m => le_add_of_nonneg_right zero_le_one)
          (tendsto_natCast_atTop_atTop (R := ℝ≥0))) hn le_rfl hI
        (fun h => absurd h (lt_irrefl n))
    exact ⟨μ, ⟨hμP, hface, hinv⟩, fun k => ⟨hint k, hmean k⟩⟩
  · obtain ⟨K, hK0, hK⟩ := hKx x hx
    exact timeAveragePersistent ha hX hB hCK hFel hx hδ hK0 hK hj hjn.le hIj (fun _ => hIj1)
  · obtain ⟨K, hK0, hK⟩ := hKx x hx
    exact ⟨equilibrium_pos ha Γ hj hjn.le hIj k.val hk,
      averagedMean_tendsto ha hX hB hCK hFel hx hδ hK0 hK hj hjn.le hIj (fun _ => hIj1) k⟩
  · obtain ⟨K, hK0, hK⟩ := hKx x hx
    have := averagedMean_tendsto ha hX hB hCK hFel hx hδ hK0 hK hj hjn.le hIj (fun _ => hIj1) k
    rwa [equilibrium_of_le Γ hk] at this

end Domains.Biology.Ecology.StochasticFoodChain.FoodChainOcc
end

end
