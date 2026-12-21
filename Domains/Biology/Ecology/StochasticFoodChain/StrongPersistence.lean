/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.StochasticFoodChain.Minorization
import all Domains.Biology.Ecology.StochasticFoodChain.TVContraction
public import Mathlib

/-!
# Strong persistence: uniqueness of the invariant law on the open orthant and total-variation
convergence, from the common minorization on compacts and time-average persistence.
-/

@[expose] public section

open Domains.Biology.Ecology.StochasticFoodChain


open MeasureTheory ProbabilityTheory Filter Set WantedExt.Biology.StochasticFoodChainWanted
open scoped NNReal ENNReal Topology

namespace Domains.Biology.Ecology.StochasticFoodChain.FoodChainStrong
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem face_self_eq (n : ℕ) : face n n = openOrthant n := by
  ext x
  simp only [face, openOrthant, mem_ofPred_eq]
  exact ⟨fun h k => (h k).1 k.isLt,
    fun h k => ⟨fun _ => h k, fun hk => absurd k.isLt (not_lt.mpr hk)⟩⟩

theorem isOpen_openOrthant (n : ℕ) : IsOpen (openOrthant n) := by
  have : openOrthant n = ⋂ k, {x : State n | 0 < x k} := by ext x; simp [openOrthant]
  rw [this]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_apply k)

variable {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ} {B : Fin n → ℝ≥0 → Ω → ℝ}
  {X : ℝ≥0 → State n → Ω → State n}

theorem measurable_X (hX : IsFoodChain P a Γ B X) (t : ℝ≥0) (x : State n) :
    Measurable (X t x) :=
  hX.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem isProbability_transitionLaw [IsProbabilityMeasure P]
    (t : ℝ≥0) (x : State n) : IsProbabilityMeasure (transitionLaw P X t x) := by
  unfold transitionLaw; infer_instance

theorem measurable_transitionLaw_apply [IsProbabilityMeasure P] (hX : IsFoodChain P a Γ B X)
    (t : ℝ≥0) {A : Set (State n)} (hA : MeasurableSet A) :
    Measurable fun x => transitionLaw P X t x A := by
  have hm : Measurable (fun p : State n × Ω => X t p.1 p.2) :=
    hX.1.comp (measurable_const.prodMk measurable_id)
  have hS : MeasurableSet {p : State n × Ω | X t p.1 p.2 ∈ A} := hm hA
  have h : Measurable fun x : State n => P (Prod.mk x ⁻¹' {p : State n × Ω | X t p.1 p.2 ∈ A}) :=
    measurable_measure_prodMk_left hS
  convert h using 1
  funext x
  simp only [transitionLaw]
  rw [Measure.map_apply (measurable_X hX t x) hA]
  rfl

/- The time-`s` probability of a measurable set is measurable in time. -/
theorem measurable_prob_time [IsProbabilityMeasure P] (hX : IsFoodChain P a Γ B X) (x : State n)
    {K : Set (State n)} (hK : MeasurableSet K) :
    Measurable fun s : ℝ => (P {ω | X s.toNNReal x ω ∈ K}).toReal := by
  have hm : Measurable (fun p : ℝ × Ω => X p.1.toNNReal x p.2) :=
    hX.1.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk
      (measurable_const.prodMk measurable_snd))
  have hS : MeasurableSet {p : ℝ × Ω | X p.1.toNNReal x p.2 ∈ K} := hm hK
  exact (measurable_measure_prodMk_left (ν := P) hS).ennreal_toReal

/- **Strong persistence under `PosDef`.** Time-average persistence of all species together with an
invariant law on the open orthant gives a unique such law and total-variation convergence to it
from every interior start (no rate). -/
theorem strongPersistence [IsProbabilityMeasure P] (hn : 0 < n) (ha : a.Positive)
    (hPD : (WantedExt.Biology.StochasticFoodChainWanted.covariance Γ).PosDef)
    (hB : ∀ l, IsBrownianReal (B l) P) (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P)
    (hX : IsFoodChain P a Γ B X) (hpers : ∀ x ∈ openOrthant n, TimeAveragePersistent P X x n)
    {π : Measure (State n)} (hπ : InvariantOnFace P X n π) : StrongPersistence P X π := by
  have hCK := FoodChainMarkov.chapmanKolmogorov_of_flow (FoodChainFlow.flow a Γ)
    (FoodChainFlow.hmeas a Γ) (fun w x y hw hx hy => FoodChainFlow.hid a Γ w x y hw hx hy)
    (fun w x y t₀ hx hy => FoodChainFlow.hshift a Γ w x y t₀ hx hy) hB hBindep hX
  have : IsProbabilityMeasure π := hπ.1
  have hQ := isProbability_transitionLaw (P := P) (X := X)
  have hQm : ∀ t A, MeasurableSet A → Measurable fun z => transitionLaw P X t z A :=
    fun t A hA => measurable_transitionLaw_apply hX t hA
  have hconv : ∀ x ∈ openOrthant n,
      Tendsto (fun t => tvDist (transitionLaw P X t x) π) atTop (𝓝 0) := by
    intro x hx
    have hxc : x ∈ closedOrthant n := fun k => (hx k).le
    refine TVContraction.tendsto_tvDist_of_minorization (transitionLaw P X) hQ hQm
      (fun t s A hA => hCK x hxc t s A hA) π (fun t A hA => hπ.2.2 t A hA) ?_
    intro η hη
    obtain ⟨K1, hK1c, hK1o, hK1⟩ := hpers x hx η hη
    have hU : π (openOrthant n) = 1 := by rw [← face_self_eq n]; exact hπ.2.1
    have hUc : π (openOrthant n)ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff (isOpen_openOrthant n).measurableSet]; exact hU
    obtain ⟨K2, hK2U, hK2c, hK2⟩ := (isOpen_openOrthant n).measurableSet.exists_isCompact_sdiff_lt
      (measure_ne_top π _) (ε := ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη).ne'
    have hKc : IsCompact (K1 ∪ K2) := hK1c.union hK2c
    have hKo : K1 ∪ K2 ⊆ openOrthant n := union_subset hK1o hK2U
    obtain ⟨t₀, ht₀, c, hc, ν, hν, hmin⟩ := Minorization.minorization hn ha hPD hB hBindep hX
      hKc hKo
    refine ⟨K1 ∪ K2, hKc.measurableSet, ?_, ⟨t₀, c, hc, ν, hν, hmin⟩, ?_⟩
    · -- `π` gives the complement small mass
      have hsub : (K1 ∪ K2)ᶜ ⊆ (openOrthant n \ K2) ∪ (openOrthant n)ᶜ := by
        intro z hz
        by_cases hzU : z ∈ openOrthant n
        · exact Or.inl ⟨hzU, fun h => hz (Or.inr h)⟩
        · exact Or.inr hzU
      have h1 : π (K1 ∪ K2)ᶜ ≤ ENNReal.ofReal η := by
        calc π (K1 ∪ K2)ᶜ ≤ π ((openOrthant n \ K2) ∪ (openOrthant n)ᶜ) := measure_mono hsub
          _ ≤ π (openOrthant n \ K2) + π (openOrthant n)ᶜ := measure_union_le _ _
          _ ≤ ENNReal.ofReal η := by rw [hUc, add_zero]; exact hK2.le
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal hη.le] at this
    · -- Cesàro bound
      intro δ hδ
      filter_upwards [hK1 δ hδ] with T hT
      refine hT.trans ?_
      have hset : ∀ s : ℝ, {ω | (fun i : Fin n => coordinate (X s.toNNReal x ω) i.val) ∈ K1} =
          {ω | X s.toNNReal x ω ∈ K1} := by
        intro s; ext ω
        simp only [mem_ofPred_eq]
        have : (fun i : Fin n => coordinate (X s.toNNReal x ω) i.val) = X s.toNNReal x ω :=
          funext fun i => FoodChainFlow.coordinate_fin _ i
        rw [this]
      simp only [hset]
      have hK1m : MeasurableSet K1 := hK1c.measurableSet
      have hKm : MeasurableSet (K1 ∪ K2) := hKc.measurableSet
      have hfK : ∀ s : ℝ, (transitionLaw P X s.toNNReal x (K1 ∪ K2)).toReal =
          (P {ω | X s.toNNReal x ω ∈ K1 ∪ K2}).toReal := fun s => by
        simp only [transitionLaw]
        rw [Measure.map_apply (measurable_X hX _ x) hKm]; rfl
      simp only [hfK]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (NNReal.coe_nonneg T))
      have hb : ∀ (K : Set (State n)) (s : ℝ), (P {ω | X s.toNNReal x ω ∈ K}).toReal ≤ 1 :=
        fun K s => ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by rw [ENNReal.ofReal_one]; exact prob_le_one)
      have hint : ∀ K : Set (State n), MeasurableSet K → IntervalIntegrable
          (fun s : ℝ => (P {ω | X s.toNNReal x ω ∈ K}).toReal) volume 0 T := by
        intro K hK
        refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
          (measurable_prob_time hX x hK).aestronglyMeasurable
          (Eventually.of_forall fun s => ?_)
        change ‖(P {ω | X s.toNNReal x ω ∈ K}).toReal‖ ≤ ‖(1 : ℝ)‖
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, abs_one]
        exact hb K s
      refine intervalIntegral.integral_mono_on (NNReal.coe_nonneg T) (hint K1 hK1m)
        (hint _ hKm) fun s _ => ?_
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono fun ω hω => Or.inl hω)
  refine ⟨hπ, fun ν' hν' => ?_, hconv⟩
  have : IsProbabilityMeasure ν' := hν'.1
  have hS : ν' (openOrthant n)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff (isOpen_openOrthant n).measurableSet, ← face_self_eq n]
    exact hν'.2.1
  exact TVContraction.eq_of_tendsto_tvDist (transitionLaw P X) hQ hQm π ν'
    (fun t A hA => hν'.2.2 t A hA) hS hconv

end Domains.Biology.Ecology.StochasticFoodChain.FoodChainStrong
end
