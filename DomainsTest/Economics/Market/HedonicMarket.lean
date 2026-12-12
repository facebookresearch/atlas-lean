/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Market.HedonicMarket
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic

/-!
# Tests for hedonic markets

Markets with one consumer type, one producer type and one quality, all the point `0` of `ℝ¹`, each
type of mass `1`, with constant utility `cu` and constant cost `cv`:

* with `cu = 2` and `cv = 1`, the highest bid price of the quality is `2` and its lowest ask price
  `1`; the price `3/2`, with all consumers buying and all producers selling the quality, is an
  equilibrium; the price `3` is not admissible; and the consumers buying while the producers stay
  out do not clear the market;
* with `cu = 1` and `cv = 2`, the quality is not marketable, and the price `3/2`, with everyone
  staying out, is an equilibrium.
-/

namespace DomainsTest.Economics.Market.HedonicMarket

open MeasureTheory Set
open Domains.Economics.Market.Hedonic

-- Singletons of the extended set of qualities are measurable.
instance instMeasurableSingletonClassChoice {d : ℕ} (Z₀ : Set (EuclideanSpace ℝ (Fin d))) :
    MeasurableSingletonClass (Choice Z₀) where
  measurableSet_singleton z := by
    rcases z with z | b
    · simpa [image_singleton] using (measurableSet_singleton z).inl_image (β := Bool)
    · simpa [image_singleton] using (measurableSet_singleton b).inr_image (α := Z₀)

-- One consumer type, one producer type and one quality, with constant utility and cost.
noncomputable def market (cu cv : ℝ) : HedonicMarket 1 1 1 where
  X := {0}
  Y := {0}
  Z₀ := {0}
  isCompact_X := isCompact_singleton
  isCompact_Y := isCompact_singleton
  isCompact_Z₀ := isCompact_singleton
  μ := Measure.dirac ⟨0, rfl⟩
  ν := Measure.dirac ⟨0, rfl⟩
  isFiniteMeasure_μ := inferInstance
  isFiniteMeasure_ν := inferInstance
  u _ _ := cu
  v _ _ := cv
  regular_u := ⟨univ, isOpen_univ, subset_univ _, continuousOn_const,
    fun _ _ => differentiableAt_const _, by
      simp only [fderiv_const_apply]
      exact continuousOn_const⟩
  regular_v := ⟨univ, isOpen_univ, subset_univ _, continuousOn_const,
    fun _ _ => differentiableAt_const _, by
      simp only [fderiv_const_apply]
      exact continuousOn_const⟩

variable {cu cv : ℝ}

-- The consumer type, the producer type and the quality.
def x₀ : (market cu cv).X := ⟨0, rfl⟩

def y₀ : (market cu cv).Y := ⟨0, rfl⟩

def z₀ : (market cu cv).Z₀ := ⟨0, rfl⟩

theorem eq_x₀ (x : (market cu cv).X) : x = x₀ := Subtype.ext x.2

theorem eq_y₀ (y : (market cu cv).Y) : y = y₀ := Subtype.ext y.2

theorem eq_z₀ (z : (market cu cv).Z₀) : z = z₀ := Subtype.ext z.2

-- There is one consumer type.
instance instUniqueX : Unique (market cu cv).X where
  default := x₀
  uniq := eq_x₀

-- There is one producer type.
instance instUniqueY : Unique (market cu cv).Y where
  default := y₀
  uniq := eq_y₀

-- The price `c` on the quality, and `0` at the two added points.
noncomputable def price (cu cv c : ℝ) : (market cu cv).PriceSystem where
  p := Sum.elim (fun _ => c) (fun _ => 0)
  continuous_p := continuous_const.sumElim continuous_const
  p_outDemand := rfl
  p_outSupply := rfl

@[simp] theorem utility_inl (x : (market cu cv).X) (z : (market cu cv).Z₀) :
    (market cu cv).utility x (Sum.inl z) = cu := rfl

@[simp] theorem utility_false (x : (market cu cv).X) :
    (market cu cv).utility x (Sum.inr false) = 0 := rfl

@[simp] theorem utility_true (x : (market cu cv).X) :
    (market cu cv).utility x (Sum.inr true) = -1 := rfl

@[simp] theorem cost_inl (y : (market cu cv).Y) (z : (market cu cv).Z₀) :
    (market cu cv).cost y (Sum.inl z) = cv := rfl

@[simp] theorem cost_false (y : (market cu cv).Y) : (market cu cv).cost y (Sum.inr false) = 1 :=
  rfl

@[simp] theorem cost_true (y : (market cu cv).Y) : (market cu cv).cost y (Sum.inr true) = 0 :=
  rfl

@[simp] theorem price_inl (c : ℝ) (z : (market cu cv).Z₀) : (price cu cv c).p (Sum.inl z) = c :=
  rfl

@[simp] theorem price_inr (c : ℝ) (b : Bool) : (price cu cv c).p (Sum.inr b) = 0 := rfl

theorem highestBid_eq (z : Choice (market cu cv).Z₀) :
    (market cu cv).highestBid z = (market cu cv).utility x₀ z := by
  rw [HedonicMarket.highestBid, ciSup_unique]
  rfl

theorem lowestAsk_eq (z : Choice (market cu cv).Z₀) :
    (market cu cv).lowestAsk z = (market cu cv).cost y₀ z := by
  rw [HedonicMarket.lowestAsk, ciInf_unique]
  rfl

-- The highest bid price of the quality is `2`, and its lowest ask price `1`.
example : (market 2 1).highestBid (Sum.inl z₀) = 2 := by
  rw [highestBid_eq, utility_inl]

example : (market 2 1).lowestAsk (Sum.inl z₀) = 1 := by
  rw [lowestAsk_eq, cost_inl]

-- A Dirac mass gives a set of pairs depending only on the choice the mass of its choice.
theorem dirac_snd_preimage {α : Type*} [MeasurableSpace α] {d : ℕ}
    {Z₀ : Set (EuclideanSpace ℝ (Fin d))} (a : α) (w : Choice Z₀) {S : Set (Choice Z₀)}
    (hS : MeasurableSet S) : Measure.dirac (a, w) (Prod.snd ⁻¹' S) = S.indicator 1 w := by
  rw [Measure.dirac_apply' _ (measurable_snd hS)]
  rfl

-- A Dirac mass carried by the graph of a correspondence `F`.
theorem dirac_notMem_graph {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {d : ℕ}
    {Z₀ : Set (EuclideanSpace ℝ (Fin d))} (a : α) (w : Choice Z₀) (F : α → Set (Choice Z₀))
    (hw : w ∈ F a) : Measure.dirac (a, w) {q | q.2 ∉ F q.1} = 0 := by
  rw [Measure.dirac_apply]
  simp [hw]

-- The marginal of a Dirac mass on the types.
theorem map_fst_dirac {α : Type*} [MeasurableSpace α] {d : ℕ}
    {Z₀ : Set (EuclideanSpace ℝ (Fin d))} (a : α) (w : Choice Z₀) :
    (Measure.dirac (a, w)).map Prod.fst = Measure.dirac a :=
  Measure.map_dirac' measurable_fst _

-- The price `3/2`, with all consumers buying and all producers selling the quality, is an
-- equilibrium.
example : (market 2 1).IsEquilibrium (price 2 1 (3 / 2)) (Measure.dirac (x₀, Sum.inl z₀))
    (Measure.dirac (y₀, Sum.inl z₀)) := by
  refine ⟨fun z hz => ?_, ⟨dirac_notMem_graph _ _ _ fun z' => ?_, map_fst_dirac _ _⟩,
    ⟨dirac_notMem_graph _ _ _ fun z' => ?_, map_fst_dirac _ _⟩, fun A hA => ?_⟩
  · rw [HedonicMarket.IsMarketable, highestBid_eq, lowestAsk_eq] at hz
    rw [highestBid_eq, lowestAsk_eq]
    rcases z with z | _ | _
    · norm_num
    · norm_num at hz
    · norm_num at hz
  · rcases z' with z' | _ | _ <;> norm_num
  · rcases z' with z' | _ | _ <;> norm_num
  · rw [dirac_snd_preimage _ _ hA.inl_image, dirac_snd_preimage _ _ hA.inl_image]

-- The price `3`, above the highest bid price `2` of the marketable quality, is not admissible.
example : ¬ (market 2 1).IsAdmissible (price 2 1 3) := by
  intro h
  have := (h (Sum.inl z₀) (by
    rw [HedonicMarket.IsMarketable, highestBid_eq, lowestAsk_eq]
    norm_num)).2
  rw [highestBid_eq] at this
  norm_num at this

-- The consumers buying the quality while the producers stay out do not clear the market.
example : ¬ (market 2 1).IsEquilibrium (price 2 1 (3 / 2)) (Measure.dirac (x₀, Sum.inl z₀))
    (Measure.dirac (y₀, Choice.outSupply)) := by
  rintro ⟨-, -, -, h⟩
  have := h univ MeasurableSet.univ
  rw [dirac_snd_preimage _ _ MeasurableSet.univ.inl_image,
    dirac_snd_preimage _ _ MeasurableSet.univ.inl_image] at this
  simp [Choice.outSupply] at this

-- With utility `1` and cost `2` the quality is not marketable.
example : ¬ (market 1 2).IsMarketable (Sum.inl z₀) := by
  rw [HedonicMarket.IsMarketable, highestBid_eq, lowestAsk_eq]
  norm_num

-- With utility `1` and cost `2`, the price `3/2` with everyone staying out is an equilibrium.
example : (market 1 2).IsEquilibrium (price 1 2 (3 / 2)) (Measure.dirac (x₀, Choice.outDemand))
    (Measure.dirac (y₀, Choice.outSupply)) := by
  refine ⟨fun z hz => ?_, ⟨dirac_notMem_graph _ _ _ fun z' => ?_, map_fst_dirac _ _⟩,
    ⟨dirac_notMem_graph _ _ _ fun z' => ?_, map_fst_dirac _ _⟩, fun A hA => ?_⟩
  · rw [HedonicMarket.IsMarketable, highestBid_eq, lowestAsk_eq] at hz
    rcases z with z | _ | _ <;> norm_num at hz
  · rcases z' with z' | _ | _ <;> norm_num [Choice.outDemand]
  · rcases z' with z' | _ | _ <;> norm_num [Choice.outSupply]
  · rw [dirac_snd_preimage _ _ hA.inl_image, dirac_snd_preimage _ _ hA.inl_image]
    simp [Choice.outDemand, Choice.outSupply]

end DomainsTest.Economics.Market.HedonicMarket
