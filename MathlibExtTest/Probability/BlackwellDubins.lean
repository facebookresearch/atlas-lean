/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BlackwellDubins
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Tactic

/-! # Dominating a finite observation versus dominating an entire path -/

open MeasureTheory ProbabilityTheory Filter Set Topology
open MathlibExt.Probability.TotalVariationDistance
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BlackwellDubins

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev coin := bernoulliMeasure true false half
private lemma mass (b : Bool) : coin.real {b} = 1 / 2 := by
  rw [measureReal_def]; cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem half
      (measurableSet_singleton _) (by simp) (by simp)]
    norm_num [half, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  · rw [bernoulliMeasure_apply_of_mem_of_notMem half
      (measurableSet_singleton _) (by simp) (by simp)]
    norm_num [half, unitInterval.coe_toNNReal]

private lemma dirac_ac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure α} {a : α} (ha : μ {a} ≠ 0) : Measure.dirac a ≪ μ := by
  intro s hs; have hh : a ∉ s := fun h ↦ ha (measure_mono_null (singleton_subset_iff.2 h) hs)
  simp [Measure.dirac_apply, hh]

-- A constant observation leaves the fair coin and the point mass at heads at TV distance 1/2.
-- The full likelihood takes values 2 and 0. Both are used in the prior expectation.
example : let g (_ : Bool) := ()
    totalVariationDist (condDistrib id g (Measure.dirac true) ()) (condDistrib id g coin ()) =
      1 / 2 := by
  intro g
  have hac : Measure.dirac true ≪ coin := dirac_ac (fun he ↦ by
    have hh := mass true; rw [measureReal_def, he] at hh; norm_num at hh)
  let Q := Measure.dirac true
  let f (b : Bool) := (Q.rnDeriv coin b).toReal
  have hf (b : Bool) : f b = if b then 2 else 0 := by
    have he := Measure.setIntegral_toReal_rnDeriv hac ({b} : Set Bool)
    rw [integral_singleton, mass] at he; cases b <;>
      norm_num [Q, measureReal_def, Measure.dirac_apply, Set.indicator_apply, smul_eq_mul]
        at he ⊢ <;>
      dsimp [f, Q] <;> linarith
  have hh := (posterior_tv_likelihood_identity coin Q hac g measurable_const).2
  change 2 * (∫ _ : Bool, totalVariationDist (condDistrib id g Q ())
      (condDistrib id g coin ()) ∂Q) =
    ∫ b, |f b - coin[f | MeasurableSpace.comap g inferInstance] b| ∂coin at hh
  have hm : (MeasurableSpace.comap g inferInstance : MeasurableSpace Bool) = ⊥ :=
    MeasurableSpace.comap_const ()
  rw [hm, condExp_bot, integral_const, integral_bernoulliMeasure, integral_bernoulliMeasure] at hh
  rw [probReal_univ, one_smul] at hh; norm_num [hf, half, smul_eq_mul] at hh
  change totalVariationDist (condDistrib id g Q ()) (condDistrib id g coin ()) = _; linarith

-- Observing the coin itself gives a fair-prior history of mass 1/2 that the point mass
-- at heads rules out. The product identity holds there without choosing a posterior at tails.
example : let Q := Measure.dirac true
    let L := fun b : Bool ↦ (Q.rnDeriv coin b).toReal
    let z := coin[L | MeasurableSpace.comap (id : Bool → Bool) Bool.instMeasurableSpace]
    let D := totalVariationDist (condDistrib id id Q false) (condDistrib id id coin false)
    coin.real {false} = 1 / 2 ∧ z false = 0 ∧
      2 * z false * D = coin[fun b ↦ |L b - z b| |
        MeasurableSpace.comap (id : Bool → Bool) Bool.instMeasurableSpace] false := by
  intro Q L z D
  have pos (b : Bool) : coin {b} ≠ 0 := fun he ↦ by
    have hh := mass b; rw [measureReal_def, he] at hh; norm_num at hh
  have hac : Q ≪ coin := dirac_ac (pos true)
  have eqz : z = L := by
    dsimp only [z]; rw [MeasurableSpace.comap_id]
    exact condExp_of_stronglyMeasurable le_rfl
      (Measure.measurable_rnDeriv Q coin).ennreal_toReal.stronglyMeasurable
      Measure.integrable_toReal_rnDeriv
  have he := Measure.setIntegral_toReal_rnDeriv hac ({false} : Set Bool)
  rw [integral_singleton, mass] at he
  change (1 / 2 : ℝ) • L false = Q.real {false} at he
  have hz : Q.real {false} = 0 := by simp [Q, measureReal_def]
  have hz' : z false = 0 := by rw [eqz]; rw [hz, smul_eq_mul] at he; linarith
  have mult := (posterior_tv_likelihood_identity coin Q hac id measurable_id).1
  exact ⟨mass false, hz', ae_iff_of_countable.mp mult false (pos false)⟩

private noncomputable abbrev P := Measure.infinitePi (fun _ : ℕ ↦ coin)
private abbrev heads : ℕ → Bool := fun _ ↦ true
private abbrev h (n : ℕ) := Preorder.restrictLe (π := fun _ : ℕ ↦ Bool) n
private lemma prefix_mass (n : ℕ) : P.map (h n) {h n heads} = (coin {true}) ^ (n + 1) := by
  change (P.map (Set.Iic n).domRestrict) {h n heads} = _
  rw [P, Measure.infinitePi_map_restrict', Measure.infinitePi_singleton_of_fintype]
  simp [h, heads, Preorder.restrictLe, Nat.card_Iic]

-- Every observed all-heads prefix has positive fair-coin probability, but the infinite
-- all-heads path is null. Local absolute continuity therefore does not imply merging.
example : let Q := Measure.dirac heads
    (∀ n, Q.map (h n) ≪ P.map (h n)) ∧ ¬ (∀ᵐ ω ∂Q,
      Tendsto (fun n ↦ totalVariationDist (condDistrib id (h n) Q (h n ω))
        (condDistrib id (h n) P (h n ω))) atTop (𝓝 0)) := by
  intro Q
  have he : coin {true} = ENNReal.ofReal (1 / 2) := by
    rw [← mass true, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hl (n) : Q.map (h n) ≪ P.map (h n) := by
    rw [show Q.map (h n) = Measure.dirac (h n heads) from Measure.map_dirac _]
    apply dirac_ac; rw [prefix_mass, he]; positivity
  have hb (n : ℕ) : P {heads} ≤ (coin {true}) ^ (n + 1) := by
    rw [← prefix_mass, Measure.map_apply (Preorder.measurable_restrictLe n)
      (measurableSet_singleton _)]
    exact measure_mono (singleton_subset_iff.2 rfl)
  have hlt : coin {true} < 1 := by rw [he, ENNReal.ofReal_lt_one]; norm_num
  have ht := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt).comp (tendsto_add_atTop_nat 1)
  have hzero : P {heads} = 0 := nonpos_iff_eq_zero.1 (ge_of_tendsto ht (Eventually.of_forall hb))
  refine ⟨hl, fun hm ↦ ?_⟩; have hh := (blackwell_dubins_merging P Q).2 ⟨hl, hm⟩ hzero
  simp [Q] at hh

end MathlibExtTest.Probability.BlackwellDubins
