/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Matroid.Map
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Matroid.Entropic

open MeasureTheory
open scoped ENNReal NNReal

namespace EntropicMatroidTest

-- Match the summand in the public predicate, without adding a second entropy API.
private noncomputable def entropy {α : Type*} (p : PMF α) : ℝ≥0∞ :=
  ∑' a, p a * InformationTheory.surprisal (p a)

-- The countable sum agrees with the existing finite-alphabet entropy.
example {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) : entropy p = ENNReal.ofReal (InformationTheory.shannonEntropy p) := by
  rw [entropy, tsum_fintype, ← InformationTheory.crossEntropy,
    InformationTheory.crossEntropy_eq_shannonEntropy_add_klDiv]
  simp [InformationTheory.klDiv_self]

private theorem entropy_pure {α : Type*} (a : α) : entropy (PMF.pure a) = 0 := by
  classical
  unfold entropy
  rw [tsum_eq_single a]
  · simp [InformationTheory.surprisal]
  · intro b hb
    simp [PMF.pure_apply, hb]

private noncomputable def fairBit : PMF Bool :=
  PMF.ofFintype (fun _ ↦ 1 / 2) (by rw [Fintype.sum_bool, ENNReal.add_halves])

private theorem surprisal_half : InformationTheory.surprisal (1 / 2) = 1 := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ 0 := (ENNReal.half_pos one_ne_zero).ne'
  rw [InformationTheory.surprisal_of_ne_zero hhalf]
  simp [one_div, Real.logb_inv]

-- Relabeling the two fair atoms inside even an infinite alphabet gives one bit.
private theorem entropy_fairBit_map {α : Type*} (f : Bool → α) (hne : f false ≠ f true) :
    entropy (fairBit.map f) = 1 := by
  classical
  have hmass (a : α) : (fairBit.map f) a =
      (if a = f false then 1 / 2 else 0) + (if a = f true then 1 / 2 else 0) := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp [fairBit, add_comm]
  unfold entropy
  rw [tsum_eq_sum (s := {f false, f true})]
  · rw [Finset.sum_pair hne, hmass, hmass]
    simp only [ite_eq_left True.intro, ite_eq_right hne, ite_eq_right hne.symm, add_zero,
      zero_add, surprisal_half, mul_one, ENNReal.add_halves]
  · intro a ha
    simp [hmass, show a ≠ f false from fun h ↦ ha (by simp [h]),
      show a ≠ f true from fun h ↦ ha (by simp [h])]

-- A single coordinate with values n + 1 of mass 2 ^ (-(n + 1)) has joint entropy two.
private def singletonMatroid : Matroid Bool := Matroid.freeOn {true}

private noncomputable def geometric : PMF ℕ :=
  ⟨fun n ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1), CompleteLattice.summable.hasSum_iff.mpr (by
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.inv_mul_cancel] <;> simp)⟩

private theorem geometric_apply (n : ℕ) : geometric n = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := rfl

private theorem entropy_map_injective {α β : Type*} (p : PMF α) {f : α → β}
    (hf : Function.Injective f) : entropy (p.map f) = entropy p := by
  classical
  have hmass (a : α) : (p.map f) (f a) = p a := by
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro b hb
      simp [hf.ne_iff.mpr (Ne.symm hb)]
  unfold entropy
  rw [← hf.tsum_eq]
  · simp [hmass]
  · intro y hy
    by_contra hout
    apply hy
    have hzero : (p.map f) y = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun a ↦ ?_
      have hya : y ≠ f a := fun h ↦ hout ⟨a, h.symm⟩
      simp [hya]
    simp [hzero]

private theorem geometric_surprisal (n : ℕ) :
    InformationTheory.surprisal (geometric n) = (n : ℝ≥0∞) + 1 := by
  rw [geometric_apply]
  have hn : (2⁻¹ : ℝ≥0∞) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by simp)
  rw [InformationTheory.surprisal_of_ne_zero hn, ENNReal.toReal_pow, ENNReal.toReal_inv,
    Real.logb_pow, Real.logb_inv]
  have htwo : ENNReal.toReal 2 = 2 := by simp
  rw [htwo, Real.logb_self_eq_one one_lt_two]
  rw [show -((↑(n + 1) : ℝ) * -1) = ((n + 1 : ℕ) : ℝ) by ring, ENNReal.ofReal_natCast]
  push_cast
  rfl

private theorem entropy_geometric : entropy geometric = 2 := by
  unfold entropy
  simp_rw [geometric_surprisal, geometric_apply]
  have hr : ‖(2⁻¹ : ℝ)‖ < 1 := by norm_num
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) * (2⁻¹ : ℝ) ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hreal : ∑' n : ℕ, ((n : ℝ) + 1) * (2⁻¹ : ℝ) ^ (n + 1) = 2 := by
    have hs' := hs.tsum_eq_zero_add
    simp only [CharP.cast_eq_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one] at hs'
    rw [← hs', tsum_coe_mul_geometric_of_norm_lt_one hr]
    norm_num
  have hnonneg : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) * (2⁻¹ : ℝ) ^ (n + 1) := fun n ↦ by positivity
  have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * (2⁻¹ : ℝ) ^ (n + 1)) := by
    simpa using (summable_nat_add_iff 1).mpr hs
  have hcast (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ (n + 1) * ((n : ℝ≥0∞) + 1) =
      ENNReal.ofReal (((n : ℝ) + 1) * (2⁻¹ : ℝ) ^ (n + 1)) := by
    rw [ENNReal.ofReal_mul (by positivity), mul_comm]
    congr 1
    · rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    · rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
  simp_rw [hcast]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum, hreal, ENNReal.ofReal_ofNat]

-- The geometric law has infinite support, so this exercises both the countable sum and
-- the factor of one half. We label its value n + 1 by n, which leaves its entropy unchanged.
example : singletonMatroid.IsEntropic := by
  let encode : ℕ → singletonMatroid.E → ℕ := fun n _ ↦ n
  refine ⟨⟨Set.toFinite _⟩, geometric.map encode, (2 : ℝ≥0)⁻¹, by norm_num, ?_⟩
  intro S hS
  let restrict : (singletonMatroid.E → ℕ) → S → ℕ := Set.domRestrict₂ (π := fun _ ↦ ℕ) hS
  change (singletonMatroid.eRk S : ℝ≥0∞) = (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
    entropy ((geometric.map encode).map restrict)
  rw [PMF.map_comp]
  rcases S.eq_empty_or_nonempty with h0 | hne
  · subst S
    have hconst : restrict ∘ encode = Function.const ℕ (fun _ ↦ 0) := by
      funext n e
      exact False.elim e.property
    rw [Matroid.eRk_empty, ENat.toENNReal_zero, hconst, PMF.map_const, entropy_pure, mul_zero]
  · obtain ⟨e, he⟩ := hne
    have hinj : Function.Injective (restrict ∘ encode) := fun _ _ h ↦ congrFun h ⟨e, he⟩
    have he' : e = true := Set.mem_singleton_iff.mp (hS he)
    have hsingle : S = {true} :=
      Set.Subset.antisymm hS (Set.singleton_subset_iff.mpr (he' ▸ he))
    have hrank : singletonMatroid.eRk S = 1 := by
      change (Matroid.freeOn ({true} : Set Bool)).eRk S = 1
      rw [Matroid.eRk_freeOn (Y := ({true} : Set Bool)) hS, hsingle, Set.encard_singleton]
    rw [hrank, ENat.toENNReal_one, entropy_map_injective geometric hinj, entropy_geometric,
      ENNReal.coe_inv two_ne_zero]
    simp [ENNReal.inv_mul_cancel]

-- An empty ground set in a nonempty ambient type requires no coordinate values.
example : (Matroid.emptyOn Bool).IsEntropic := by
  refine ⟨⟨Set.toFinite _⟩, PMF.pure (fun _ ↦ 0), 1, zero_lt_one, ?_⟩
  intro S hS
  have hS0 : S = ∅ := Set.subset_empty_iff.mp hS
  subst S
  change ((Matroid.emptyOn Bool).eRk ∅ : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) *
    entropy ((PMF.pure _).map _)
  rw [Matroid.eRk_empty, ENat.toENNReal_zero, PMF.pure_map, entropy_pure, mul_zero]

-- Pulling back one free point along a constant map gives two parallel nonloops.
private def parallelPair : Matroid Bool := (Matroid.freeOn ({()} : Set Unit)).comap (fun _ ↦ ())

private theorem parallelPair_rank {S : Set Bool} (hS : S.Nonempty) : parallelPair.eRk S = 1 := by
  obtain ⟨e, he⟩ := hS
  have hi : parallelPair.Indep {e} := by
    rw [parallelPair, Matroid.comap_indep_iff]
    simp
  apply le_antisymm
  · apply Matroid.eRk_le_iff.mpr
    intro I _ hI
    rw [parallelPair, Matroid.comap_indep_iff] at hI
    exact Set.encard_le_one_iff.mpr fun x y hx hy ↦ hI.2 hx hy rfl
  · simpa using hi.encard_le_eRk_of_subset (Set.singleton_subset_iff.mpr he)

-- Both coordinates carry the same fair bit. Every nonempty subtuple, including the full
-- pair, has one bit of joint entropy; the empty subtuple has entropy zero.
example : parallelPair.IsEntropic := by
  let encode : Bool → parallelPair.E → ℕ := fun b _ ↦ if b then 1 else 0
  refine ⟨⟨Set.toFinite _⟩, fairBit.map encode, 1, zero_lt_one, ?_⟩
  intro S hS
  let restrict : (parallelPair.E → ℕ) → S → ℕ := Set.domRestrict₂ (π := fun _ ↦ ℕ) hS
  change (parallelPair.eRk S : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) *
    entropy ((fairBit.map encode).map restrict)
  rw [ENNReal.coe_one, one_mul, PMF.map_comp]
  rcases S.eq_empty_or_nonempty with h0 | hn
  · subst S
    have hconst : restrict ∘ encode = Function.const Bool (fun _ ↦ 0) := by
      funext b e
      exact False.elim e.property
    rw [Matroid.eRk_empty, ENat.toENNReal_zero, hconst, PMF.map_const, entropy_pure]
  · rw [parallelPair_rank hn, ENat.toENNReal_one]
    obtain ⟨e, he⟩ := hn
    symm
    apply entropy_fairBit_map
    intro h
    have := congrFun h ⟨e, he⟩
    simp [restrict, encode] at this

end EntropicMatroidTest
