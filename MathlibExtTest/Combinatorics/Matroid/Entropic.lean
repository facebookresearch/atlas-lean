/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matroid.Entropic
import Mathlib.Combinatorics.Matroid.Map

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

-- The free matroid on one point has rank one. A fair bit at that point realizes
-- the rank, while the projection to the empty tuple is deterministic.
private def singletonMatroid : Matroid Bool := Matroid.freeOn {true}

private instance : singletonMatroid.Finite := ⟨by simp [singletonMatroid]⟩

example : singletonMatroid.IsEntropic := by
  let encode : Bool → singletonMatroid.E → ℕ := fun b _ ↦ if b then 1 else 0
  refine ⟨fairBit.map encode, 1, zero_lt_one, ?_⟩
  intro S hS
  let restrict : (singletonMatroid.E → ℕ) → S → ℕ := fun x e ↦ x ⟨e, hS e.property⟩
  change (singletonMatroid.eRk S : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) *
    entropy ((fairBit.map encode).map restrict)
  rw [ENNReal.coe_one, one_mul, PMF.map_comp]
  rcases S.eq_empty_or_nonempty with h0 | hne
  · subst S
    have hconst : restrict ∘ encode = Function.const Bool (fun _ ↦ 0) := by
      funext b e
      exact False.elim e.property
    rw [Matroid.eRk_empty, ENat.toENNReal_zero, hconst, PMF.map_const, entropy_pure]
  · obtain ⟨e, he⟩ := hne
    have he' : e = true := Set.mem_singleton_iff.mp (hS he)
    have hsingle : S = {true} :=
      Set.Subset.antisymm hS (Set.singleton_subset_iff.mpr (he' ▸ he))
    have hrank : singletonMatroid.eRk S = 1 := by
      change (Matroid.freeOn ({true} : Set Bool)).eRk S = 1
      rw [Matroid.eRk_freeOn (Y := ({true} : Set Bool)) hS, hsingle, Set.encard_singleton]
    rw [hrank, ENat.toENNReal_one]
    symm
    apply entropy_fairBit_map
    intro h
    have := congrFun h ⟨e, he⟩
    simp [restrict, encode] at this

-- An empty ground set in a nonempty ambient type requires no coordinate values.
example : (Matroid.emptyOn Bool).IsEntropic := by
  refine ⟨PMF.pure (fun _ ↦ 0), 1, zero_lt_one, ?_⟩
  intro S hS
  have hS0 : S = ∅ := Set.subset_empty_iff.mp hS
  subst S
  change ((Matroid.emptyOn Bool).eRk ∅ : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) *
    entropy ((PMF.pure _).map _)
  rw [Matroid.eRk_empty, ENat.toENNReal_zero, PMF.pure_map, entropy_pure, mul_zero]

-- Pulling back one free point along a constant map gives two parallel nonloops.
private def parallelPair : Matroid Bool := (Matroid.freeOn ({()} : Set Unit)).comap (fun _ ↦ ())

private instance : parallelPair.Finite := ⟨Set.toFinite _⟩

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
  refine ⟨fairBit.map encode, 1, zero_lt_one, ?_⟩
  intro S hS
  let restrict : (parallelPair.E → ℕ) → S → ℕ := fun x e ↦ x ⟨e, hS e.property⟩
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
