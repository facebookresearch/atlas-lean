/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import MathlibExt.Combinatorics.Additive.PerfectCoverEvenTail
import MathlibExt.Combinatorics.Additive.PerfectCoverUniqueSubsetSums

open MetaMathlibExt PerfectSubsetSumCover

private def x₀ : Fin 2 → ZMod 2 := ![1, 0]
private def x₁ : Fin 2 → ZMod 2 := ![0, 1]

private def s : Fin (2 + 2) → (Fin 2 → ZMod 2) × ZMod (2 ^ 2) :=
  ![(0, 1), (x₀, 1), (x₁, 0), (0, 2)]

-- In the two-odd-entry example the even tail consists of (x₁, 0) and (0, 2).
-- The empty subset represents zero; the full tail represents (x₁, 2).
example : coverCount (fun i : {i : Fin (2 + 2) // 2 ≤ i.val} => s i) 0 = 1 := by
  apply (coverCount_eq_one_iff _ _).mpr
  exact ⟨∅, Finset.sum_empty, by decide⟩

example : coverCount (fun i : {i : Fin (2 + 2) // 2 ≤ i.val} => s i) (x₁, 2) = 1 := by
  apply (coverCount_eq_one_iff _ _).mpr
  exact ⟨Finset.univ, by decide, by decide⟩

-- A one-entry perfect cover of ℤ₂ has an empty even tail, which still represents zero.
private def singleOdd : Fin (0 + 1) → (Fin 0 → ZMod 2) × ZMod (2 ^ 1) := fun _ => (0, 1)

example : coverCount (fun i : {i : Fin (0 + 1) // 1 ≤ i.val} => singleOdd i) 0 = 1 := by
  apply (coverCount_eq_one_iff _ _).mpr
  exact ⟨∅, Finset.sum_empty, by decide⟩

example : coverCount (fun i : {i : Fin (0 + 1) // 1 ≤ i.val} => singleOdd i) 0 = 1 := by
  have hs : IsPerfectMCover 1 singleOdd := by
    apply (coverCount_le_one_of_not_mem_oddCombinations (x := singleOdd) ?_).2
    · rw [Nat.card_eq_fintype_card]
      decide
    · intro i
      have hi : i = 0 := by
        apply Fin.ext
        have hi := i.isLt
        change i.val = 0
        omega
      subst i
      have hIio : Finset.Iio (0 : Fin (0 + 1)) = ∅ := by decide
      simp [hIio, singleOdd, oddCombinations_empty]
  exact perfectCover_even_tail_coverCount (m := 0) (n := 1) (k := 0)
    (by decide) hs (by decide) 0 (Submodule.zero_mem _) (by decide)

private def oddPairGenerators : Set (Fin 2 → ZMod 2) :=
  {v | ∃ i : Fin 4, 1 ≤ i.val ∧ i.val < 2 ∧ v = (s 0).1 + (s i).1}

private def evenTailGenerators : Set (Fin 2 → ZMod 2) :=
  {v | ∃ i : Fin 4, 2 ≤ i.val ∧ v = (s i).1}

-- The odd pair sums to x₀, and the two tail entries project to x₁ and zero.
private theorem oddPairGenerators_eq : oddPairGenerators = {x₀} := by
  ext v
  change (∃ i : Fin 4, 1 ≤ i.val ∧ i.val < 2 ∧ v = (s 0).1 + (s i).1) ↔ v = x₀
  have h : (s 0).1 + (s 1).1 = x₀ := by decide
  constructor
  · rintro ⟨i, hi₁, hi₂, rfl⟩
    have hi : i = 1 := Fin.ext (by omega)
    simpa only [hi] using h
  · rintro rfl
    exact ⟨1, by decide, by decide, h.symm⟩

private theorem evenTailGenerators_eq : evenTailGenerators = {x₁, 0} := by
  ext v
  change (∃ i : Fin 4, 2 ≤ i.val ∧ v = (s i).1) ↔ v = x₁ ∨ v = 0
  have h₂ : (s 2).1 = x₁ := by decide
  have h₃ : (s 3).1 = 0 := by decide
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i = 2 ∨ i = 3 := by
      have hbound := i.isLt
      by_cases he : i.val = 2
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (Fin.ext (by omega))
    rcases hi' with rfl | rfl
    · exact Or.inl h₂
    · exact Or.inr h₃
  · rintro (rfl | rfl)
    · exact ⟨2, by decide, h₂.symm⟩
    · exact ⟨3, by decide, h₃.symm⟩

-- Independently compute the two one-dimensional spans, their intersection, and their sum.
example :
    let U := Submodule.span (ZMod 2) oddPairGenerators
    let V := Submodule.span (ZMod 2) evenTailGenerators
    Module.finrank (ZMod 2) U = 1 ∧ Module.finrank (ZMod 2) V = 1 ∧ U ⊓ V = ⊥ ∧ U ⊔ V = ⊤ := by
  dsimp only
  rw [oddPairGenerators_eq, evenTailGenerators_eq]
  have hV : Submodule.span (ZMod 2) {x₁, 0} = Submodule.span (ZMod 2) {x₁} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro v (rfl | rfl)
      · exact Submodule.subset_span (Set.mem_singleton _)
      · exact Submodule.zero_mem _
    · exact Submodule.span_mono (by simp [Set.singleton_subset_iff])
  rw [hV]
  refine ⟨finrank_span_singleton (by decide), finrank_span_singleton (by decide), ?_, ?_⟩
  · apply le_antisymm ?_ bot_le
    intro v hv
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv.1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hv.2
    have hab := congrFun (ha.trans hb.symm) 0
    have ha₀ : a = 0 := by simpa [x₀, x₁, Pi.smul_apply, smul_eq_mul] using hab
    simp [← ha, ha₀]
  · apply top_unique
    intro v _
    have hv : v 0 • x₀ + v 1 • x₁ = v := by
      funext i
      fin_cases i <;> simp [x₀, x₁, smul_eq_mul]
    exact hv ▸ Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))

-- All sixteen subset sums of the four entries are distinct and exhaust the group.
private theorem s_isPerfect : IsPerfectMCover 1 s := by
  apply (isPerfectMCover_iff_coverCount 1 s).2
  let sums (I : Finset (Fin 4)) := ∑ i ∈ I, s i
  have h : Function.Bijective sums := by
    apply (Fintype.bijective_iff_injective_and_card sums).2
    refine ⟨?_, by decide⟩
    change ∀ I J : Finset (Fin 4), sums I = sums J → I = J
    decide
  exact fun g => (coverCount_eq_one_iff _ _).2 (h.existsUnique g)

example :
    let U := Submodule.span (ZMod 2) oddPairGenerators
    let V := Submodule.span (ZMod 2) evenTailGenerators
    Module.finrank (ZMod 2) U = 1 ∧ Module.finrank (ZMod 2) V = 1 ∧ U ⊓ V = ⊥ ∧ U ⊔ V = ⊤ :=
  perfectCover_odd_even_span (m := 2) (n := 2) (k := 1) (by decide) s_isPerfect (by decide)
