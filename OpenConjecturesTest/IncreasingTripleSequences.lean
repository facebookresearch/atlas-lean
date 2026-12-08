/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import OpenConjectures.Combinatorics.IncreasingTripleSequences.Statement
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases

/-! Source interfaces, maximum attainment, and boundary checks for increasing triples. -/

namespace OpenConjecturesTest.IncreasingTripleSequences

open OpenConjectures.Combinatorics.IncreasingTripleSequences

private def lengths (n : ℕ) : Set ℕ :=
  {m | ∃ s : List (Fin 3 → ℕ),
    (∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) ∧ IsIncreasingTwo s ∧ s.length = m}

/-- Characterize the imported supremum using an explicit set of admissible lengths. -/
theorem maximum_interface (n : ℕ) : maximalLength n = sSup (lengths n) := by
  unfold maximalLength lengths
  congr 1
  ext m
  simp [and_assoc, and_comm]

/-- The empty sequence always makes the length set nonempty, including at n=0. -/
theorem lengths_nonempty (n : ℕ) : (lengths n).Nonempty := by
  exact ⟨0, [], by simp, by simp [IsIncreasingTwo], rfl⟩

/-- Irreflexivity prevents repetitions; injection into {1,…,n}³ bounds the length. -/
theorem length_bound (n : ℕ) (s : List (Fin 3 → ℕ))
    (hb : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (hs : IsIncreasingTwo s) :
    s.length ≤ n ^ 3 := by
  classical
  have hn : s.Nodup := List.nodup_iff_pairwise_ne.mpr (hs.imp fun {a b} hab he => by
    subst b
    obtain ⟨i, j, hij, hi, hj⟩ := hab
    exact (lt_irrefl (a i)) hi)
  let f : {a // a ∈ s} → Fin 3 → Fin n := fun a i =>
    ⟨a.val i - 1, by
      have hi : 1 ≤ a.val i ∧ a.val i ≤ n := hb a.val a.property ⟨i, rfl⟩
      omega⟩
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    funext i
    have hv := congrArg Fin.val (congrFun he i)
    change a.val i - 1 = b.val i - 1 at hv
    have ha : 1 ≤ a.val i ∧ a.val i ≤ n := hb a.val a.property ⟨i, rfl⟩
    have hb' : 1 ≤ b.val i ∧ b.val i ≤ n := hb b.val b.property ⟨i, rfl⟩
    omega
  have hm := (hn.attach.map hf).length_le_card
  simpa [Fintype.card_fun] using hm

/-- Boundedness rules out Nat.sSup's unbounded-set default value. -/
theorem lengths_bounded (n : ℕ) : BddAbove (lengths n) := by
  refine ⟨n ^ 3, ?_⟩
  rintro m ⟨s, hb, hs, rfl⟩
  exact length_bound n s hb hs

/-- The imported maximum is attained by an admissible sequence. -/
theorem maximum_attained (n : ℕ) : ∃ s : List (Fin 3 → ℕ),
    (∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) ∧
      IsIncreasingTwo s ∧ s.length = maximalLength n := by
  rw [maximum_interface]
  exact Nat.sSup_mem (lengths_nonempty n) (lengths_bounded n)

/-- The cardinality bound applies to the imported maximum, not just individual lists. -/
theorem maximum_le_cube (n : ℕ) : maximalLength n ≤ n ^ 3 := by
  rw [maximum_interface]
  apply csSup_le (lengths_nonempty n)
  rintro m ⟨s, hb, hs, rfl⟩
  exact length_bound n s hb hs

/-- The source includes every earlier/later pair; its cyclic example defeats adjacent-only tests. -/
theorem adjacent_is_insufficient :
    ltTwo ![1, 2, 3] ![2, 3, 1] ∧ ltTwo ![2, 3, 1] ![3, 1, 2] ∧
      ¬ IsIncreasingTwo [![1, 2, 3], ![2, 3, 1], ![3, 1, 2]] := by
  constructor
  · exact ⟨0, 1, by decide, by decide, by decide⟩
  constructor
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · simp only [IsIncreasingTwo, List.pairwise_cons, List.mem_cons]
    intro h
    have ht := h.1 ![3, 1, 2] (by simp)
    obtain ⟨i, j, hij, hi, hj⟩ := ht
    fin_cases i <;> fin_cases j <;> simp_all

/-- The cyclic triple set is pairwise comparable, yet its displayed order is not two-increasing. -/
example : List.Pairwise (fun a b : Fin 3 → ℕ => ltTwo a b ∨ ltTwo b a)
    [![1, 2, 3], ![2, 3, 1], ![3, 1, 2]] := by
  unfold ltTwo
  decide

example : ¬ ltTwo ![1, 2, 3] ![1, 2, 4] := by
  rintro ⟨i, j, hij, hi, hj⟩
  fin_cases i <;> fin_cases j <;> simp_all

example : IsIncreasingTwo ([] : List (Fin 3 → ℕ)) := by simp [IsIncreasingTwo]
example : IsIncreasingTwo [![1, 1, 1]] := by simp [IsIncreasingTwo]

/-- Zero has no admissible triple; one admits exactly one triple in a sequence. -/
theorem maximum_zero : maximalLength 0 = 0 := by
  have h := maximum_le_cube 0
  omega

theorem maximum_one : maximalLength 1 = 1 := by
  have hu := maximum_le_cube 1
  have hm : 1 ∈ lengths 1 := by
    refine ⟨[![1, 1, 1]], ?_, ?_, rfl⟩
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst a
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp
    · simp [IsIncreasingTwo]
  have hl := le_csSup (lengths_bounded 1) hm
  rw [← maximum_interface] at hl
  omega

/-- The source's n=4 list of length eight is genuinely admissible. -/
private def sourceEight : List (Fin 3 → ℕ) :=
  [![1, 1, 1], ![1, 2, 2], ![2, 1, 3], ![2, 2, 4],
    ![3, 3, 1], ![3, 4, 2], ![4, 3, 3], ![4, 4, 4]]

example : IsIncreasingTwo sourceEight := by
  unfold IsIncreasingTwo sourceEight ltTwo
  decide

example : ∀ a ∈ sourceEight, Set.range a ⊆ Set.Icc 1 4 := by
  intro a ha x hx
  obtain ⟨i, rfl⟩ := hx
  simp only [sourceEight, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> decide
/-- The source exponent n^(3/2) agrees with the imported cube of a real square root. -/
theorem source_exponent (n : ℕ) : Real.sqrt (n : ℝ) ^ 3 = (n : ℝ) ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3,
    ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

/-- The closed conjecture is exactly the source bound on every admissible sequence for every n. -/
theorem source_claim : conjecture ↔ ∀ n : ℕ,
    ∀ s : List (Fin 3 → ℕ), (∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) →
      IsIncreasingTwo s → (s.length : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
  constructor
  · intro h n s hb hs
    rw [← source_exponent]
    have hm : s.length ∈ lengths n := ⟨s, hb, hs, rfl⟩
    have hl := le_csSup (lengths_bounded n) hm
    rw [← maximum_interface] at hl
    have hr : (s.length : ℝ) ≤ (maximalLength n : ℝ) := by exact_mod_cast hl
    exact hr.trans (h n)
  · intro h n
    obtain ⟨s, hb, hs, he⟩ := maximum_attained n
    have hr := h n s hb hs
    rw [← source_exponent] at hr
    simpa only [he, maximalLengthLeStrong] using hr

end OpenConjecturesTest.IncreasingTripleSequences
