/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.NatarajanLemma

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Card

/-!
# Natarajan's lemma (tests)

Concrete instances of the binomial-sum bound `natarajan_lemma_sum`: the binary
case on a repeated sample, the polynomial refinement with three labels, and a
constant class with a proved dimension bound.
-/

@[expose] public section

namespace CSLibExtTest.ComputerScience.NatarajanLemma

open Cslib.MachineLearning.PACLearning

/-- Sample points with a repeat: `0, 1, 0`. -/
def x3 : Fin 3 → Fin 2 :=
  fun i => if i = 0 then 0 else if i = 1 then 1 else 0

/-- Sample points with repeats: `0, 1, 0, 1`. -/
def x4 : Fin 4 → Fin 2 :=
  fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 0 else 1

/-- The full class over two points shatters nothing of size three. -/
theorem ndim_univ_fin2 : NDimLE (Set.univ : ConceptClass (Fin 2) (Fin 2)) 2 := by
  intro s hs _
  have hle : s.card ≤ Fintype.card (Fin 2) := Finset.card_le_univ s
  rw [Fintype.card_fin] at hle
  omega

/-- The full class over two points with three labels shatters nothing of size three. -/
theorem ndim_univ_fin2_fin3 :
    NDimLE (Set.univ : ConceptClass (Fin 2) (Fin 3)) 2 := by
  intro s hs _
  have hle : s.card ≤ Fintype.card (Fin 2) := Finset.card_le_univ s
  rw [Fintype.card_fin] at hle
  omega

/-- Binary case: the class realizes at most the Sauer–Shelah sum, via the binomial sum. -/
theorem binary_r_le_S_via_B :
    (((fun c : Fin 2 → Fin 2 => fun i : Fin 3 => c (x3 i)) ''
      (Set.univ : ConceptClass (Fin 2) (Fin 2))).ncard) ≤
      (∑ i ∈ Finset.range (2 + 1), Nat.choose 3 i) := by
  have h := natarajan_lemma_sum (Set.univ : ConceptClass (Fin 2) (Fin 2)) 2
    ndim_univ_fin2 3 x3
  obtain ⟨hrB, -, hbin⟩ := h
  have hk2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [hk2] at hrB hbin
  obtain ⟨hBS, -⟩ := hbin rfl
  calc (((fun c : Fin 2 → Fin 2 => fun i : Fin 3 => c (x3 i)) ''
        (Set.univ : ConceptClass (Fin 2) (Fin 2))).ncard)
      ≤ (∑ i ∈ Finset.range (2 + 1), Nat.choose 3 i * (Nat.choose 2 2) ^ i) := hrB
    _ = (∑ i ∈ Finset.range (2 + 1), Nat.choose 3 i) := hBS

/-- Binary case: at most seven evaluation vectors on a repeated sample of three. -/
theorem binary_bound :
    (((fun c : Fin 2 → Fin 2 => fun i : Fin 3 => c (x3 i)) ''
      (Set.univ : ConceptClass (Fin 2) (Fin 2))).ncard) ≤ 7 := by
  have h := natarajan_lemma_sum (Set.univ : ConceptClass (Fin 2) (Fin 2)) 2
    ndim_univ_fin2 3 x3
  obtain ⟨-, -, hbin⟩ := h
  have hk2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [hk2] at hbin
  obtain ⟨-, hrS⟩ := hbin rfl
  have hS7 : (∑ i ∈ Finset.range (2 + 1), Nat.choose 3 i) = 7 := by decide
  rw [hS7] at hrS
  exact hrS

/-- Three labels: at most 67 evaluation vectors on a repeated sample of four. -/
theorem trinary_bound :
    (((fun c : Fin 2 → Fin 3 => fun i : Fin 4 => c (x4 i)) ''
      (Set.univ : ConceptClass (Fin 2) (Fin 3))).ncard) ≤ 67 := by
  have h := natarajan_lemma_sum (Set.univ : ConceptClass (Fin 2) (Fin 3)) 2
    ndim_univ_fin2_fin3 4 x4
  obtain ⟨hrB, -, -⟩ := h
  have hk3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  rw [hk3] at hrB
  have hB67 : (∑ i ∈ Finset.range (2 + 1),
      Nat.choose 4 i * (Nat.choose 3 2) ^ i) = 67 := by decide
  rw [hB67] at hrB
  exact hrB

/-- Three labels: the polynomial refinement bounds the class itself. -/
theorem trinary_poly_refined :
    (((fun c : Fin 2 → Fin 3 => fun i : Fin 4 => c (x4 i)) ''
      (Set.univ : ConceptClass (Fin 2) (Fin 3))).ncard) ≤ 891 ∧
    (((fun c : Fin 2 → Fin 3 => fun i : Fin 4 => c (x4 i)) ''
      (Set.univ : ConceptClass (Fin 2) (Fin 3))).ncard) ≤ (4 + 1) ^ 2 * 3 ^ (2 * 2) := by
  have h := natarajan_lemma_sum (Set.univ : ConceptClass (Fin 2) (Fin 3)) 2
    ndim_univ_fin2_fin3 4 x4
  obtain ⟨hrB, hpoly, -⟩ := h
  have hk3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  rw [hk3] at hrB hpoly
  obtain ⟨hB, hS⟩ := hpoly (by decide : (1 : ℕ) ≤ 3)
  have hS11 : (∑ i ∈ Finset.range (2 + 1), Nat.choose 4 i) = 11 := by decide
  have e81 : (3 : ℕ) ^ (2 * 2) = 81 := by decide
  have hrS : (((fun c : Fin 2 → Fin 3 => fun i : Fin 4 => c (x4 i)) ''
      (Set.univ : ConceptClass (Fin 2) (Fin 3))).ncard) ≤
      (∑ i ∈ Finset.range (2 + 1), Nat.choose 4 i) * 3 ^ (2 * 2) :=
    hrB.trans hB
  have hR891 : (∑ i ∈ Finset.range (2 + 1), Nat.choose 4 i) * 3 ^ (2 * 2) = 891 := by
    rw [hS11, e81]
  have hr891 : (((fun c : Fin 2 → Fin 3 => fun i : Fin 4 => c (x4 i)) ''
      (Set.univ : ConceptClass (Fin 2) (Fin 3))).ncard) ≤ 891 := by
    rw [← hR891]
    exact hrS
  have hrPoly : (((fun c : Fin 2 → Fin 3 => fun i : Fin 4 => c (x4 i)) ''
      (Set.univ : ConceptClass (Fin 2) (Fin 3))).ncard) ≤ (4 + 1) ^ 2 * 3 ^ (2 * 2) :=
    hrS.trans hS
  exact ⟨hr891, hrPoly⟩

/-- Constant labelings over two points. -/
abbrev constClass : ConceptClass (Fin 2) (Fin 2) :=
  {c | ∃ a : Fin 2, c = fun _ => a}

/-- The constant class has dimension at most one: singletons may shatter,
pairs do not. -/
theorem ndim_consts : NDimLE constClass 1 := by
  intro s hs hsh
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (by omega : s.card = 2)
  obtain ⟨f₀, f₁, hne, hwit⟩ := hsh
  obtain ⟨h₁, mh₁, h1₁, -⟩ := hwit {a, b} (fun y hy => hy)
  obtain ⟨a₁, rfl⟩ := mh₁
  have hall1 : ∀ x ∈ ({a, b} : Finset (Fin 2)), a₁ = f₁ x :=
    fun x hx => h1₁ x hx
  obtain ⟨h₀, mh₀, -, h0₀⟩ := hwit ∅ (Finset.empty_subset _)
  obtain ⟨a₀, rfl⟩ := mh₀
  have hall0 : ∀ x ∈ ({a, b} : Finset (Fin 2)), a₀ = f₀ x :=
    fun x hx => h0₀ x hx (Finset.notMem_empty x)
  have hmem_a : a ∈ ({a, b} : Finset (Fin 2)) := by simp
  have hmem_b : b ∈ ({a, b} : Finset (Fin 2)) := by simp
  have hne01 : a₀ ≠ a₁ := by
    intro hcon
    exact hne a hmem_a ((hall0 a hmem_a).symm.trans (hcon.trans (hall1 a hmem_a)))
  have hsub : ({a} : Finset (Fin 2)) ⊆ {a, b} := by
    intro y hy
    rw [Finset.mem_singleton.mp hy]
    simp
  obtain ⟨h₂, mh₂, h2₁, h2₀⟩ := hwit {a} hsub
  obtain ⟨a₂, rfl⟩ := mh₂
  have ea1 : a₂ = a₁ := (h2₁ a (by simp)).trans (hall1 a hmem_a).symm
  have hnem : b ∉ ({a} : Finset (Fin 2)) :=
    fun h => hab (Finset.mem_singleton.mp h).symm
  have ea0 : a₂ = a₀ := (h2₀ b hmem_b hnem).trans (hall0 b hmem_b).symm
  exact hne01 (ea0.symm.trans ea1)

/-- Constants realize at most three vectors (the binomial sum) on two points. -/
theorem consts_bound :
    (((fun c : Fin 2 → Fin 2 => fun i : Fin 2 => c (id i)) ''
      constClass).ncard) ≤ 3 := by
  have h := natarajan_lemma_sum constClass 1 ndim_consts 2 id
  obtain ⟨hrB, -, -⟩ := h
  have hk2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [hk2] at hrB
  have hB3 : (∑ i ∈ Finset.range (1 + 1),
      Nat.choose 2 i * (Nat.choose 2 2) ^ i) = 3 := by decide
  rw [hB3] at hrB
  exact hrB

/-- Constants: the class realizes at most the Sauer–Shelah sum, via the binomial sum. -/
theorem consts_r_le_S_via_B :
    (((fun c : Fin 2 → Fin 2 => fun i : Fin 2 => c (id i)) ''
      constClass).ncard) ≤ (∑ i ∈ Finset.range (1 + 1), Nat.choose 2 i) := by
  have h := natarajan_lemma_sum constClass 1 ndim_consts 2 id
  obtain ⟨hrB, -, hbin⟩ := h
  have hk2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [hk2] at hrB hbin
  obtain ⟨hBS, -⟩ := hbin rfl
  calc (((fun c : Fin 2 → Fin 2 => fun i : Fin 2 => c (id i)) ''
        constClass).ncard)
      ≤ (∑ i ∈ Finset.range (1 + 1), Nat.choose 2 i * (Nat.choose 2 2) ^ i) := hrB
    _ = (∑ i ∈ Finset.range (1 + 1), Nat.choose 2 i) := hBS

end CSLibExtTest.ComputerScience.NatarajanLemma
