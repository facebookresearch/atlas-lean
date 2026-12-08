/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.DualHellyNumber

/-!
# Tests for the dual Helly number of a concept class

The singleton class on `ℕ` has hollow star number strictly below its dual
Helly number; halfspaces in `ℝ⁰` and `ℝ¹` have hollow star numbers `2` and
`3`; the constant-`true` class has both numbers equal to `1`, with equality
through the finite case; and the two-constant class is Helly-closed, with
equality through the closed case.

Source: O. Bousquet, S. Hanneke, S. Moran and N. Zhivotovskiy,
*Proper Learning, Helly Number, and an Optimal SVM Bound*, COLT 2020,
arXiv:2005.11818, Definitions 2 and 3, Lemma 5 and Examples 1 and 3.
-/

namespace MathlibExtTest.ComputerScience.DualHellyNumber

open Cslib.MachineLearning.PACLearning

/-- The singleton class has hollow star number strictly below its dual Helly
number. -/
private theorem singleton_strict :
    hollowStarNumber (Set.range fun (t x : ℕ) => decide (x = t)) <
      dualHellyNumber (Set.range fun (t x : ℕ) => decide (x = t)) := by
  obtain ⟨-, -, hsing, -⟩ := hollowStarNumber_le_dualHellyNumber (∅ : ConceptClass ℕ Bool)
  rw [hsing.1, hsing.2]
  decide

/-- Halfspaces in `ℝ⁰` have hollow star number `2`. -/
private theorem halfspaces_zero : hollowStarNumber (halfspaces 0) = 2 := by
  obtain ⟨-, -, -, hhalf⟩ := hollowStarNumber_le_dualHellyNumber (∅ : ConceptClass ℕ Bool)
  have h0 := hhalf 0
  have heq : (((0 : ℕ)) : ℕ∞) + 2 = 2 := by decide
  rw [heq] at h0
  exact h0

/-- Halfspaces in `ℝ¹` have hollow star number `3`. -/
private theorem halfspaces_one : hollowStarNumber (halfspaces 1) = 3 := by
  obtain ⟨-, -, -, hhalf⟩ := hollowStarNumber_le_dualHellyNumber (∅ : ConceptClass ℕ Bool)
  have h1 := hhalf 1
  have heq : (((1 : ℕ)) : ℕ∞) + 2 = 3 := by decide
  rw [heq] at h1
  exact h1

/-- Every inconsistent sample of the constant-`true` class has an inconsistent
subset of size at most one. -/
private theorem constTrue_bound : ∀ S : Set (ℕ × Bool),
    setVersionSpace {fun _ => true} S = ∅ → ∃ W ⊆ S,
      W.encard ≤ ((1 : ℕ) : ℕ∞) ∧ setVersionSpace {fun _ => true} W = ∅ := by
  classical
  intro S hS
  have hex : ∃ p ∈ S, p.2 = false := by
    by_contra hcon
    have hmem : (fun _ => true) ∈ setVersionSpace {fun _ => true} S := by
      refine ⟨Set.mem_singleton _, fun p hp => ?_⟩
      have hp2 : p.2 = true := by
        by_contra hcon2
        have hp2f : p.2 = false := Bool.eq_false_iff.mpr hcon2
        exact hcon ⟨p, hp, hp2f⟩
      exact hp2.symm
    rw [hS] at hmem
    exact Set.notMem_empty _ hmem
  obtain ⟨p, hpS, hp2⟩ := hex
  refine ⟨{p}, Set.singleton_subset_iff.mpr hpS, ?_, ?_⟩
  · rw [Set.encard_singleton, ← Nat.cast_one]
  · rw [Set.eq_empty_iff_forall_notMem]
    intro h hh
    obtain ⟨hhH, hhagree⟩ := hh
    rw [Set.mem_singleton_iff] at hhH
    subst hhH
    have hag := hhagree p (Set.mem_singleton p)
    rw [hp2] at hag
    change true = false at hag
    exact absurd hag (by decide)

/-- The constant-`true` class has no inconsistent-subset bound of zero. -/
private theorem constTrue_not_bound_zero :
    ¬ (∀ S : Set (ℕ × Bool), setVersionSpace {fun _ => true} S = ∅ → ∃ W ⊆ S,
      W.encard ≤ ((0 : ℕ) : ℕ∞) ∧ setVersionSpace {fun _ => true} W = ∅) := by
  classical
  intro hP
  have hS₀ : setVersionSpace {fun _ => true} ({(0, false)} : Set (ℕ × Bool)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro h hh
    obtain ⟨hhH, hhagree⟩ := hh
    rw [Set.mem_singleton_iff] at hhH
    subst hhH
    have hag := hhagree (0, false) (Set.mem_singleton (0, false))
    change true = false at hag
    exact absurd hag (by decide)
  obtain ⟨W, hWS, hWle, hW⟩ := hP _ hS₀
  have hWne : W ≠ ∅ := by
    intro hcon
    rw [hcon] at hW
    have hmem : (fun _ => true) ∈
        setVersionSpace {fun _ => true} (∅ : Set (ℕ × Bool)) :=
      ⟨Set.mem_singleton _, fun p hp => absurd hp (Set.notMem_empty p)⟩
    rw [hW] at hmem
    exact Set.notMem_empty _ hmem
  have hWeq : W = ({(0, false)} : Set (ℕ × Bool)) := by
    obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hWne
    have hw0 : w = (0, false) := Set.subset_singleton_iff.mp hWS w hw
    ext y
    constructor
    · intro hy
      have hy0 : y = (0, false) := Set.subset_singleton_iff.mp hWS y hy
      rw [hy0]
      exact Set.mem_singleton _
    · intro hy
      have hy0 : y = (0, false) := Set.mem_singleton_iff.mp hy
      rw [hy0, ← hw0]
      exact hw
  rw [hWeq, Set.encard_singleton, ← Nat.cast_one] at hWle
  have hcon := ENat.natCast_le_natCast.mp hWle
  omega

/-- The constant-`true` class has dual Helly number `1`. -/
private theorem constTrue_dualHellyNumber :
    dualHellyNumber ({fun _ => true} : ConceptClass ℕ Bool) = 1 := by
  change sInf ((fun k : ℕ => (k : ℕ∞)) '' {k | ∀ S : Set (ℕ × Bool),
    setVersionSpace {fun _ => true} S = ∅ → ∃ W ⊆ S,
      W.encard ≤ (k : ℕ∞) ∧ setVersionSpace {fun _ => true} W = ∅}) = 1
  apply le_antisymm
  · have h1 : sInf ((fun k : ℕ => (k : ℕ∞)) '' {k | ∀ S : Set (ℕ × Bool),
        setVersionSpace {fun _ => true} S = ∅ → ∃ W ⊆ S,
          W.encard ≤ (k : ℕ∞) ∧ setVersionSpace {fun _ => true} W = ∅}) ≤
        (((1 : ℕ)) : ℕ∞) :=
      sInf_le ⟨1, constTrue_bound, rfl⟩
    simpa using h1
  · refine le_sInf fun b hb => ?_
    obtain ⟨k, hk, rfl⟩ := hb
    have hk1 : 1 ≤ k := by
      by_contra hcon
      rw [not_le] at hcon
      have hk0 : k = 0 := by omega
      rw [hk0] at hk
      exact constTrue_not_bound_zero hk
    have hle : (((1 : ℕ)) : ℕ∞) ≤ ((k : ℕ) : ℕ∞) := ENat.natCast_le_natCast.mpr hk1
    simpa using hle

/-- The constant-`true` class has a hollow star of length one. -/
private theorem constTrue_hollowStar_exists :
    ∃ S : LabeledSample ℕ Bool 1, IsHollowStar {fun _ => true} S := by
  refine ⟨![(0, false)], ?_, ?_⟩
  · rintro ⟨c, hc, hagree⟩
    rw [Set.mem_singleton_iff] at hc
    subst hc
    have hS0 : (![(0, false)] : Fin 1 → ℕ × Bool) 0 = (0, false) := by decide
    have h0 := hagree 0
    rw [hS0] at h0
    change false = true at h0
    exact absurd h0 (by decide)
  · intro i
    fin_cases i
    refine ⟨(fun _ => true), Set.mem_singleton_iff.mpr rfl, fun j => ?_⟩
    fin_cases j
    decide

/-- The constant-`true` class has hollow star number and dual Helly number
both `1`, with equality through the finite case. -/
private theorem constTrue_numbers :
    hollowStarNumber ({fun _ => true} : ConceptClass ℕ Bool) = 1 ∧
      dualHellyNumber ({fun _ => true} : ConceptClass ℕ Bool) = 1 := by
  have hfin : dualHellyNumber ({fun _ => true} : ConceptClass ℕ Bool) < ⊤ := by
    rw [constTrue_dualHellyNumber]
    decide
  have heq := (hollowStarNumber_le_dualHellyNumber
    ({fun _ => true} : ConceptClass ℕ Bool)).2.1 (Or.inl hfin)
  rw [constTrue_dualHellyNumber] at heq ⊢
  exact ⟨heq, rfl⟩

/-- A finite concept class is Helly-closed: collect one counterexample per
concept. -/
private theorem isHellyClosed_of_finite {X : Type*} {H : ConceptClass X Bool}
    (hfin : H.Finite) : IsHellyClosed H := by
  classical
  intro S hS
  have hex : ∀ h ∈ H, ∃ p ∈ S, h p.1 ≠ p.2 := by
    intro h hh
    by_contra hcon
    have hmem : h ∈ setVersionSpace H S := by
      refine ⟨hh, fun p hp => ?_⟩
      by_contra hcon2
      exact hcon ⟨p, hp, hcon2⟩
    rw [hS] at hmem
    exact Set.notMem_empty h hmem
  choose p hpS hpdiff using hex
  refine ⟨Set.range (fun y : ↥H => p y.1 y.2), ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨y, rfl⟩ := hw
    exact hpS y.1 y.2
  · have _hf := hfin.fintype
    exact Set.finite_range _
  · rw [Set.eq_empty_iff_forall_notMem]
    intro h hh
    obtain ⟨hhH, hhagree⟩ := hh
    have hmem : p h hhH ∈ Set.range (fun y : ↥H => p y.1 y.2) := ⟨⟨h, hhH⟩, rfl⟩
    have hag := hhagree _ hmem
    exact hpdiff h hhH hag

/-- The two-constant class is closed, hence its hollow star and dual Helly
numbers agree. -/
private theorem consts_closed_eq :
    hollowStarNumber ({fun _ => true, fun _ => false} : ConceptClass ℕ Bool) =
      dualHellyNumber ({fun _ => true, fun _ => false} : ConceptClass ℕ Bool) := by
  have hfin : ({fun _ => true, fun _ => false} : ConceptClass ℕ Bool).Finite :=
    Set.Finite.insert _ (Set.finite_singleton _)
  have hclosed := isHellyClosed_of_finite hfin
  exact (hollowStarNumber_le_dualHellyNumber _).2.1 (Or.inr hclosed)

end MathlibExtTest.ComputerScience.DualHellyNumber
