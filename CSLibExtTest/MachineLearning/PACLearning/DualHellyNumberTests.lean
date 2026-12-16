/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.DualHellyNumber

/-!
# Tests for the dual Helly number of a concept class

The singleton class on `ℕ` has hollow star number strictly below its dual
Helly number; halfspaces in `ℝ⁰` and `ℝ¹` have hollow star numbers `2` and
`3`; the constant-`true` class has both numbers equal to `1`, with equality
through the finite case; and the two-constant class has both numbers equal to
`2`, with equality through the closed case.

Source: O. Bousquet, S. Hanneke, S. Moran and N. Zhivotovskiy,
*Proper Learning, Helly Number, and an Optimal SVM Bound*, COLT 2020,
arXiv:2005.11818, Definitions 2 and 3, Lemma 5 and Examples 1 and 3.
-/

namespace CSLibExtTest.MachineLearning.PACLearning.DualHellyNumber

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
  have hlower : (1 : ℕ∞) ≤ hollowStarNumber ({fun _ => true} : ConceptClass ℕ Bool) := by
    obtain ⟨S, hS⟩ := constTrue_hollowStar_exists
    exact le_sSup ⟨1, ⟨S, hS⟩, by norm_num⟩
  rw [constTrue_dualHellyNumber] at heq ⊢
  exact ⟨le_antisymm heq.le hlower, rfl⟩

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

/-- Every inconsistent sample of the two-constant class contains both labels. -/
private theorem consts_bound : ∀ S : Set (ℕ × Bool),
    setVersionSpace {fun _ => true, fun _ => false} S = ∅ → ∃ W ⊆ S,
      W.encard ≤ ((2 : ℕ) : ℕ∞) ∧
        setVersionSpace {fun _ => true, fun _ => false} W = ∅ := by
  classical
  intro S hS
  have hex : ∀ b : Bool, ∃ p ∈ S, p.2 ≠ b := by
    intro b
    by_contra hcon
    have hmem : (fun _ => b) ∈ setVersionSpace {fun _ => true, fun _ => false} S := by
      refine ⟨?_, fun p hp => ?_⟩
      · cases b <;> simp
      · by_contra hne
        exact hcon ⟨p, hp, Ne.symm hne⟩
    rw [hS] at hmem
    exact Set.notMem_empty _ hmem
  obtain ⟨p, hpS, hp⟩ := hex true
  obtain ⟨q, hqS, hq⟩ := hex false
  refine ⟨{p, q}, ?_, ?_, ?_⟩
  · intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact hpS
    · exact Set.mem_singleton_iff.mp hw ▸ hqS
  · calc
      ({p, q} : Set (ℕ × Bool)).encard ≤ ({q} : Set (ℕ × Bool)).encard + 1 :=
        Set.encard_insert_le {q} p
      _ = ((2 : ℕ) : ℕ∞) := by rw [Set.encard_singleton]; norm_num
  · rw [Set.eq_empty_iff_forall_notMem]
    intro h hh
    obtain ⟨hhH, hhagree⟩ := hh
    rcases Set.mem_insert_iff.mp hhH with rfl | hhH
    · exact hp (hhagree p (Set.mem_insert p {q})).symm
    · rw [Set.mem_singleton_iff] at hhH
      subst hhH
      exact hq (hhagree q (Set.mem_insert_of_mem p (Set.mem_singleton q))).symm

/-- A mixed-label sample of length two is a hollow star for the two constants. -/
private theorem consts_hollowStar_two :
    IsHollowStar ({fun _ => true, fun _ => false} : ConceptClass ℕ Bool)
      (![(0, true), (1, false)]) := by
  constructor
  · rintro ⟨c, hc, hagree⟩
    rcases Set.mem_insert_iff.mp hc with rfl | hc
    · have h1 := hagree 1
      change false = true at h1
      exact Bool.false_ne_true h1
    · rw [Set.mem_singleton_iff] at hc
      subst hc
      have h0 := hagree 0
      change true = false at h0
      exact Bool.false_ne_true h0.symm
  · intro i
    fin_cases i
    · refine ⟨(fun _ => false), by simp, fun j => ?_⟩
      fin_cases j <;> decide
    · refine ⟨(fun _ => true), by simp, fun j => ?_⟩
      fin_cases j <;> decide

/-- The two-constant class has both numbers equal to `2`, using closedness
for their equality. -/
private theorem consts_closed_numbers :
    hollowStarNumber ({fun _ => true, fun _ => false} : ConceptClass ℕ Bool) = 2 ∧
      dualHellyNumber ({fun _ => true, fun _ => false} : ConceptClass ℕ Bool) = 2 := by
  have hfin : ({fun _ => true, fun _ => false} : ConceptClass ℕ Bool).Finite :=
    Set.Finite.insert _ (Set.finite_singleton _)
  have hclosed := isHellyClosed_of_finite hfin
  have heq := (hollowStarNumber_le_dualHellyNumber _).2.1 (Or.inr hclosed)
  have hupper : dualHellyNumber
      ({fun _ => true, fun _ => false} : ConceptClass ℕ Bool) ≤ 2 := by
    exact sInf_le ⟨2, consts_bound, by norm_num⟩
  have hlower : (2 : ℕ∞) ≤ hollowStarNumber
      ({fun _ => true, fun _ => false} : ConceptClass ℕ Bool) := by
    exact le_sSup ⟨2, ⟨_, consts_hollowStar_two⟩, by norm_num⟩
  rw [heq] at hlower ⊢
  exact ⟨le_antisymm hupper hlower, le_antisymm hupper hlower⟩

end CSLibExtTest.MachineLearning.PACLearning.DualHellyNumber
