/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.MatroidIntersectionPSystem
import Mathlib.Combinatorics.Matroid.Constructions

/-!
# Tests for intersections of k matroids as k-systems

Concrete instances of
`MathlibExt.ComputerScience.MatroidIntersectionPSystemWanted.isPSystem_matroidIntersection`
over `Fin 3`: a `1`-system from one matroid, a `2`-system from two distinct matroids, a
`2`-system from two partition matroids whose intersection is not a `1`-system, and both
directions of the blocked-set characterization on a `2`-system that is not a `1`-system.
-/

namespace MathlibExtTest.ComputerScience.MatroidIntersectionPSystem

/-! `k = 1`: a matroid on `E` is a `1`-system. -/

abbrev E1 : Finset (Fin 3) := Finset.univ
abbrev m1 : Matroid (Fin 3) :=
  Matroid.uniqueBaseOn ↑({0, 1} : Finset (Fin 3)) ↑E1
abbrev M1 : Fin 1 → Matroid (Fin 3) := fun _ => m1

/-- A set is a common independent set for `M1` iff it is contained in `{0, 1}`. -/
theorem k1_mem_iff (I : Finset (Fin 3)) :
    I ∈ {I | I ⊆ E1 ∧ ∀ i, (M1 i).Indep (I : Set (Fin 3))} ↔ I ⊆ {0, 1} := by
  have hIE : (↑({0, 1} : Finset (Fin 3)) : Set (Fin 3)) ⊆ ↑E1 :=
    Finset.coe_subset.mpr (by decide)
  constructor
  · rintro ⟨-, hindep⟩
    have h0 := hindep 0
    rw [Matroid.uniqueBaseOn_indep_iff hIE] at h0
    exact Finset.coe_subset.mp h0
  · intro hI
    refine ⟨le_trans hI (by decide), fun i => ?_⟩
    rw [Matroid.uniqueBaseOn_indep_iff hIE]
    exact Finset.coe_subset.mpr hI

/-- The `k = 1` intersection is a `1`-system. -/
theorem k1_sys : E1.IsPSystem {I | I ⊆ E1 ∧ ∀ i, (M1 i).Indep (I : Set (Fin 3))} 1 :=
  (MathlibExt.ComputerScience.MatroidIntersectionPSystemWanted.isPSystem_matroidIntersection
    E1 1 le_rfl M1 (fun _ => rfl)).1

/-- `{0, 1}` is blocked in `univ` for the `k = 1` family. -/
theorem k1_blocked01 : ∀ e ∈ Finset.univ \ {0, 1},
    insert e {0, 1} ∉ {I | I ⊆ E1 ∧ ∀ i, (M1 i).Indep (I : Set (Fin 3))} := by
  intro e he
  have hY : Finset.univ \ {0, 1} = ({2} : Finset (Fin 3)) := by decide
  rw [hY] at he
  simp only [Finset.mem_singleton] at he
  subst he
  intro h
  exact absurd ((k1_mem_iff _).mp h) (by decide)

/-- Concrete size bound from the `k = 1` system. -/
theorem k1_bound :
    ({0, 1} : Finset (Fin 3)).card ≤ 1 * ({0, 1} : Finset (Fin 3)).card := by
  have hbound := (Finset.isPSystem_iff_forall_insert E1 _ 1).mp k1_sys
  exact hbound.2.2.2 Finset.univ (Finset.subset_univ _) {0, 1} {0, 1}
    ⟨(k1_mem_iff _).mpr (by decide), Finset.subset_univ _, k1_blocked01⟩
    ⟨(k1_mem_iff _).mpr (by decide), Finset.subset_univ _, k1_blocked01⟩

/-- Numerical form of `k1_bound`. -/
theorem k1_bound_num : (2 : ℕ) ≤ 1 * 2 := k1_bound

/-- The `k = 1` family contains `{0}`. -/
theorem k1_mem_proper : ({0} : Finset (Fin 3)) ∈
    {I | I ⊆ E1 ∧ ∀ i, (M1 i).Indep (I : Set (Fin 3))} :=
  (k1_mem_iff _).mpr (by decide)

/-- The `k = 1` family does not contain `{2}`. -/
theorem k1_nmem_proper : ({2} : Finset (Fin 3)) ∉
    {I | I ⊆ E1 ∧ ∀ i, (M1 i).Indep (I : Set (Fin 3))} := by
  intro h
  exact absurd ((k1_mem_iff _).mp h) (by decide)

/-! `k = 2`: the intersection of two distinct matroids is a `2`-system. -/

abbrev E2 : Finset (Fin 3) := Finset.univ
abbrev m20 : Matroid (Fin 3) :=
  Matroid.uniqueBaseOn ↑({0, 1} : Finset (Fin 3)) ↑E2
abbrev m21 : Matroid (Fin 3) :=
  Matroid.uniqueBaseOn ↑({0, 2} : Finset (Fin 3)) ↑E2
abbrev M2 : Fin 2 → Matroid (Fin 3) := fun i => if i = 0 then m20 else m21

/-- Reduction of `M2` at `0`. -/
theorem k2_M0 : M2 0 = m20 := by
  change (if (0 : Fin 2) = 0 then m20 else m21) = m20
  exact ite_eq_left rfl

/-- Reduction of `M2` at `1`. -/
theorem k2_M1 : M2 1 = m21 := by
  change (if (1 : Fin 2) = 0 then m20 else m21) = m21
  exact ite_eq_right (by decide)

/-- Both `k = 2` matroids have ground set `E2`. -/
theorem k2_ground : ∀ i, (M2 i).E = ↑E2 := by
  intro i
  by_cases hi : i = 0
  · subst hi
    simp [k2_M0]
  · have hMi : M2 i = m21 := by
      change (if i = 0 then m20 else m21) = m21
      exact ite_eq_right hi
    simp [hMi]

/-- A set is a common independent set for `M2` iff it is contained in `{0}`. -/
theorem k2_mem_iff (I : Finset (Fin 3)) :
    I ∈ {I | I ⊆ E2 ∧ ∀ i, (M2 i).Indep (I : Set (Fin 3))} ↔ I ⊆ {0} := by
  have hIE0 : (↑({0, 1} : Finset (Fin 3)) : Set (Fin 3)) ⊆ ↑E2 :=
    Finset.coe_subset.mpr (by decide)
  have hIE1 : (↑({0, 2} : Finset (Fin 3)) : Set (Fin 3)) ⊆ ↑E2 :=
    Finset.coe_subset.mpr (by decide)
  constructor
  · rintro ⟨-, hindep⟩
    have h0 : m20.Indep (I : Set (Fin 3)) := by
      have h := hindep 0
      rw [k2_M0] at h
      exact h
    have h1 : m21.Indep (I : Set (Fin 3)) := by
      have h := hindep 1
      rw [k2_M1] at h
      exact h
    have s0 : I ⊆ {0, 1} :=
      Finset.coe_subset.mp ((Matroid.uniqueBaseOn_indep_iff hIE0).mp h0)
    have s1 : I ⊆ {0, 2} :=
      Finset.coe_subset.mp ((Matroid.uniqueBaseOn_indep_iff hIE1).mp h1)
    intro x hx
    have hx0 : x ∈ ({0, 1} : Finset (Fin 3)) := s0 hx
    have hx1 : x ∈ ({0, 2} : Finset (Fin 3)) := s1 hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx0 hx1 ⊢
    rcases hx0 with rfl | rfl
    · rfl
    · rcases hx1 with h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  · intro hI
    refine ⟨le_trans hI (by decide), fun i => ?_⟩
    by_cases hi : i = 0
    · subst hi
      rw [k2_M0, Matroid.uniqueBaseOn_indep_iff hIE0]
      exact Finset.coe_subset.mpr (le_trans hI (by decide))
    · have hMi : M2 i = m21 := by
        change (if i = 0 then m20 else m21) = m21
        exact ite_eq_right hi
      rw [hMi, Matroid.uniqueBaseOn_indep_iff hIE1]
      exact Finset.coe_subset.mpr (le_trans hI (by decide))

/-- The `k = 2` intersection is a `2`-system. -/
theorem k2_sys : E2.IsPSystem {I | I ⊆ E2 ∧ ∀ i, (M2 i).Indep (I : Set (Fin 3))} 2 :=
  (MathlibExt.ComputerScience.MatroidIntersectionPSystemWanted.isPSystem_matroidIntersection
    E2 2 (by decide) M2 k2_ground).1

/-- `{0}` is blocked in `univ` for the `k = 2` family. -/
theorem k2_blocked0 : ∀ e ∈ Finset.univ \ {0},
    insert e {0} ∉ {I | I ⊆ E2 ∧ ∀ i, (M2 i).Indep (I : Set (Fin 3))} := by
  intro e he
  have hY : Finset.univ \ {0} = ({1, 2} : Finset (Fin 3)) := by decide
  rw [hY] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · intro h
    exact absurd ((k2_mem_iff _).mp h) (by decide)
  · intro h
    exact absurd ((k2_mem_iff _).mp h) (by decide)

/-- Concrete size bound from the `k = 2` system. -/
theorem k2_bound : ({0} : Finset (Fin 3)).card ≤ 2 * ({0} : Finset (Fin 3)).card := by
  have hbound := (Finset.isPSystem_iff_forall_insert E2 _ 2).mp k2_sys
  exact hbound.2.2.2 Finset.univ (Finset.subset_univ _) {0} {0}
    ⟨(k2_mem_iff _).mpr (by decide), Finset.subset_univ _, k2_blocked0⟩
    ⟨(k2_mem_iff _).mpr (by decide), Finset.subset_univ _, k2_blocked0⟩

/-- Numerical form of `k2_bound`. -/
theorem k2_bound_num : (1 : ℕ) ≤ 2 * 1 := k2_bound

/-- The `k = 2` family contains `{0}`. -/
theorem k2_mem_proper : ({0} : Finset (Fin 3)) ∈
    {I | I ⊆ E2 ∧ ∀ i, (M2 i).Indep (I : Set (Fin 3))} :=
  (k2_mem_iff _).mpr (by decide)

/-- The `k = 2` family does not contain `{1}`: the second matroid rules it out. -/
theorem k2_nmem_left : ({1} : Finset (Fin 3)) ∉
    {I | I ⊆ E2 ∧ ∀ i, (M2 i).Indep (I : Set (Fin 3))} := by
  intro h
  exact absurd ((k2_mem_iff _).mp h) (by decide)

/-- The `k = 2` family does not contain `{2}`: the first matroid rules it out. -/
theorem k2_nmem_right : ({2} : Finset (Fin 3)) ∉
    {I | I ⊆ E2 ∧ ∀ i, (M2 i).Indep (I : Set (Fin 3))} := by
  intro h
  exact absurd ((k2_mem_iff _).mp h) (by decide)

/-! `k = 2`: two partition matroids whose intersection is not a `1`-system. -/

abbrev partIndep0 (I : Finset (Fin 3)) : Prop := (I ∩ {0, 1}).card ≤ 1 ∧ (I ∩ {2}).card ≤ 1
abbrev partIndep1 (I : Finset (Fin 3)) : Prop := (I ∩ {0}).card ≤ 1 ∧ (I ∩ {1, 2}).card ≤ 1

abbrev E4 : Finset (Fin 3) := Finset.univ
abbrev m40 : Matroid (Fin 3) :=
  (IndepMatroid.ofFinset (↑E4) partIndep0 (by decide) (by decide) (by decide)
    (fun I _ => Finset.coe_subset.mpr (Finset.subset_univ I))).matroid
abbrev m41 : Matroid (Fin 3) :=
  (IndepMatroid.ofFinset (↑E4) partIndep1 (by decide) (by decide) (by decide)
    (fun I _ => Finset.coe_subset.mpr (Finset.subset_univ I))).matroid
abbrev M4 : Fin 2 → Matroid (Fin 3) := fun i => if i = 0 then m40 else m41

/-- A set is independent in `m40` iff it meets each part `{0, 1}`, `{2}` at most once. -/
theorem m40_indep_iff (I : Finset (Fin 3)) : m40.Indep (I : Set (Fin 3)) ↔ partIndep0 I := by
  simp [m40]

/-- A set is independent in `m41` iff it meets each part `{0}`, `{1, 2}` at most once. -/
theorem m41_indep_iff (I : Finset (Fin 3)) : m41.Indep (I : Set (Fin 3)) ↔ partIndep1 I := by
  simp [m41]

/-- Reduction of `M4` at `0`. -/
theorem k4_M0 : M4 0 = m40 := by
  change (if (0 : Fin 2) = 0 then m40 else m41) = m40
  exact ite_eq_left rfl

/-- Reduction of `M4` at `1`. -/
theorem k4_M1 : M4 1 = m41 := by
  change (if (1 : Fin 2) = 0 then m40 else m41) = m41
  exact ite_eq_right (by decide)

/-- Both `k = 2` partition matroids have ground set `E4`. -/
theorem k4_ground : ∀ i, (M4 i).E = ↑E4 := by
  intro i
  by_cases hi : i = 0
  · subst hi
    simp [k4_M0, m40]
  · have hMi : M4 i = m41 := by
      change (if i = 0 then m40 else m41) = m41
      exact ite_eq_right hi
    simp [hMi, m41]

/-- A set is a common independent set for `M4` iff it is independent in both partition
matroids. -/
theorem k4_mem_iff (I : Finset (Fin 3)) :
    I ∈ {I | I ⊆ E4 ∧ ∀ i, (M4 i).Indep (I : Set (Fin 3))} ↔
      partIndep0 I ∧ partIndep1 I := by
  constructor
  · rintro ⟨-, hindep⟩
    have h0 : m40.Indep (I : Set (Fin 3)) := by
      have h := hindep 0
      rw [k4_M0] at h
      exact h
    have h1 : m41.Indep (I : Set (Fin 3)) := by
      have h := hindep 1
      rw [k4_M1] at h
      exact h
    exact ⟨(m40_indep_iff I).mp h0, (m41_indep_iff I).mp h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨Finset.subset_univ I, fun i => ?_⟩
    by_cases hi : i = 0
    · subst hi
      rw [k4_M0, m40_indep_iff]
      exact h0
    · have hMi : M4 i = m41 := by
        change (if i = 0 then m40 else m41) = m41
        exact ite_eq_right hi
      rw [hMi, m41_indep_iff]
      exact h1

/-- The common independent sets are `∅`, `{0}`, `{1}`, `{2}` and `{0, 2}`. -/
theorem k4_enum : ∀ I : Finset (Fin 3),
    (partIndep0 I ∧ partIndep1 I ↔
      I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = {2} ∨ I = {0, 2}) := by decide

/-- The `k = 2` partition intersection is a `2`-system. -/
theorem k4_sys : E4.IsPSystem {I | I ⊆ E4 ∧ ∀ i, (M4 i).Indep (I : Set (Fin 3))} 2 :=
  (MathlibExt.ComputerScience.MatroidIntersectionPSystemWanted.isPSystem_matroidIntersection
    E4 2 (by decide) M4 k4_ground).1

/-- `{1}` is blocked in `univ` for the `k = 2` partition family. -/
theorem k4_blocked1 : ∀ e ∈ Finset.univ \ {1},
    insert e {1} ∉ {I | I ⊆ E4 ∧ ∀ i, (M4 i).Indep (I : Set (Fin 3))} := by
  intro e he
  have hY : Finset.univ \ {1} = ({0, 2} : Finset (Fin 3)) := by decide
  rw [hY] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · intro h
    exact absurd ((k4_mem_iff _).mp h) (by decide)
  · intro h
    exact absurd ((k4_mem_iff _).mp h) (by decide)

/-- `{0, 2}` is blocked in `univ` for the `k = 2` partition family. -/
theorem k4_blocked02 : ∀ e ∈ Finset.univ \ {0, 2},
    insert e {0, 2} ∉ {I | I ⊆ E4 ∧ ∀ i, (M4 i).Indep (I : Set (Fin 3))} := by
  intro e he
  have hY : Finset.univ \ {0, 2} = ({1} : Finset (Fin 3)) := by decide
  rw [hY] at he
  simp only [Finset.mem_singleton] at he
  subst he
  intro h
  exact absurd ((k4_mem_iff _).mp h) (by decide)

/-- Concrete size bound from the `k = 2` partition system, on two distinct blocked sets. -/
theorem k4_bound :
    ({0, 2} : Finset (Fin 3)).card ≤ 2 * ({1} : Finset (Fin 3)).card := by
  have hbound := (Finset.isPSystem_iff_forall_insert E4 _ 2).mp k4_sys
  exact hbound.2.2.2 Finset.univ (Finset.subset_univ _) {0, 2} {1}
    ⟨(k4_mem_iff _).mpr ⟨by decide, by decide⟩, Finset.subset_univ _, k4_blocked02⟩
    ⟨(k4_mem_iff _).mpr ⟨by decide, by decide⟩, Finset.subset_univ _, k4_blocked1⟩

/-- Numerical form of `k4_bound`. -/
theorem k4_bound_num : (2 : ℕ) ≤ 2 * 1 := k4_bound

/-- The `k = 2` partition family contains `{1}`. -/
theorem k4_mem_1 : ({1} : Finset (Fin 3)) ∈
    {I | I ⊆ E4 ∧ ∀ i, (M4 i).Indep (I : Set (Fin 3))} :=
  (k4_mem_iff _).mpr ⟨by decide, by decide⟩

/-- The `k = 2` partition family contains `{0, 2}`. -/
theorem k4_mem_02 : ({0, 2} : Finset (Fin 3)) ∈
    {I | I ⊆ E4 ∧ ∀ i, (M4 i).Indep (I : Set (Fin 3))} :=
  (k4_mem_iff _).mpr ⟨by decide, by decide⟩

/-- The `k = 2` partition family does not contain `{0, 1}`: the first matroid rules it out. -/
theorem k4_nmem_01 : ({0, 1} : Finset (Fin 3)) ∉
    {I | I ⊆ E4 ∧ ∀ i, (M4 i).Indep (I : Set (Fin 3))} := by
  intro h
  exact absurd ((k4_mem_iff _).mp h) (by decide)

/-- The `k = 2` partition family does not contain `{1, 2}`: the second matroid rules it out. -/
theorem k4_nmem_12 : ({1, 2} : Finset (Fin 3)) ∉
    {I | I ⊆ E4 ∧ ∀ i, (M4 i).Indep (I : Set (Fin 3))} := by
  intro h
  exact absurd ((k4_mem_iff _).mp h) (by decide)

/-- The `k = 2` partition family is not a `1`-system. -/
theorem k4_not_one : ¬ E4.IsPSystem {I | I ⊆ E4 ∧ ∀ i, (M4 i).Indep (I : Set (Fin 3))} 1 := by
  intro hsys
  have hbound := (Finset.isPSystem_iff_forall_insert E4 _ 1).mp hsys
  have hcon : ({0, 2} : Finset (Fin 3)).card ≤ 1 * ({1} : Finset (Fin 3)).card :=
    hbound.2.2.2 Finset.univ (Finset.subset_univ _) {0, 2} {1}
      ⟨(k4_mem_iff _).mpr ⟨by decide, by decide⟩, Finset.subset_univ _, k4_blocked02⟩
      ⟨(k4_mem_iff _).mpr ⟨by decide, by decide⟩, Finset.subset_univ _, k4_blocked1⟩
  exact absurd hcon (by decide)

/-! Blocked-set characterization on a `2`-system that is not a `1`-system. -/

abbrev 𝓘3 : Set (Finset (Fin 3)) := {I | I ⊆ {0} ∨ I ⊆ {1, 2}}
abbrev E3 : Finset (Fin 3) := Finset.univ

/-- The test family contains `∅`. -/
theorem c3_empty : ∅ ∈ 𝓘3 := by decide

/-- The test family is closed under subsets. -/
theorem c3_down : IsLowerSet 𝓘3 := by
  intro a b hab hb
  have hb' : a ⊆ {0} ∨ a ⊆ {1, 2} := hb
  rcases hb' with h | h
  · exact Or.inl (le_trans hab h)
  · exact Or.inr (le_trans hab h)

/-- The test family is contained in `E3`. -/
theorem c3_sub : 𝓘3 ⊆ Set.Iic E3 := by
  intro I hI
  have hI' : I ⊆ {0} ∨ I ⊆ {1, 2} := hI
  rcases hI' with h | h
  · exact le_trans h (by decide)
  · exact le_trans h (by decide)

/-- `{0}` is blocked in `E3`. -/
theorem c3_blocked0 : ∀ e ∈ E3 \ {0}, insert e {0} ∉ 𝓘3 := by
  intro e he
  have hY : E3 \ {0} = ({1, 2} : Finset (Fin 3)) := by decide
  rw [hY] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · decide
  · decide

/-- `{1, 2}` is blocked in `E3`. -/
theorem c3_blocked12 : ∀ e ∈ E3 \ {1, 2}, insert e {1, 2} ∉ 𝓘3 := by
  intro e he
  have hY : E3 \ {1, 2} = ({0} : Finset (Fin 3)) := by decide
  rw [hY] at he
  simp only [Finset.mem_singleton] at he
  subst he
  decide

/-- The blocked-set criterion holds for the test family with `p = 2`. -/
theorem c3_rhs : ∀ (Y : Finset (Fin 3)), Y ⊆ E3 → ∀ A I : Finset (Fin 3),
    (A ∈ 𝓘3 ∧ A ⊆ Y ∧ ∀ e ∈ Y \ A, insert e A ∉ 𝓘3) → (I ∈ 𝓘3 ∧ I ⊆ Y) →
    I.card ≤ 2 * A.card := by decide

/-- The two-sided blocked bound holds for the test family with `p = 2`. -/
theorem c3_bbound : ∀ (Y : Finset (Fin 3)), Y ⊆ E3 → ∀ A B : Finset (Fin 3),
    (A ∈ 𝓘3 ∧ A ⊆ Y ∧ ∀ e ∈ Y \ A, insert e A ∉ 𝓘3) →
    (B ∈ 𝓘3 ∧ B ⊆ Y ∧ ∀ e ∈ Y \ B, insert e B ∉ 𝓘3) → A.card ≤ 2 * B.card := by decide

/-- The test family is a `2`-system, via the repository criterion. -/
theorem c3_sys_via_repo : E3.IsPSystem 𝓘3 2 :=
  (Finset.isPSystem_iff_forall_insert E3 𝓘3 2).mpr ⟨c3_empty, c3_down, c3_sub, c3_bbound⟩

/-- Forward direction applied: `|{1, 2}| ≤ 2 * |{0}|`. -/
theorem c3_fwd_bound :
    ({1, 2} : Finset (Fin 3)).card ≤ 2 * ({0} : Finset (Fin 3)).card := by
  have hchar := (MathlibExt.ComputerScience.MatroidIntersectionPSystemWanted.isPSystem_matroidIntersection
    E3 1 le_rfl (fun _ => Matroid.freeOn ↑E3) (fun _ => rfl)).2
    𝓘3 2 c3_empty c3_down c3_sub (by decide)
  have hrhs := hchar.mp c3_sys_via_repo
  exact hrhs E3 (by decide) {0} {1, 2} ⟨by decide, by decide, c3_blocked0⟩
    ⟨by decide, by decide⟩

/-- Numerical form of `c3_fwd_bound`. -/
theorem c3_fwd_num : (2 : ℕ) ≤ 2 * 1 := c3_fwd_bound

/-- The test family is a `2`-system, via the characterization. -/
theorem c3_bwd_sys : E3.IsPSystem 𝓘3 2 := by
  have hchar := (MathlibExt.ComputerScience.MatroidIntersectionPSystemWanted.isPSystem_matroidIntersection
    E3 1 le_rfl (fun _ => Matroid.freeOn ↑E3) (fun _ => rfl)).2
    𝓘3 2 c3_empty c3_down c3_sub (by decide)
  exact hchar.mpr c3_rhs

/-- Bound extracted from the backward-built system. -/
theorem c3_bwd_bound :
    ({1, 2} : Finset (Fin 3)).card ≤ 2 * ({0} : Finset (Fin 3)).card := by
  have hbound := (Finset.isPSystem_iff_forall_insert E3 𝓘3 2).mp c3_bwd_sys
  exact hbound.2.2.2 E3 (by decide) {1, 2} {0} ⟨by decide, by decide, c3_blocked12⟩
    ⟨by decide, by decide, c3_blocked0⟩

/-- The test family is not a `1`-system. -/
theorem c3_not_one : ¬ E3.IsPSystem 𝓘3 1 := by
  intro hsys
  have hbound := (Finset.isPSystem_iff_forall_insert E3 𝓘3 1).mp hsys
  have hcon : ({1, 2} : Finset (Fin 3)).card ≤ 1 * ({0} : Finset (Fin 3)).card :=
    hbound.2.2.2 E3 (by decide) {1, 2} {0} ⟨by decide, by decide, c3_blocked12⟩
      ⟨by decide, by decide, c3_blocked0⟩
  exact absurd hcon (by decide)

end MathlibExtTest.ComputerScience.MatroidIntersectionPSystem
