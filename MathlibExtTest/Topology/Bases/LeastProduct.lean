/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Bases.LeastProduct

/-! # Irredundancy, infinite Sierpiński cubes and the Cantor cube -/

open Set Topology TopologicalSpace TopologicalSpace.LeastBasis

namespace LeastBasisTest

-- Prescribing finitely many positive coordinates yields the indispensable cylinders;
-- prescribing infinitely many coordinates need not give an open neighborhood.
private abbrev Cube := ℕ → Prop
private def cylinder (F : Set ℕ) : Set Cube := {p | ∀ n ∈ F, p n}

private lemma falseKer : nhdsKer {False} = (univ : Set Prop) := by
  simp [nhdsKer_singleton_eq_ker_nhds]

private lemma trueKer : nhdsKer {True} = ({True} : Set Prop) := by
  simp [nhdsKer_singleton_eq_ker_nhds]

private lemma ker_eq (p : Cube) : nhdsKer {p} = cylinder {n | p n} := by
  rw [nhdsKer_singleton_pi]; ext q
  change (∀ n ∈ (univ : Set ℕ), q n ∈ nhdsKer {p n}) ↔ ∀ n, p n → q n
  constructor
  · intro h n hp; have mem := h n trivial
    rw [propext (iff_true_intro hp), trueKer] at mem; exact of_eq_true mem
  · intro h n _; by_cases hp : p n
    · rw [propext (iff_true_intro hp), trueKer]; exact eq_true (h _ hp)
    · rw [propext (iff_false_intro hp), falseKer]; trivial

private lemma support_eq (p : Cube) :
    {i | nhdsKer {p i} ≠ (univ : Set Prop)} = {i | p i} := by
  ext i; by_cases hp : p i
  · simp [hp, trueKer]
  · simp [hp, falseKer]

private lemma open_ker (p : Cube) : IsOpen (nhdsKer {p}) ↔ {i | p i}.Finite := by
  rw [isOpen_ker_pi_iff, support_eq]
  exact and_iff_right fun _ => isOpen_nhdsKer

private lemma hasLeastProp : ∃ B : Set (Set Prop), IsLeast {D | IsTopologicalBasis D} B :=
  exists_least_iff.mpr fun x _ hx o =>
    ⟨x, isOpen_nhdsKer, subset_nhdsKer rfl, nhdsKer_minimal (singleton_subset_iff.mpr hx) o⟩

private lemma cubeLeast : ∃ B : Set (Set Cube), IsLeast {D | IsTopologicalBasis D} B := by
  apply exists_least_pi_iff.mpr; refine ⟨fun _ => hasLeastProp, ?_⟩
  have eq : {i : ℕ | ¬ ∃ p : Prop, nhdsKer {p} = univ} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ h => h ⟨False, falseKer⟩
  rw [eq]; exact finite_empty

-- Compute the actual least basis and a point with no least open neighborhood in it.
example : IsLeast {B | IsTopologicalBasis B} (cylinder '' {F : Set ℕ | F.Finite}) ∧
    ¬ IsOpen (nhdsKer {(fun _ : ℕ => True)}) := by
  obtain ⟨B, hB⟩ := cubeLeast
  have calcB : indispensable Cube = cylinder '' {F : Set ℕ | F.Finite} := by
    ext U; constructor
    · rintro ⟨op, p, rfl⟩; exact ⟨_, (open_ker p).mp op, (ker_eq p).symm⟩
    · rintro ⟨F, hF, rfl⟩; let p : Cube := fun i => i ∈ F
      have h : nhdsKer {p} = cylinder F := ker_eq p
      exact ⟨h ▸ (open_ker p).mpr hF, p, h⟩
  refine ⟨(((isLeast_iff B).mp hB).2.trans calcB) ▸ hB, ?_⟩
  simpa [open_ker] using (infinite_univ : (univ : Set ℕ).Infinite)

-- The union of two different one-coordinate cylinders really is removable, while
-- their intersection, the cylinder requiring both coordinates, is not removable.
private def eitherBit : Set Cube := {p | p 0 ∨ p 1}

example : IsTopologicalBasis ({U : Set Cube | IsOpen U} \ {eitherBit}) ∧
    ¬ IsTopologicalBasis ({U : Set Cube | IsOpen U} \ {cylinder {0, 1}}) := by
  constructor
  · apply (erase_iff isTopologicalBasis_opens _).mpr
    rintro ⟨_, p, eq⟩
    have xp : p ∈ eitherBit := eq ▸ (subset_nhdsKer (mem_singleton p))
    have test (q : Cube) (hq : q ∈ eitherBit) : ∀ n, p n → q n := by
      have mem : q ∈ nhdsKer {p} := eq.symm ▸ hq
      rw [ker_eq p] at mem; exact mem
    rcases xp with h | h
    · exact (by decide : (0 : ℕ) ≠ 1) (test (fun i => i = 1) (Or.inr rfl) 0 h)
    · exact (by decide : (1 : ℕ) ≠ 0) (test (fun i => i = 0) (Or.inl rfl) 1 h)
  · intro h; let p : Cube := fun i => i ∈ ({0, 1} : Set ℕ)
    have eq : nhdsKer {p} = cylinder {0, 1} := ker_eq p
    exact (erase_iff isTopologicalBasis_opens _).mp h
      ⟨eq ▸ (open_ker p).mpr ((finite_singleton 1).insert 0), p, eq⟩

-- No least basis at all for countably many nontrivial discrete two-point factors.
-- Even an inclusion-minimal basis cannot exist.
example : ¬ ∃ B : Set (Set (ℕ → Bool)), Minimal IsTopologicalBasis B := by
  rintro ⟨B, h⟩
  obtain ⟨_, fin⟩ := exists_least_pi_iff.mp ⟨B, minimal_iff_isLeast.mp h⟩
  have all : {i : ℕ | ¬ ∃ b : Bool, nhdsKer {b} = univ} = univ := by
    apply eq_univ_of_forall; intro _; rintro ⟨b, eq⟩
    have mem : (!b) ∈ nhdsKer {b} := eq.symm ▸ mem_univ _
    cases b <;> simp [nhdsKer_eq_of_t1Space] at mem
  exact infinite_univ (all ▸ fin)

-- The nonempty-product hypothesis is essential: even with a factor as above, an
-- empty factor makes the empty family a basis.
example : IsLeast {B : Set (Set (Empty × (ℕ → Bool))) | IsTopologicalBasis B} ∅ := by
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (s := ∅) (by simp) ?_, fun _ _ => empty_subset _⟩
  intro x; exact x.1.elim

-- Test recognition for a family that passes the covering and intersection conditions:
-- the whole space is redundant as the union of two proper singletons, independently of
-- the choice of topology. Inserting the empty set spoils irredundancy even for empty X.
example : let D : Set (Set Bool) := insert univ (range fun b => {b})
    ¬ ∃ t : TopologicalSpace Bool, IsLeast {C | @IsTopologicalBasis Bool t C} D := by
  intro D h
  let C : Set (Set Bool) := range fun b => {b}
  have sub : C ⊆ D := subset_insert ..
  have eq : ⋃₀ C = univ := eq_univ_of_forall fun b => ⟨{b}, ⟨b, rfl⟩, rfl⟩
  have ku : univ ∈ C := eq ▸ ((exists_topology_iff D).mp h).2.2 C sub (eq ▸ mem_insert _ _)
  obtain ⟨b, e⟩ := ku
  change ({b} : Set Bool) = univ at e
  have mem : (!b) ∈ ({b} : Set Bool) := e.symm ▸ mem_univ _
  cases b <;> simp at mem

example : ¬ ∃ t : TopologicalSpace Empty,
    IsLeast {C | @IsTopologicalBasis Empty t C} ({∅} : Set (Set Empty)) := by
  intro h
  have bad := ((exists_topology_iff _).mp h).2.2 ∅ (empty_subset _) (by simp)
  exact bad

end LeastBasisTest
