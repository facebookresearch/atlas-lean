/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencies
public import Mathlib.Data.Finset.Powerset

/-! # Common consequences of two sets of functional dependencies -/

@[expose] public section

namespace Cslib.Databases

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The functional dependencies derivable from each of two finite sets of dependencies. -/
def FD.commonConsequences (F H : Finset (FD A)) : Finset (FD A) :=
  let P := (Finset.univ : Finset A).powerset
  (P.biUnion fun X => P.image fun Y => (⟨X, Y⟩ : FD A)).filter
    fun f => Derives F f ∧ Derives H f

private theorem mem_commonConsequences_iff {F H : Finset (FD A)} {f : FD A} :
    f ∈ FD.commonConsequences F H ↔ Derives F f ∧ Derives H f := by
  cases f with
  | mk X Y =>
    let P := (Finset.univ : Finset A).powerset
    change (⟨X, Y⟩ : FD A) ∈ (P.biUnion fun L => P.image fun R => (⟨L, R⟩ : FD A)).filter
      (fun g => Derives F g ∧ Derives H g) ↔ Derives F ⟨X, Y⟩ ∧ Derives H ⟨X, Y⟩
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).2
    · intro h
      refine Finset.mem_filter.mpr ⟨?_, h⟩
      refine Finset.mem_biUnion.mpr ⟨X, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      exact Finset.mem_image.mpr ⟨Y, Finset.mem_powerset.mpr (Finset.subset_univ _), rfl⟩

omit [Fintype A] in
private theorem transportDerivation {F H : Finset (FD A)} {f : FD A}
    (hmem : ∀ g ∈ F, Derives H g) (h : Derives F f) : Derives H f := by
  induction h with
  | mem hg => exact hmem _ hg
  | refl hh => exact Derives.refl hh
  | augment Z _ ih => exact Derives.augment Z ih
  | trans _ _ ih₁ ih₂ => exact Derives.trans ih₁ ih₂

private theorem attrClosure_common_eq_inter (F H : Finset (FD A)) (X : Finset A) :
    attrClosure (FD.commonConsequences F H) X = attrClosure F X ∩ attrClosure H X := by
  let K := FD.commonConsequences F H
  have hK : Derives K ⟨X, attrClosure K X⟩ := derives_attrClosure K X
  have hF : attrClosure K X ⊆ attrClosure F X :=
    derives_iff_subset_attrClosure.mp
      (transportDerivation (fun _ hg => (mem_commonConsequences_iff.mp hg).1) hK)
  have hH : attrClosure K X ⊆ attrClosure H X :=
    derives_iff_subset_attrClosure.mp
      (transportDerivation (fun _ hg => (mem_commonConsequences_iff.mp hg).2) hK)
  refine Finset.Subset.antisymm (fun _ ha => Finset.mem_inter.mpr ⟨hF ha, hH ha⟩) ?_
  have hd : (⟨X, attrClosure F X ∩ attrClosure H X⟩ : FD A) ∈ K :=
    mem_commonConsequences_iff.mpr
      ⟨(derives_attrClosure F X).decompose Finset.inter_subset_left,
        (derives_attrClosure H X).decompose Finset.inter_subset_right⟩
  exact derives_iff_subset_attrClosure.mp (Derives.mem hd)

private theorem closure_is_closed (F : Finset (FD A)) (X : Finset A) :
    attrClosure F (attrClosure F X) = attrClosure F X := by
  have h (n : ℕ) : closureLoop F n (attrClosure F X) = attrClosure F X := by
    cases n with
    | zero => rfl
    | succ n => simp [closureLoop, closureStep_attrClosure]
  exact h (Fintype.card A)

private theorem closure_subset_of_subset (F : Finset (FD A)) {X Y : Finset A} (h : X ⊆ Y) :
    attrClosure F X ⊆ attrClosure F Y :=
  derives_iff_subset_attrClosure.mp (Derives.trans (Derives.refl h) (derives_attrClosure F X))

/-- The closed sets of the common consequences of two FD sets are exactly the intersections
of a closed set of the first FD set and a closed set of the second. Compare Abiteboul, Hull
and Vianu, *Foundations of Databases*, Exercise 8.12(b), p. 188. -/
theorem attrClosure_commonConsequences_eq_self_iff (F H : Finset (FD A)) (X : Finset A) :
    attrClosure (FD.commonConsequences F H) X = X ↔
      ∃ Y Z : Finset A, attrClosure F Y = Y ∧ attrClosure H Z = Z ∧ Y ∩ Z = X := by
  rw [attrClosure_common_eq_inter]
  constructor
  · intro h
    exact ⟨attrClosure F X, attrClosure H X, closure_is_closed F X, closure_is_closed H X, h⟩
  · rintro ⟨Y, Z, hY, hZ, h⟩
    refine Finset.Subset.antisymm ?_ ?_
    · intro a ha
      have hXY : X ⊆ Y := by
        rw [← h]
        exact Finset.inter_subset_left
      have hXZ : X ⊆ Z := by
        rw [← h]
        exact Finset.inter_subset_right
      have h₁ := closure_subset_of_subset F hXY (Finset.mem_inter.mp ha).1
      have h₂ := closure_subset_of_subset H hXZ (Finset.mem_inter.mp ha).2
      rw [hY] at h₁
      rw [hZ] at h₂
      rw [← h]
      exact Finset.mem_inter.mpr ⟨h₁, h₂⟩
    · intro a ha
      exact Finset.mem_inter.mpr ⟨subset_attrClosure F X ha, subset_attrClosure H X ha⟩

end Cslib.Databases
