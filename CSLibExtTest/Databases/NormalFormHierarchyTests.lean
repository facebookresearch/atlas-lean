/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Databases.NormalFormHierarchy
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for project-join normal form, fourth normal form and BCNF

Attributes `A, B, C = 0, 1, 2`, values natural numbers.

* The schema over `ABC` whose only dependency is the key dependency `A → ABC` is in project-join
  normal form, so it is in fourth normal form and in Boyce–Codd normal form; its key dependency is
  one of its implied functional dependencies.
* The Studios schema, with the single multivalued dependency `A ↠ B`, is not in fourth normal
  form, since the relation `ctb` satisfies `A ↠ B` but not `A → ABC`; so it is not in
  project-join normal form either.
-/

@[expose] public section

namespace Cslib.Databases.NormalFormHierarchyTests

open Cslib.Databases

/-- The key dependency `A → ABC`. -/
def keyA : FD (Fin 3) := ⟨{0}, Finset.univ⟩

/-- The schema `ABC` implies its key dependency. -/
theorem impliesFD_keyA : ImpliesFD ℕ Finset.univ {keyA} ∅ keyA :=
  ⟨fun j hj => absurd hj (Finset.notMem_empty j), Finset.subset_univ _, subset_rfl,
    fun _ _ hF _ => hF {0} (Finset.subset_univ _) Finset.univ subset_rfl
      (Derives.mem (Finset.mem_singleton_self _))⟩

/-- The schema `ABC` with the key dependency `A → ABC` is in project-join normal form: a relation
satisfying the implied key dependencies satisfies `A → ABC`, hence every implied join
dependency. -/
theorem isPJNF_keyA : IsPJNF ℕ (Finset.univ : Finset (Fin 3)) {keyA} ∅ := by
  refine ⟨fun j hj => absurd hj (Finset.notMem_empty j), fun j _ hjimp r hr hkey => ?_⟩
  have hsat : Satisfies (↑r : Set (Tuple (Fin 3) ℕ)) {keyA} := by
    intro f hf
    rw [Finset.mem_singleton.mp hf]
    exact hkey {0} (Finset.subset_univ _) impliesFD_keyA
  exact hjimp.2.2 r hr (hsat.satisfiesOn _) (fun j' hj' => absurd hj' (Finset.notMem_empty j'))

-- By the theorem, the schema is in fourth normal form and in Boyce–Codd normal form.
example : IsFourthNF ℕ (Finset.univ : Finset (Fin 3)) {keyA} ∅ ∧
    IsBCNF (impliedFDs ℕ Finset.univ {keyA} ∅) Finset.univ := by
  have h4 := isFourthNF_of_isPJNF_and_isBCNF_of_isFourthNF.1 isPJNF_keyA
  exact ⟨h4, (isFourthNF_of_isPJNF_and_isBCNF_of_isFourthNF.2 h4).2⟩

-- The key dependency is one of the implied functional dependencies.
example : keyA ∈ impliedFDs ℕ Finset.univ {keyA} ∅ :=
  mem_impliedFDs.mpr impliesFD_keyA

/-- The tuple with values `a`, `b`, `c` on `A`, `B`, `C`. -/
def tup (a b c : ℕ) : Tuple (Fin 3) ℕ := ![some a, some b, some c]

/-- Course `A`, teacher `B`, book `C`: course 1 has teachers 1, 2 and books 1, 2, in every
combination. -/
def ctb : Finset (Tuple (Fin 3) ℕ) := {tup 1 1 1, tup 1 1 2, tup 1 2 1, tup 1 2 2}

theorem ctb_isOver : IsOver Finset.univ ctb := by
  unfold IsOver Tuple.IsOver
  decide

/-- The Studios dependencies: the single multivalued dependency `A ↠ B` over `ABC`. -/
def Jstudio : Finset (JD (Fin 3)) := {MVD.toJD Finset.univ ⟨{0}, {1}⟩}

-- Studios is not in fourth normal form, so, by the theorem, not in project-join normal form.
example : ¬ IsFourthNF ℕ Finset.univ ∅ Jstudio ∧ ¬ IsPJNF ℕ Finset.univ ∅ Jstudio := by
  have hnot : ¬ IsFourthNF ℕ Finset.univ ∅ Jstudio := by
    intro h
    have hcover : ∀ j' ∈ Jstudio, j'.IsOver Finset.univ := by
      intro j' hj'
      simp only [Jstudio, Finset.mem_singleton] at hj'
      subst hj'
      exact MVD.toJD_isOver (Finset.subset_univ _) (Finset.subset_univ _)
    have hover : (MVD.toJD (Finset.univ : Finset (Fin 3)) ⟨{0}, {1}⟩).IsOver Finset.univ :=
      MVD.toJD_isOver (Finset.subset_univ _) (Finset.subset_univ _)
    have hFD := (h.2.2 {0} (Finset.subset_univ _) {1} (Finset.subset_univ _) (by decide)
      (by decide) ⟨hcover, hover, fun _ _ _ hJ => hJ _ (Finset.mem_singleton_self _)⟩).2.2.2
      ctb ctb_isOver (by decide) (by decide)
    revert hFD
    simp only [FD.HoldsIn, Finset.mem_coe]
    decide
  exact ⟨hnot, mt isFourthNF_of_isPJNF_and_isBCNF_of_isFourthNF.1 hnot⟩

end Cslib.Databases.NormalFormHierarchyTests
