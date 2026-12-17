/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.RepeatedInclusionDependencies
import Mathlib.Tactic.FinCases

/-!
# Tests for inclusion dependencies with repeated attributes

Relation `false` is `R` with attributes `A = 0`, `B = 1`; relation `true` is `T` with attributes
`C = 0`, `D = 1`. The rind `R[A, B, A] ⊆ T[C, D, C]` repeats at the same positions on both sides
and follows from `R[A, B] ⊆ T[C, D]`. The rinds `R[A, A] ⊆ R[A, B]` and `R[A, B] ⊆ R[A, A]`
repeat on one side only, so no set of inclusion dependencies implies them over `ℕ`; over `Unit`
the first one holds in every instance.
-/

namespace Cslib.Databases.RepeatedInclusionDependenciesTests

private abbrev schema : RelationalSchema where
  Name := Bool
  Attr _ := Fin 2
  finite_attr _ := inferInstance

/-- `R[A, B] ⊆ T[C, D]`. -/
private abbrev indAB : IND schema := ⟨false, true, 2, .refl _, .refl _⟩

/-- `R[A, B, A] ⊆ T[C, D, C]`. -/
private abbrev rindABA : RIND schema := ⟨false, true, 3, ![(0 : Fin 2), 1, 0], ![(0 : Fin 2), 1, 0]⟩

/-- `R[A, A] ⊆ R[A, B]`: repeats on the left only. -/
private abbrev rindAA_AB : RIND schema := ⟨false, false, 2, ![(0 : Fin 2), 0], ![(0 : Fin 2), 1]⟩

/-- `R[A, B] ⊆ R[A, A]`: repeats on the right only. -/
private abbrev rindAB_AA : RIND schema := ⟨false, false, 2, ![(0 : Fin 2), 1], ![(0 : Fin 2), 0]⟩

-- The third position copies the first on both sides, so `R[A, B] ⊆ T[C, D]` gives it.
private theorem impliedBy_rindABA (V : Type*) : rindABA.ImpliedBy V {indAB} := by
  intro I hI
  rw [rindABA.holdsIn_iff_exists_row]
  intro t ht
  obtain ⟨s, hs, he⟩ := (indAB.holdsIn_iff_exists_row I).1 (hI _ rfl) t ht
  refine ⟨s, hs, fun i => ?_⟩
  fin_cases i
  · exact he (0 : Fin 2)
  · exact he (1 : Fin 2)
  · exact he (0 : Fin 2)

example : rindABA.SamePattern := RIND.samePattern_of_impliedBy (impliedBy_rindABA ℕ)

-- The first positions are `0` and `1`: the third repeats the first.
example : rindABA.firstPositions = ({0, 1} : Finset (Fin 3)) := by
  ext i
  rw [RIND.mem_firstPositions]
  fin_cases i <;> simp [rindABA, Fin.forall_fin_succ]

-- The main theorem applies, with the same relations on both sides.
example : ∃ d : IND schema, d.source = false ∧ d.target = true ∧
    ∀ (W : Type) (I : schema.Instance W), d.HoldsIn I ↔ rindABA.HoldsIn I :=
  RIND.exists_ind_equiv_of_impliedBy (impliedBy_rindABA ℕ)

example : ∃ d : IND schema, d.source = false ∧ d.target = true ∧
    ∀ (W : Type 1) (I : schema.Instance W), d.HoldsIn I ↔ rindABA.HoldsIn I :=
  RIND.exists_ind_equiv_of_forall_impliedBy fun V => impliedBy_rindABA V

-- Over `ℕ`, a left-only repeat is implied by no set of inclusion dependencies.
example (F : Set (IND schema)) : ¬ rindAA_AB.ImpliedBy ℕ F := by
  intro h
  have := ((RIND.samePattern_of_impliedBy h) (0 : Fin 2) (1 : Fin 2)).1 rfl
  simp [rindAA_AB] at this

-- Over `ℕ`, a right-only repeat is implied by no set of inclusion dependencies.
example (F : Set (IND schema)) : ¬ rindAB_AA.ImpliedBy ℕ F := by
  intro h
  have := ((RIND.samePattern_of_impliedBy h) (0 : Fin 2) (1 : Fin 2)).2 rfl
  simp [rindAB_AA] at this

-- Over `Unit` every row is every other, so even the empty set implies the left-only repeat:
-- `samePattern_of_impliedBy` needs an infinite value type.
example : rindAA_AB.ImpliedBy Unit ∅ ∧ ¬ rindAA_AB.SamePattern := by
  refine ⟨fun I _ => (rindAA_AB.holdsIn_iff_exists_row I).2 fun t ht => ⟨t, ht, fun _ => rfl⟩,
    fun h => ?_⟩
  have := (h (0 : Fin 2) (1 : Fin 2)).1 rfl
  simp [rindAA_AB] at this

-- Over `ℕ`, the left-only repeat fails in an instance satisfying every inclusion dependency.
example : ¬ rindAA_AB.HoldsIn (schema.injectiveRows ℕ) ∧
    ∀ d : IND schema, d.HoldsIn (schema.injectiveRows ℕ) := by
  refine ⟨fun h => ?_, fun d => d.holdsIn_injectiveRows⟩
  have hinj : Function.Injective (![0, 1] : Fin 2 → ℕ) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨s, (hs : Function.Injective s), he⟩ :=
    (rindAA_AB.holdsIn_iff_exists_row _).1 h ![0, 1] hinj
  have h01 := hs ((he (0 : Fin 2)).symm.trans (he (1 : Fin 2)))
  simp [rindAA_AB] at h01

-- An ordinary inclusion dependency, read as a rind, has the same pattern; its kept
-- dependency holds exactly where the original does.
example {W : Type} (I : schema.Instance W) :
    (indAB.toRIND.toIND indAB.toRIND_samePattern).HoldsIn I ↔ indAB.HoldsIn I :=
  RIND.toIND_holdsIn_iff _ _ I

-- The kept dependency of `R[A, B, A] ⊆ T[C, D, C]` keeps the relations.
example (h : rindABA.SamePattern) :
    (rindABA.toIND h).source = false ∧ (rindABA.toIND h).target = true := ⟨rfl, rfl⟩

end Cslib.Databases.RepeatedInclusionDependenciesTests
