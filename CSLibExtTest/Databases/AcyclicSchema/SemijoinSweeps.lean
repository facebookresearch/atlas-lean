/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.AcyclicSchema.SemijoinSweeps
import Mathlib.Data.Fin.VecNotation

/-!
# Finite saturation rather than one-pass pruning

Two complete sweep orders behave differently on the first pass. Both ultimately preserve
precisely the same rows. A cyclic example shows why this is not a global-consistency test.
-/

namespace Cslib.Databases.AcyclicSchema.SweepTests

private def path : Fin 3 → Finset (Fin 2) := ![{0}, {0, 1}, {1}]
private def input : Fin 3 → Finset (Tuple (Fin 2) ℕ) :=
  ![{![some 7, none], ![some 8, none]}, {![some 7, some 7], ![some 8, some 8]},
    {![none, some 8]}]
private def output : Fin 3 → Finset (Tuple (Fin 2) ℕ) :=
  ![{![some 8, none]}, {![some 8, some 8]}, {![none, some 8]}]
private def fwd : List (Fin 3 × Fin 3) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

private theorem complete_fwd : ∀ i j, (i, j) ∈ fwd := by decide
private theorem typed : Expr.Conforms path input := by
  unfold Expr.Conforms IsOver Tuple.IsOver; decide

-- The root row for 7 still has a partner when the first command block inspects it.
-- Reversing the order removes that partner before the root is inspected.
example : runSemijoins path fwd input 0 = input 0 ∧
    runSemijoins path fwd input 1 = output 1 ∧
    runSemijoins path fwd.reverse input = output ∧ runSemijoins path fwd input ≠ output := by
  decide

private theorem twice : runSemijoins path (fwd ++ fwd) input = output := by decide

-- Pairwise supports in a cycle need not comprise one global witness. Here the three
-- edges of a triangle each demand different Boolean colors at their endpoints.
private def edges : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {2, 0}]
private def colorRows : Fin 3 → Finset (Tuple (Fin 3) ℕ) :=
  ![{![some 0, some 1, none], ![some 1, some 0, none]},
    {![none, some 0, some 1], ![none, some 1, some 0]},
    {![some 0, none, some 1], ![some 1, none, some 0]}]

private theorem edgeTyped : Expr.Conforms edges colorRows := by
  unfold Expr.Conforms IsOver Tuple.IsOver; decide
private theorem edgeSupported : PairwiseConsistent edges colorRows := by
  unfold PairwiseConsistent; decide

private theorem noColoring : fullJoin edges colorRows = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro t ⟨_, h⟩
  have split (i : Fin 3) := h i
  have h01 := split 0; have h12 := split 1; have h20 := split 2
  change t.restrict (edges 0) ∈ ({![some 0, some 1, none], ![some 1, some 0, none]} :
    Finset (Tuple (Fin 3) ℕ)) at h01
  change t.restrict (edges 1) ∈ ({![none, some 0, some 1], ![none, some 1, some 0]} :
    Finset (Tuple (Fin 3) ℕ)) at h12
  change t.restrict (edges 2) ∈ ({![some 0, none, some 1], ![some 1, none, some 0]} :
    Finset (Tuple (Fin 3) ℕ)) at h20
  simp only [Finset.mem_insert, Finset.mem_singleton] at h01 h12 h20
  have atV {i : Fin 3} {r : Tuple (Fin 3) ℕ} (hr : t.restrict (edges i) = r)
      (v : Fin 3) (hv : v ∈ edges i) : t v = r v := by simpa [hv] using congrFun hr v
  rcases h01 with h | h <;> rcases h12 with k | k <;> rcases h20 with j | j
  all_goals
    have h0 := atV h 0 (by decide); have h1 := atV h 1 (by decide)
    have k1 := atV k 1 (by decide); have k2 := atV k 2 (by decide)
    have j2 := atV j 2 (by decide); have j0 := atV j 0 (by decide)
    first
    | exact (show some 0 ≠ some (1 : ℕ) by decide) (h1.symm.trans k1)
    | exact (show some 1 ≠ some (0 : ℕ) by decide) (h1.symm.trans k1)
    | exact (show some 0 ≠ some (1 : ℕ) by decide) (k2.symm.trans j2)
    | exact (show some 1 ≠ some (0 : ℕ) by decide) (k2.symm.trans j2)
    | exact (show some 0 ≠ some (1 : ℕ) by decide) (j0.symm.trans h0)
    | exact (show some 1 ≠ some (0 : ℕ) by decide) (j0.symm.trans h0)

-- The caller need not choose a favorable ordering. Mixing two complete orderings
-- (and repeating commands) still computes the greatest subinstance once the bound is met.
private def alternate : List (List (Fin 3 × Fin 3)) := [fwd, fwd.reverse, fwd ++ fwd, fwd, fwd]

private theorem alternate_complete : ∀ P ∈ alternate, ∀ i j, (i, j) ∈ P := by
  intro P h i j
  simp only [alternate, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [complete_fwd i j]

private theorem alternate_result : runSemijoins path alternate.flatten input = output := by
  change runSemijoins path
    (fwd ++ (fwd.reverse ++ ((fwd ++ fwd) ++ (fwd ++ (fwd ++ []))))) input = _
  have o : PairwiseConsistent path output := by unfold PairwiseConsistent; decide
  have firstTwo : runSemijoins path (fwd ++ fwd.reverse) input = output := by decide
  rw [← List.append_assoc, runSemijoins, List.foldl_append]
  change runSemijoins path _ (runSemijoins path (fwd ++ fwd.reverse) input) = output
  rw [firstTwo, runSemijoins_eq_of_pairwise o]

example : pairwiseReduction path input = output := by
  rw [← run_complete_sweeps_eq typed alternate alternate_complete (by decide)]
  exact alternate_result

-- Omitting ordered pairs can leave an unsupported extent untouched on every pass.
example : runSemijoins path [(0, 0)] input = input ∧ ¬ PairwiseConsistent path input := by
  unfold PairwiseConsistent; decide

example : pairwiseReduction edges colorRows = colorRows ∧
    (∀ i, (colorRows i).Nonempty) ∧ fullJoin edges colorRows = ∅ := by
  have h := pairwiseReduction_isGreatest edgeTyped
  exact ⟨le_antisymm h.1.1 (h.2 ⟨le_rfl, edgeSupported⟩), by decide, noColoring⟩

-- At total row count zero, zero sweeps suffice, including for schemas with no relation names.
example {A : Type*} [Fintype A] [DecidableEq A] (sch : Fin 0 → Finset A)
    (I : Fin 0 → Finset (Tuple A ℕ)) : pairwiseReduction sch I = I :=
  funext fun i => Fin.elim0 i

example {N A : Type*} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A]
    (sch : N → Finset A) : pairwiseReduction sch (fun _ => ∅) = fun _ => ∅ := by
  have h : Expr.Conforms sch (fun _ => (∅ : Finset (Tuple A ℕ))) :=
    fun _ _ ht => (Finset.notMem_empty _ ht).elim
  have e := run_complete_sweeps_eq h [] (by simp) (by simp)
  exact e.symm

end Cslib.Databases.AcyclicSchema.SweepTests
