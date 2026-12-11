/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.OddFibonacciIndecomposableNcnnEquivAvoid3213412
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# Tests of indecomposable partitions and pattern avoidance

The four-point examples distinguish crossing, nesting, decomposability, and
containment of each forbidden pattern. They also exercise the exported equivalence.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.OddFibonacciIndecomposableNcnnEquivAvoid3213412

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

private instance kerDecidable (f : Fin 4 → Fin 4) : DecidableRel (Setoid.ker f).r :=
  fun x y => inferInstanceAs (Decidable (f x = f y))

private def labelledPartition (f : Fin 4 → Fin 4) :
    Finpartition (Finset.univ : Finset (Fin 4)) := Finpartition.ofSetoid (Setoid.ker f)

private theorem labelledPart_eq (f : Fin 4 → Fin 4) (x y : Fin 4) :
    (labelledPartition f).part x = (labelledPartition f).part y ↔ f x = f y := by
  exact ((labelledPartition f).mem_part_iff_part_eq_part
    (Finset.mem_univ x) (Finset.mem_univ y)).symm.trans
    ((Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker f) (a := y) (b := x)).trans eq_comm)

private noncomputable def cycle4 : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective ![1, 2, 3, 0] (by decide)

private noncomputable def reverse4 : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective ![3, 2, 1, 0] (by decide)

private noncomputable def doubleSwap4 : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective ![2, 3, 0, 1] (by decide)

example : Nonempty ({P : Finpartition (Finset.univ : Finset (Fin 4)) //
      IsNoncrossingNonnesting P ∧ IsIndecomposablePartition P} ≃
    {σ : Equiv.Perm (Fin 4) //
      ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412 ∧ IsIndecomposablePerm σ}) :=
  indecomposable_ncnn_equiv_avoid_321_3412 4 (by decide)

example : IsNoncrossingNonnesting (labelledPartition ![0, 1, 2, 0]) := by
  simp only [IsNoncrossingNonnesting, NoncrossingPartition.IsNoncrossing,
    NoncrossingPartition.HasCrossing, labelledPart_eq, IsPartitionArc]
  decide

example : IsIndecomposablePartition (labelledPartition ![0, 1, 2, 0]) := by
  intro k hk hkn
  interval_cases k <;> decide

example : IsNoncrossingNonnesting (labelledPartition ![0, 0, 0, 0]) := by
  simp only [IsNoncrossingNonnesting, NoncrossingPartition.IsNoncrossing,
    NoncrossingPartition.HasCrossing, labelledPart_eq, IsPartitionArc]
  decide

example : IsIndecomposablePartition (labelledPartition ![0, 0, 0, 0]) := by
  intro k hk hkn
  interval_cases k <;> decide

example : ¬ NoncrossingPartition.IsNoncrossing (labelledPartition ![0, 1, 0, 1]) := by
  simp only [NoncrossingPartition.IsNoncrossing, NoncrossingPartition.HasCrossing, labelledPart_eq]
  decide

example : NoncrossingPartition.IsNoncrossing (labelledPartition ![0, 1, 1, 0]) := by
  simp only [NoncrossingPartition.IsNoncrossing, NoncrossingPartition.HasCrossing, labelledPart_eq]
  decide

example : ¬ IsNoncrossingNonnesting (labelledPartition ![0, 1, 1, 0]) := by
  simp only [IsNoncrossingNonnesting, NoncrossingPartition.IsNoncrossing,
    NoncrossingPartition.HasCrossing, labelledPart_eq, IsPartitionArc]
  decide

example : IsNoncrossingNonnesting (labelledPartition ![0, 0, 1, 1]) := by
  simp only [IsNoncrossingNonnesting, NoncrossingPartition.IsNoncrossing,
    NoncrossingPartition.HasCrossing, labelledPart_eq, IsPartitionArc]
  decide

example : ¬ IsIndecomposablePartition (labelledPartition ![0, 0, 1, 1]) := by
  intro h
  apply h 2 (by decide) (by decide)
  intro b hb
  obtain ⟨x, hx⟩ := (labelledPartition ![0, 0, 1, 1]).nonempty_of_mem_parts hb
  have hpart := (labelledPartition ![0, 0, 1, 1]).part_eq_of_mem hb hx
  have same (y : Fin 4) (hy : y ∈ b) : (![0, 0, 1, 1] : Fin 4 → Fin 4) x = ![0, 0, 1, 1] y := by
    have hm : y ∈ (labelledPartition ![0, 0, 1, 1]).part x := hpart.symm ▸ hy
    exact (Finpartition.mem_part_ofSetoid_iff_rel
      (s := Setoid.ker (![0, 0, 1, 1] : Fin 4 → Fin 4))).mp hm
  fin_cases x
  · left; intro y hy; have hs := same y hy; fin_cases y <;> simp_all
  · left; intro y hy; have hs := same y hy; fin_cases y <;> simp_all
  · right; intro y hy; have hs := same y hy; fin_cases y <;> simp_all
  · right; intro y hy; have hs := same y hy; fin_cases y <;> simp_all

example : ¬ HasPattern cycle4 pat321 ∧ ¬ HasPattern cycle4 pat3412 := by
  decide +kernel

example : IsIndecomposablePerm cycle4 := by
  intro k hk hkn
  interval_cases k <;> decide

example : HasPattern reverse4 pat321 := by
  decide +kernel

example : ¬ HasPattern doubleSwap4 pat321 ∧ HasPattern doubleSwap4 pat3412 := by
  decide +kernel

example : IsIndecomposablePerm doubleSwap4 := by
  intro k hk hkn
  interval_cases k <;> decide

example : ¬ IsIndecomposablePerm (Equiv.refl (Fin 4)) := by
  intro h
  exact h 2 (by decide) (by decide) (by decide)

end MathlibExtTest.Combinatorics.Enumerative.OddFibonacciIndecomposableNcnnEquivAvoid3213412
