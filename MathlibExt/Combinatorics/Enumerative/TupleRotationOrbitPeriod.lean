/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import MathlibExt.Combinatorics.Enumerative.TupleRotationOrbit

/-!
# Periods of tuple rotations

The size of the rotation orbit of a tuple over a finite alphabet is its least positive period.
This follows by indexing the orbit by the shifts below the least period.

## References

* Darij Grinberg and Peter Mao, *Necklaces over a Group with Identity Product*,
  Journal of Integer Sequences 29 (2026), Article 26.4.6, pp. 10–12 (Section 6).
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Grinberg/grinberg2.pdf
-/

namespace MetaMathlibExt

open Function

/-- **Iterating tuple rotation.** Rotating an $n$-tuple one step at a time $m$ times
is precomposition with the $m$-th power of the index rotation. -/
public theorem iterate_comp_finRotate {α : Type*} {n : ℕ} (m : ℕ) (x : Fin n → α) :
    (fun y : Fin n → α => y ∘ finRotate n)^[m] x = x ∘ ⇑((finRotate n) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [iterate_succ_apply', ih, pow_succ, Equiv.Perm.coe_mul, Function.comp_assoc]

/-- **Size of a tuple rotation orbit.** For a tuple over a finite alphabet, the number of distinct
cyclic shifts is the least positive number of steps that returns the tuple to itself. -/
public theorem ncard_tupleRotationOrbit_eq_minimalPeriod {α : Type*} [Finite α] {n : ℕ}
    (x : Fin n → α) :
    (tupleRotationOrbit x).ncard = minimalPeriod (fun y : Fin n → α => y ∘ finRotate n) x := by
  let rotate (y : Fin n → α) := y ∘ finRotate n
  have hi : Injective rotate := fun _ _ h => (finRotate n).surjective.injective_comp_right h
  have hp := minimalPeriod_pos_of_mem_periodicPts (hi.mem_periodicPts x)
  refine Set.ncard_eq_of_bijective (fun i _ => rotate^[i] x) ?_ ?_ ?_
  · rintro y ⟨m, rfl⟩
    exact ⟨m % minimalPeriod rotate x, Nat.mod_lt _ hp,
      (iterate_mod_minimalPeriod_eq (n := m)).trans (iterate_comp_finRotate m x)⟩
  · exact fun i _ => ⟨i, iterate_comp_finRotate i x⟩
  · exact fun i j hi hj e => iterate_injOn_Iio_minimalPeriod hi hj e

end MetaMathlibExt
