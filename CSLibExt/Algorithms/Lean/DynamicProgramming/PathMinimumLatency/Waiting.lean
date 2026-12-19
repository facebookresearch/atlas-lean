/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TravelingRepairmanDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Charging travel distance to waiting vertices

The same trip length contributes once to the arrival time of each vertex still waiting. This
representation allows a route that skips a nearer vertex on its first leg to be improved by
serving that vertex immediately. The comparison is with arbitrary permutations, not just ones
that already visit consecutive intervals.
-/

public section

namespace Cslib.Algorithms.Lean.PathMinimumLatency

open Finset MetaMathlibExt.Complexity.NPComplete.TravelingRepairman

variable {V : Type*}

/-- **Sum of arrival times along a continuation.** From the current location move to
the next listed stop and charge that leg once per remaining list entry, including the
stop reached. The starting occurrence contributes zero. The list need not be a
permutation: a repeated stop or a return to the start counts as another arrival.

Source: Afrati et al., [§2, eq. (2.1), p. 81](https://www.numdam.org/item/ITA_1986__20_1_79_0.pdf#page=4),
for distance multiplied by the number of locations still waiting. -/
@[expose] def charge (d : V → V → ℕ) (u : V) : List V → ℕ
  | [] => 0
  | v::vs => (vs.length + 1) * d u v + charge d v vs

private theorem shift (d : V → V → ℕ) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (u x : V) (vs : List V) : charge d u vs ≤ vs.length * d u x + charge d x vs := by
  cases vs with
  | nil => simp [charge]
  | cons y ys =>
    simp only [charge,List.length_cons]; have h := Nat.mul_le_mul_left (ys.length + 1) (tri u x y)
    rw [Nat.mul_add] at h; omega

private theorem erase_le [DecidableEq V] (d : V → V → ℕ) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (u x : V) (vs : List V) : charge d u (vs.erase x) ≤ charge d u vs := by
  induction vs generalizing u with
  | nil => rfl
  | cons y ys ih =>
    by_cases e : y = x
    · subst y; simp only [List.erase_cons_head,charge]; have h := shift d tri u x ys
      rw [Nat.succ_mul]; omega
    · rw [List.erase_cons_tail (by simpa using e)]; simp only [charge]
      exact Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.succ_le_succ (List.length_erase_le ..))) (ih y)

/-- **Serving a passed vertex immediately does not increase total latency.** Suppose
the first leg goes from the current location to a vertex $y$ via $x$ without any detour,
and $x$ occurs in the continuation. For a nonnegative distance satisfying the triangle
inequality, move $x$ to the front and delete its first old occurrence.
This remains valid for zero-length legs or coincident positions.

Source: Afrati et al., [§2, Lemma 1, pp. 80–81](https://www.numdam.org/item/ITA_1986__20_1_79_0.pdf#page=3),
for serving passed locations. The weak inequality in a possibly degenerate metric is proved here. -/
theorem serve_on_way [DecidableEq V] (d : V → V → ℕ) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (u x y : V) (ys : List V) (mem : x ∈ y::ys) (between : d u y = d u x + d x y) :
    charge d u (x :: (y::ys).erase x) ≤ charge d u (y::ys) := by
  by_cases e : y = x
  · subst y; simp
  · have inside := (List.mem_cons.mp mem).resolve_left (Ne.symm e)
    rw [List.erase_cons_tail (by simpa using e)]; simp only [charge,List.length_cons]
    have size := List.length_erase_of_mem inside
    have non : 0 < ys.length := List.length_pos_of_mem inside
    have eq : (ys.erase x).length + 1 = ys.length := by omega
    rw [eq,between,Nat.mul_add]; have short := erase_le d tri y x ys
    have fit : ys.length * d x y ≤ (ys.length + 1) * d x y := Nat.mul_le_mul_right _ (by omega)
    omega

private lemma length_cons_cons (I : TravelingRepairmanInstance) (u v : ℕ) (xs : List ℕ) :
    routeLength I (u::v::xs) = dist I u v + routeLength I (v::xs) := by
  simp [routeLength]

/-- **Agreement with the metric traveling-repairman objective.** On any instance,
charging each leg to the remaining vertices gives exactly the existing sum of the
lengths of all route prefixes, including the initial zero arrival time.

Source: Afrati et al., [§§1–2, pp. 79–81](https://www.numdam.org/item/ITA_1986__20_1_79_0.pdf#page=3),
for total delay and the waiting-count form of the recurrence. -/
theorem totalLatency_eq_charge (I : TravelingRepairmanInstance) (u : ℕ) (xs : List ℕ) :
    totalLatency I (u::xs) = charge (dist I) u xs := by
  induction xs generalizing u with
  | nil => simp [totalLatency,routeLength,charge]
  | cons v vs ih =>
    rw [charge,← ih]; unfold totalLatency
    simp only [List.length_cons]; rw [sum_range_succ']; simp only [List.take_succ_cons]
    simp only [length_cons_cons,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    simp [routeLength,List.take_zero]

end Cslib.Algorithms.Lean.PathMinimumLatency
