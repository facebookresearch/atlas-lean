/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Minimum forward traffic on a balanced ring

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, finite hash tables, pp. 66–67. Vadhan motivates static hashed addresses. This aggregate
model prescribes balanced input and output occupancy, permits wraparound, and charges for each
forwarded item crossing a bucket boundary.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BalancedRingForwardTraffic
open Finset

/-- **Cumulative net load before a boundary.** Number a circular table starting at
one chosen boundary. At each bucket the signed drift is arrivals minus final occupancy.
The empty prefix contributes zero; balance requires zero drift after one whole lap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, finite hash tables, pp. 66–67. Vadhan motivates finite hashing tables. This additive
account concerns aggregate transfers needed to reach prescribed bucket occupancies. -/
def netSum (d : ℕ → ℤ) (i : ℕ) := ∑ j ∈ range i,d j

/-- **Conserved clockwise boundary traffic.** The value at zero is the flow entering
the first bucket and the value at $n$ returns to that same boundary. Each unit increment
through a bucket is its signed excess. Only the counts through the first $n$ distinct
boundaries are charged; there is no negative flow or terminal stash.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, finite hash tables, pp. 66–67. The book uses finite addresses. A circular forwarding flow
and its traversal cost are separate modeling assumptions. -/
def feasible (d : ℕ → ℤ) (n : ℕ) (F : ℕ → ℤ) :=
  F n=F 0 ∧ (∀ i,i<n → 0 ≤ F i) ∧ ∀ i,i<n → F (i+1)=F i+d i

/-- **Unique minimum traffic on a balanced ring.** For a positive number of buckets
and balanced integral drift, subtract the smallest prefix sum from every prefix sum to obtain the
least nonnegative conserved boundary flow. Every feasible flow is that profile plus a
constant nonnegative whole-lap circulation on the active boundaries. Consequently its
cost exceeds the optimum by the number of buckets times that constant. A flow is optimal
iff some boundary has zero traffic; equality determines all active entries but not values
outside the finite table. No assignment or per-key search order is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, finite hash tables, pp. 66–67. Vadhan considers static hash placement. Here the exact
circulation gap and zero-boundary witness are for forward aggregate movement with a fixed target
occupancy. -/
theorem minimum (n : ℕ) (hn : 0 < n) (d : ℕ → ℤ) (balanced : netSum d n = 0) :
    let vals := (range n).image (netSum d)
    let m := vals.min' (by have h : 0 ∈ range n := mem_range.mpr hn; exact ⟨_,mem_image_of_mem _ h⟩)
    let best := fun i ↦ netSum d i-m; let cost := fun F : ℕ → ℤ ↦ ∑ i ∈ range n,F i
    feasible d n best ∧ ∀ F,feasible d n F →
      ∃ z : ℤ,0 ≤ z ∧ (∀ i,i ≤ n → F i=best i+z) ∧ cost F=cost best+n*z ∧
        (cost best=cost F ↔ ∃ i<n,F i=0) ∧ (cost best=cost F ↔ ∀ i<n,F i=best i) := by
  intro vals m best cost
  have bound i (lt : i<n) : m ≤ netSum d i := min'_le _ _ (mem_image_of_mem _ (mem_range.mpr lt))
  obtain ⟨j,hj,eq⟩ := mem_image.mp (min'_mem vals _)
  have witness : j<n := mem_range.mp hj
  have floor : best j=0 := by dsimp [best]; rw [eq,sub_self]
  have inc i : netSum d (i+1)=netSum d i+d i := sum_range_succ ..
  have valid : feasible d n best := by
    refine ⟨by change netSum d n-m=netSum d 0-m; rw [balanced]; simp [netSum],
      fun i lt ↦ sub_nonneg.mpr (bound _ lt),?_⟩
    intro i _; dsimp [best]; rw [inc]; ring
  refine ⟨valid,?_⟩; intro F h
  have form i (hi : i ≤ n) : F i=netSum d i+F 0 := by
    induction i with
    | zero => simp [netSum]
    | succ i ih => rw [h.2.2 i (by omega),inc,ih (by omega)]; ring
  let z := m+F 0
  have same i (hi : i ≤ n) : F i=best i+z := by rw [form i hi]; dsimp [best,z]; ring
  have atJ := same j witness.le; rw [floor,zero_add] at atJ
  have pos : 0 ≤ z := atJ ▸ h.2.1 j witness
  have sum : cost F=cost best+n*z := by
    dsimp [cost]; rw [sum_congr rfl (fun i hi ↦ same i (mem_range.mp hi).le),sum_add_distrib]
    simp
  have tie : cost best=cost F ↔ z=0 := by rw [sum]; simp [hn.ne']
  refine ⟨z,pos,same,sum,?_,?_⟩
  · rw [tie]; constructor
    · intro zero; exact ⟨j,witness,atJ.trans zero⟩
    · rintro ⟨i,lt,empty⟩; have eq := same i lt.le; have non := valid.2.1 i lt; omega
  · rw [tie]; constructor
    · intro zero i lt; simpa [zero] using same i lt.le
    · intro all; have := all j witness; omega

end MathlibExt.Combinatorics.BalancedRingForwardTraffic
