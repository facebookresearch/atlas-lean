/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic

/-!
# Periodic overflow and the first spare bucket

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hash lookups, pp. 66–67. Vadhan discusses hash buckets in static lookup. The
circular spill model, its periodic boundary condition and the extra crossing count are proved
here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CircularProbeSpillTransfer

/-- **Unplaced keys after scanning a block of buckets.** Each list entry is the signed
number of home keys minus the capacity of that bucket. Add it to incoming spill and
truncate at zero before proceeding. Entries and carries use integers so that surplus
slots need no separate case in the scan.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hash lookups, pp. 66–67. Vadhan discusses static bucket storage. The directed
spill recurrence for this probing model is defined here. -/
def spill : List ℤ → ℤ → ℤ
  | [],b => b
  | a::L,b => spill L (max 0 (b+a))

/-- **Total crossings of successive right bucket boundaries during one sweep.** Charge
each unplaced key once for every boundary it crosses after processing the bucket. The
incoming carry itself is not charged. A complete sweep may end with keys still in transit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hash lookups, pp. 66–67. Vadhan discusses access costs in a dictionary. This
one-pass spill cost is defined here. -/
def cost : List ℤ → ℤ → ℤ
  | [],_ => 0
  | a::L,b => max 0 (b+a)+cost L (max 0 (b+a))

/-- **Length of the initial run of buckets without strict spare capacity.** Start with
the given carry and stop at the first bucket whose spare slots exceed all outstanding
keys. If the block never absorbs an extra key, its full length is returned.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hash lookups, pp. 66–67. Vadhan discusses bucket collisions. This
boundary-crossing length for probing is defined here. -/
def reach : List ℤ → ℤ → ℕ
  | [],_ => 0
  | a::L,b => if 0 ≤ b+a then reach L (b+a)+1 else 0

private theorem transfer (L : List ℤ) (b : ℤ) (hb : 0 ≤ b) :
    spill L b=max (spill L 0) (b+L.sum) := by
  induction L generalizing b with
  | nil => simp [spill,hb]
  | cons a L ih =>
    change spill L (max 0 (b+a))=max (spill L (max 0 (0+a))) (b+(a::L).sum)
    rw [ih _ (le_max_left ..),ih (max 0 (0+a)) (le_max_left ..),List.sum_cons,zero_add]
    have h := ih 0 le_rfl; omega

/-- **Periodic carry classification and the first spare bucket.**
For a nonnegative starting carry on an integer bucket cycle, a strictly negative total
excess gives just the empty-start terminal carry as a periodic boundary condition. A
zero total permits any carry at least that large; a positive total permits none. For
any cut and nonnegative initial carry, one extra incoming key raises the crossing cost
exactly by the number of initial buckets having no strict spare slot under the reference
sweep. A bucket with exactly enough capacity still passes the extra key onwards.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hash lookups, pp. 66–67. Vadhan considers collisions in a static dictionary.
Periodic spill classification and the extra-key crossing identity for this circular probing model
are proved here. -/
theorem classify (L : List ℤ) (b : ℤ) (hb : 0 ≤ b) :
    (spill L b=b ↔ (L.sum < 0 ∧ b=spill L 0) ∨ (L.sum=0 ∧ spill L 0 ≤ b)) ∧
      cost L (b+1)-cost L b=(reach L b : ℤ) := by
  refine ⟨by rw [transfer L b hb]; omega,?_⟩
  have diff (S : List ℤ) (c : ℤ) : cost S (c+1)-cost S c=(reach S c : ℤ) := by
    induction S generalizing c with
    | nil => rfl
    | cons a S ih =>
      by_cases h : 0 ≤ c+a
      · have p : max 0 (c+1+a)=c+a+1 := by omega
        simp only [cost,reach,ite_eq_left h,p,max_eq_right h,Nat.cast_add,Nat.cast_one]
        have := ih (c+a); omega
      · have p : max 0 (c+1+a)=0 := by omega
        simp [cost,reach,h,p,max_eq_left (by omega : c+a ≤ 0)]
  exact diff L b

end MathlibExt.Combinatorics.CircularProbeSpillTransfer
