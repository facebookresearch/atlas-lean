/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Joint interval rounding by a uniform offset

Context: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24, estimates an oracle average
from independent samples; that passage does not treat this rounding. The results here are
derived in this file, except the total-mass clause of `law`, which comes from Hermite's identity.
-/

@[expose] public section
namespace MathlibExt.Probability.CommonOffsetIntervalRounding
open Finset

/-- **Rounded interval count.** For positive denominator $D$, choose one offset among
$0,\ldots,D-1$ and apply integer division to each endpoint after translation. Subtract the
rounded lower endpoint from the rounded upper one. Using the same offset across intervals
ensures adjacent counts add without gaps or double counting.

Source: the definition is introduced here. For context only:
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24, estimates averages by independent
samples and does not treat this rounding. -/
def blocks (D a n t : ℕ) := (a+n+t)/D-(a+t)/D

private lemma floorSum (D : ℕ) (pos : 0 < D) (x : ℕ) : (∑ t ∈ range D,(x+t)/D)=x := by
  induction x with
  | zero =>
    apply sum_eq_zero; intro i hi
    simpa only [Nat.zero_add] using Nat.div_eq_of_lt (mem_range.mp hi)
  | succ x ih =>
    have e := sum_range_succ' (fun t ↦ (x+t)/D) D; rw [sum_range_succ] at e
    simp only [Nat.add_zero,Nat.add_div_right _ pos,ih] at e
    have shift (t : ℕ) : x.succ+t=x+(t+1) := by omega
    simp_rw [shift]; omega

/-- **Simultaneous consistency and exact interval error.**
On any contiguous interval of numerator length $n$ and denominator $D>0$, the shared-offset
count equals its lower quotient or that quotient plus one. Exactly $n$ modulo $D$ offsets give
the larger result; all $D$ counts sum to $n$. Adjacent intervals add exactly at every offset. No
independence between their errors is asserted, and the starting numerator can be arbitrarily
large.

Source: the total-mass clause, $\sum_{t<D}\mathrm{blocks} = n$, is the difference of two
instances of the discrete form of Hermite's identity (not read; unverified),
$\sum_{t<D}\lfloor (x+t)/D\rfloor = x$, stated in Mathlib as `Int.sum_range_add_ediv`. The
two-value law, the frequency count and the additivity are derived here. For context only:
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24, discusses averaging by independent
samples and does not treat this rounding. -/
theorem law (D a n : ℕ) (pos : 0 < D) :
    (∀ t < D, blocks D a n t=n/D ∨ blocks D a n t=n/D+1) ∧
      (∑ t ∈ range D,blocks D a n t)=n ∧ #{t ∈ range D | n/D < blocks D a n t}=n%D ∧
      ∀ t m, blocks D a (n+m) t=blocks D a n t+blocks D (a+n) m t := by
  have add (a n t : ℕ) : blocks D a n t+(a+t)/D=(a+n+t)/D := by
    unfold blocks; exact Nat.sub_add_cancel (Nat.div_le_div_right (by omega))
  have cases' (t : ℕ) : blocks D a n t=n/D ∨ blocks D a n t=n/D+1 := by
    have e := Nat.add_div (a := a+t) (b := n) pos
    have z := add a n t; rw [show a+t+n=a+n+t by omega] at e; split_ifs at e <;> omega
  have total : (∑ t ∈ range D,blocks D a n t)=n := by
    have e := sum_congr (s₁ := range D) rfl (fun t _ ↦ add a n t)
    rw [sum_add_distrib,floorSum D pos a,floorSum D pos (a+n)] at e; omega
  refine ⟨fun t _ ↦ cases' t,total,?_,?_⟩
  · have ex t : blocks D a n t=n/D+(if n/D < blocks D a n t then 1 else 0) := by
      rcases cases' t with h|h <;> simp [h]
    have split := sum_congr (s₁ := range D) rfl (fun t _ ↦ ex t)
    rw [total,sum_add_distrib] at split
    simp only [sum_const,card_range,nsmul_eq_mul,← card_filter] at split
    have z := Nat.div_add_mod n D
    change n = D*(n/D)+ #{t ∈ range D | n/D < blocks D a n t} at split
    omega
  · intro t m; have l := add a n t; have r := add (a+n) m t; have z := add a (n+m) t
    rw [Nat.add_assoc a n m] at r; omega

/-- **Scaled squared interval error.** With integer numerator length $n$ and denominator
$D>0$, summed over all $D$ offsets, the squared error in numerator
units, $(D\cdot\mathrm{blocks}-n)^2$, equals $D r (D-r)$, where $r = n \bmod D$.

Source: derived here, from the two adjacent counts and their frequencies in `law`. For context
only: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24, estimates averages by independent
samples and does not treat this rounding. -/
theorem squared (D a n : ℕ) (pos : 0 < D) :
    let r := n%D
    (∑ t ∈ range D, ((D:ℤ)*(blocks D a n t : ℤ)-n)^2) = (D:ℤ)*r*(D-r) := by
  intro r
  let U := (range D).filter (fun t ↦ n/D < blocks D a n t)
  have sz : U.card=r := (law D a n pos).2.2.1
  have eq : (n:ℤ) = (D:ℤ)*(n/D:ℕ)+r := by exact_mod_cast (Nat.div_add_mod n D).symm
  have entry t (ht : t ∈ range D) : ((D:ℤ)*(blocks D a n t:ℤ)-n)^2 =
      if n/D < blocks D a n t then ((D:ℤ)-r)^2 else (r:ℤ)^2 := by
    rcases (law D a n pos).1 t (mem_range.mp ht) with h|h
    · rw [h,ite_eq_right (lt_irrefl _)]
      have z : (D:ℤ)*(n/D:ℕ)-n= - (r:ℤ) := by linarith only [eq]
      rw [z]; ring
    · rw [h,ite_eq_left (Nat.lt_succ_self _),Nat.cast_add,Nat.cast_one]
      have z : (D:ℤ)*((n/D:ℕ)+1)-n=(D:ℤ)-r := by linarith only [eq]
      rw [z]
  have no : (range D).filter (fun t ↦ ¬n/D < blocks D a n t) = range D \ U := by
    ext t; simp [U]; tauto
  rw [sum_congr rfl entry,sum_ite,no]
  change (∑ _ ∈ U, ((D:ℤ)-r)^2) + (∑ _ ∈ range D \ U,(r:ℤ)^2) = _
  have sub : U ⊆ range D := filter_subset ..
  simp only [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,card_range,sz]
  rw [Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt _ pos))]; ring

end MathlibExt.Probability.CommonOffsetIntervalRounding
