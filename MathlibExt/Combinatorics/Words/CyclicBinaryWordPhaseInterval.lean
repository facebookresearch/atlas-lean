/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! # The full phase interval for a circular binary prefix ledger -/

@[expose] public section
namespace PhaseWord
open Finset

/-- **A balanced ledger gives any two equal-length factors counts differing by at most one.**
The ledger is extended over successive turns rather than cutting off wrapped factors.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed factors and positions. The circular balance test is local. Defined here. -/
def Balanced (S : Nat → Int) := ∀ i j k,S (i+k)-S i ≤ S (j+k)-S j+1

/-- **A mechanical phase recovers every prefix by one integer division.**
The population increment after one turn is $h$ and the period is $n$.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
indexed positions. The mechanical ledger is local. Defined here. -/
def Phase (S : Nat → Int) (n : Nat) (h a : Int) :=
  0 ≤ a ∧ a < n ∧ ∀ i,S i=((i : Int)*h+a)/(n : Int)

/-- **The compatible integer phases form one explicit interval, nonempty exactly at balance.**
Let $n>0$, and let $S$ be an integer ledger with $S(0)=0$ and $S(i+n)=S(i)+h$ for all $i$.
Let $lo$ and $hi$ be the minimum and maximum of $nS(i)-ih$ over $0\le i<n$. Then the phases
are exactly the integers in $[hi,lo+n)$, so there are $\max(0,n-(hi-lo))$ of them for this
particular ledger, not ledgers modulo rotation. This interval is nonempty if and only if the
ledger is balanced. The statement applies to integer ledgers, not only to prefix counts of
binary words.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
indexed factors. The exact phase inverse is local. Proved here. -/
theorem interval (S : Nat → Int) (n : Nat) (h : Int) (pos : 0 < n) (zero : S 0 = 0)
    (turn : ∀ i, S (i + n) = S i + h) :
    let D := fun i : Nat => (n : Int)*S i-(i : Int)*h
    let vals := (range n).image D
    ∃ lo hi : Int,IsLeast (↑vals : Set Int) lo ∧ IsGreatest (↑vals : Set Int) hi ∧
      (∀ a,Phase S n h a ↔ hi ≤ a ∧ a < lo+n) ∧
      (Balanced S ↔ hi-lo < n) ∧ (Ico hi (lo+n)).card=((n : Int)-(hi-lo)).toNat := by
  intro D vals
  have period i : D (i+n)=D i := by dsimp [D]; rw [turn]; ring
  have rep (i : Nat) : D i=D (i%n) := by
    induction i using Nat.strong_induction_on with | ind i ih =>
      by_cases lt : i < n
      · rw [Nat.mod_eq_of_lt lt]
      · have e : i-n+n=i := by omega
        calc D i = D (i-n+n) := congrArg D e.symm
             _ = D (i-n) := period _
             _ = D ((i-n)%n) := ih _ (by omega)
             _ = D (i%n) := by nth_rw 2 [←e]; simp
  have mem (i : Nat) : D i ∈ vals := rep i ▸ mem_image_of_mem _ (mem_range.mpr (Nat.mod_lt _ pos))
  let live : vals.Nonempty := ⟨D 0,mem 0⟩
  let lo := vals.min' live; let hi := vals.max' live
  have lower i : lo ≤ D i := min'_le _ _ (mem i)
  have upper i : D i ≤ hi := le_max' _ _ (mem i)
  obtain ⟨a,_,ha⟩ := mem_image.mp (min'_mem vals live)
  obtain ⟨b,_,hb⟩ := mem_image.mp (max'_mem vals live)
  change D a=lo at ha; change D b=hi at hb
  have z : D 0=0 := by simp [D,zero]
  have np : (0 : Int) < n := by exact_mod_cast pos
  have fit (x) : Phase S n h x ↔ hi ≤ x ∧ x < lo+n := by
    have point (i) : S i=((i : Int)*h+x)/(n : Int) ↔ D i ≤ x ∧ x < D i+n := by
      have l := Int.ediv_mul_le ((i : Int)*h+x) np.ne'
      have u := Int.lt_ediv_add_one_mul_self ((i : Int)*h+x) np
      dsimp only [D]; constructor
      · intro e; rw [←e] at l u; constructor <;> nlinarith
      · rintro ⟨k,g⟩; by_contra ne; rcases lt_or_gt_of_ne ne with lt|lt <;>
          nlinarith [Int.mul_le_mul_of_nonneg_right (show _+1 ≤ _ from lt) np.le]
    constructor
    · rintro ⟨_,_,yes⟩; have l := (point b).1 (yes b); have r := (point a).1 (yes a); omega
    · rintro ⟨l,r⟩; have l0 := lower 0; have u0 := upper 0
      refine ⟨by omega,by omega,fun i => (point i).2 ⟨(upper i).trans l,?_⟩⟩
      have bound := lower i; omega
  have far (i k : Nat) : S (i+k*n)=S i+k*h := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,turn,ih]; push_cast; ring
  have balance : Balanced S ↔ hi-lo < n := by
    constructor
    · intro ok
      have near (i k : Nat) : |D (i+k)-D i| < n := by
        let c := S (i+k)-S i
        have lowBound (d : Nat) : S (i+k+d*k)-S (i+k) ≥ d*(c-1) := by
          induction d with
          | zero => simp
          | succ d ih => have v := ok i (i+k+d*k) k
                         rw [Nat.succ_mul,←Nat.add_assoc]; push_cast; dsimp [c] at *; linarith
        have upBound (d : Nat) : S (i+k+d*k)-S (i+k) ≤ d*(c+1) := by
          induction d with
          | zero => simp
          | succ d ih => have v := ok (i+k+d*k) i k
                         rw [Nat.succ_mul,←Nat.add_assoc]; push_cast; dsimp [c] at *; linarith
        have e : i+k+(n-1)*k=i+k*n := by
          have t : n-1+1=n := by omega
          calc i+k+(n-1)*k = i+k*(n-1+1) := by ring
               _ = _ := by rw [t]
        have l := lowBound (n-1); have u := upBound (n-1)
        rw [e,far] at l u; rw [Nat.cast_sub (by omega : 1 ≤ n)] at l u
        dsimp [c] at l u; rw [abs_lt]; dsimp only [D]; push_cast; constructor <;> nlinarith
      rcases le_total a b with le|le
      · have v := near a (b-a); rw [Nat.add_sub_of_le le,hb,ha] at v; exact (abs_lt.mp v).2
      · have v := near b (a-b); rw [Nat.add_sub_of_le le,ha,hb] at v
        have t := (abs_lt.mp v).1; omega
    · intro short i j k; have bound t : hi-n < D t ∧ D t ≤ hi := ⟨by have := lower t; omega,upper t⟩
      have a := bound (i+k); have b := bound i; have c := bound (j+k); have d := bound j
      dsimp only [D] at a b c d; push_cast at a c; by_contra! bad
      nlinarith [Int.mul_le_mul_of_nonneg_left (show S (j+k)-S j+2 ≤ S (i+k)-S i by omega) np.le]
  exact ⟨lo,hi,⟨min'_mem vals live,fun v m => min'_le vals v m⟩,
    ⟨max'_mem vals live,fun v m => le_max' vals v m⟩,
    fit,balance,by rw [Int.card_Ico]; congr 1; omega⟩

end PhaseWord
