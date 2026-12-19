/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Least unresolved-prefix count for a finite dyadic coin -/

@[expose] public section
namespace CoinFrontier

/-- **The threshold table fills equally sized prefix blocks in their ticket order.**
With capacity $B$, a block holding $r$ remaining successful tickets takes the lesser of
$r$ and $B$. In the next block there are $\max\{r-B,0\}$ tickets left. Capacities greater
than zero and sufficient total space are hypotheses of the extremal statement.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.3, Lemma 7.14, pp. 124–125, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source treats biased-coin simulation. Defined here. -/
def fill (B : Nat) : Nat → Nat → List Nat
  | 0,_ => [] | n+1,m => min m B::fill B n (m-B)

/-- **An unresolved block contains both successful and unsuccessful full tapes.**
The input lists numbers of successful continuations at a fixed prefix depth. Every block
has the same positive capacity; zero and full blocks already determine the answer.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.3, Lemma 7.14, pp. 124–125, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source treats biased-coin simulation. Defined here. -/
def mixed (B : Nat) (xs : List Nat) := xs.countP (fun x => decide (0<x ∧ x<B))

/-- **The same initial-interval ticket assignment minimizes the frontier at every depth.**
For any positive block capacity and sufficient space, its block occupancies sum to the
required success mass and have at most one mixed block, exactly when that mass is not a
multiple of the capacity. Every competing list of valid occupancies with that mass has
at least as many mixed blocks. Entry $i$ is determined by the initial interval alone.
For $2^d$ prefix blocks of capacity $2^r$ this gives the minimum unresolved probability
as the minimum count divided by $2^d$, simultaneously for all splits of the bit budget.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.3, Lemma 7.14, pp. 124–125, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source treats biased-coin simulation. Proved here. -/
theorem optimum (B n m : Nat) (positive : 0 < B) (room : m ≤ n * B) :
    let xs := fill B n m
    xs.length=n ∧ xs.sum=m ∧ (∀ i<n, xs[i]?=some (min B (m-i*B))) ∧
    mixed B xs=(if B ∣ m then 0 else 1) ∧
    ∀ ys : List Nat, ys.length=n → ys.sum=m → (∀ y ∈ ys,y≤B) → mixed B xs≤mixed B ys := by
  have packed (s r : Nat) (h : r≤s*B) : (fill B s r).length=s ∧ (fill B s r).sum=r ∧
      (∀ i<s, (fill B s r)[i]?=some (min B (r-i*B))) ∧
      mixed B (fill B s r)=(if B ∣ r then 0 else 1) := by
    induction s generalizing r with
    | zero => have z : r=0 := by simpa using h
              simp [z,fill,mixed]
    | succ s ih =>
      have cap : r-B≤s*B := by rw [Nat.succ_mul] at h; omega
      obtain ⟨len,sum,index,count⟩ := ih (r-B) cap
      refine ⟨by simp [fill,len],by simp [fill,sum]; omega,?_,?_⟩
      · intro i hi; cases i with
        | zero => simp [fill,min_comm]
        | succ i => simp [fill,index i (by omega),Nat.succ_mul]; omega
      · by_cases low : r<B
        · have small : B ∣ r ↔ r=0 := by
            constructor
            · intro d; by_contra z; have := Nat.le_of_dvd (Nat.pos_of_ne_zero z) d; omega
            · rintro rfl; simp
          have tail : mixed B (fill B s (r-B))=0 := by
            simpa [Nat.sub_eq_zero_of_le low.le] using count
          by_cases zr : r=0 <;> simp_all [mixed,fill,List.countP_cons]
        · have br : B≤r := by omega
          have dv : B ∣ r-B ↔ B ∣ r := by
            have eq : r-B+B=r := Nat.sub_add_cancel br
            exact ⟨fun a => eq ▸ dvd_add a (dvd_refl B),fun a => Nat.dvd_sub a (dvd_refl B)⟩
          simpa [mixed,fill,min_eq_right br,dv] using count
  have need (ys : List Nat) (valid : ∀ y ∈ ys,y≤B) (zero : mixed B ys=0) : B ∣ ys.sum := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have yy := valid y (by simp); have rest := ih (fun x hx => valid x (by simp [hx]))
      by_cases z : y=0 <;> by_cases full : y=B <;> simp_all [mixed,List.countP_cons]
      have mid : 0<y ∧ y<B := by omega
      simp [mid] at zero; omega
  intro xs; obtain ⟨len,sum,vals,eq⟩ := packed n m room
  refine ⟨len,sum,vals,eq,?_⟩; intro ys _ sy valid; rw [eq]; split
  · omega
  · by_contra! bad; have zero : mixed B ys=0 := by omega
    have := need ys valid zero; grind

/-- **The threshold table minimizes the total unresolved tape mass over all proper prefixes.**
A depth-$d$ prefix corresponds to $2^{n-d}$ consecutive tickets in a table of size $2^n$.
Ticket numbers less than $m$ are successes. At every depth the block counts in this same
table are those specified by `fill`. Multiplying mixed counts by block sizes gives the
number of still unresolved full tapes; its sum over depths bounds the total bit cost
from below for every table with that success mass.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.3, Lemma 7.14, pp. 124–125, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The text treats biased-coin simulation. Proved here. -/
theorem allDepths (n m : Nat) (cap : m ≤ 2 ^ n) (ys : Nat → List Nat)
    (valid : ∀ d < n, (ys d).length = 2 ^ d ∧ (ys d).sum = m ∧ ∀ y ∈ ys d, y ≤ 2 ^ (n - d)) :
    (∀ B i, ((Finset.range B).filter (fun j => i*B+j<m)).card=min B (m-i*B)) ∧
    (∑ d ∈ Finset.range n, mixed (2^(n-d)) (fill (2^(n-d)) (2^d) m)*2^(n-d))≤
      ∑ d ∈ Finset.range n, mixed (2^(n-d)) (ys d)*2^(n-d) := by
  constructor
  · intro B i
    have eq : (Finset.range B).filter (fun j => i*B+j<m)=Finset.range (min B (m-i*B)) := by
      ext j; simp; omega
    rw [eq,Finset.card_range]
  · apply Finset.sum_le_sum; intro d mem; have lt := Finset.mem_range.mp mem
    have room : m≤2^d*2^(n-d) := by rw [←pow_add]; simpa [Nat.add_sub_of_le lt.le] using cap
    obtain ⟨len,sum,b⟩ := valid d lt
    exact Nat.mul_le_mul_right _ ((optimum _ _ _ (by positivity) room).2.2.2.2 _ len sum b)

end CoinFrontier
