/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # Decay of the upper layers of Boolean restrictions -/

@[expose] public section
namespace LayerDecay

/-- **Size of a restriction layer.** For natural numbers $n$ and $t$, `layer n t` is the
number $\binom{n}{t}2^t$, which the source gives as the number $|R_t|$ of restrictions fixing
$t$ of $n$ variables.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.1.2, p. 237, and Chapter 13 exercises, Exercise 3, p. 252,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The proof uses this count for the
restriction layer. -/
def layer (n t : Nat) := n.choose t * 2^t

private theorem step (n j : Nat) : layer n (j+1)*(j+1) = layer n j*(2*(n-j)) := by
  unfold layer; rw [pow_succ]; have h := Nat.choose_succ_right_eq n j
  calc n.choose (j+1)*(2^j*2)*(j+1) = (n.choose (j+1)*(j+1))*(2^j*2) := by ring
       _ = _ := by rw [h]; ring

/-- **Geometric majorant for all subsequent fixed-coordinate layers.**
For any dimension $n$, starting level $t$ and offset $k$, $\binom{n}{t+k}2^{t+k}$ is at
most $\binom{n}{t}2^t$ times $r^k$, where $r=2(n-t)/(t+1)$ with natural subtraction.
The ratio need not be below one for the inequality; when it is, the bound decays.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.1.2, p. 237, and Chapter 13 exercises, Exercise 3, p. 252,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise asks for a binomial ratio.
This version retains the assignment-bit factor. -/
theorem decay (n t k : Nat) :
    (layer n (t+k) : ℚ) ≤ layer n t * ((2*(↑(n-t) : ℚ))/(t+1))^k := by
  let r := (2*(↑(n-t) : ℚ))/(t+1)
  have scale (j : Nat) (h : t ≤ j) : (layer n (j+1) : ℚ) ≤ layer n j*r := by
    have eq := step n j
    have eq' : (layer n (j+1) : ℚ)*(j+1) = layer n j*(2*(↑(n-j):ℚ)) := by exact_mod_cast eq
    have den : (0:ℚ) < t+1 := by positivity
    have le : (t:ℚ) ≤ j := by exact_mod_cast h
    have gap : (↑(n-j):ℚ) ≤ ↑(n-t) := by exact_mod_cast (show n-j ≤ n-t by omega)
    dsimp [r]; rw [←mul_div_assoc,le_div_iff₀ den]
    calc (layer n (j+1):ℚ)*(t+1) ≤ layer n (j+1)*(j+1) := by gcongr
         _ = _ := eq'
         _ ≤ _ := by gcongr
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,pow_succ,←mul_assoc]
    exact (scale _ (by omega)).trans (mul_le_mul_of_nonneg_right ih (by dsimp [r]; positivity))

/-- **Finite upper-tail estimate for a contracting restriction layer.**
When $2(n-t)<t+1$, every finite sum of the consecutive values $\binom{n}{j}2^j$ starting at
$j=t+s$ is bounded by $\binom{n}{t}2^t r^s/(1-r)$, where $r=2(n-t)/(t+1)$ with natural
subtraction. This includes empty sums and ranges extending beyond $n$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.1.2, p. 237, and Chapter 13 exercises, Exercise 3, p. 252,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This supplies an explicit summable tail
bound for the counting step, not the switching lemma. -/
theorem tail (n t s m : Nat) (h : 2 * (n - t) < t + 1) :
    let r := (2*(↑(n-t):ℚ))/(t+1)
    (∑ j ∈ Finset.range m, (layer n (t+s+j) : ℚ)) ≤ layer n t*r^s/(1-r) := by
  intro r
  have pos : 0 ≤ r := by dsimp [r]; positivity
  have lt : r < 1 := by dsimp [r]; rw [div_lt_one (by positivity)]; exact_mod_cast h
  have geo (d : Nat) : (∑ j ∈ Finset.range d, r^j)*(1-r) = 1-r^d := by
    induction d with
    | zero => simp
    | succ d ih => rw [Finset.sum_range_succ,add_mul,ih,pow_succ]; ring
  have cmp (j : Nat) : (layer n (t+s+j) : ℚ) ≤ (layer n t*r^s) * r^j := by
    simpa [Nat.add_assoc,pow_add,mul_assoc,r] using decay n t (s+j)
  have le := Finset.sum_le_sum (s := Finset.range m) (fun j _ => cmp j)
  rw [←Finset.mul_sum] at le
  rw [le_div_iff₀ (by linarith : 0 < 1-r)]
  have le' := mul_le_mul_of_nonneg_right le (by linarith : 0 ≤ 1-r)
  rw [mul_assoc,geo] at le'
  exact le'.trans (by nlinarith [show 0 ≤ (layer n t:ℚ)*r^s*r^m by positivity])

end LayerDecay
