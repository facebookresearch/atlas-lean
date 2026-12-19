/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Exact work on each generation of a floor-halving tree -/

@[expose] public section
namespace HalvingTree

/-- **Work of two half-size recursive calls with a linear toll.**
Each call on at most ten items costs one. Above the cutoff a node costs its input size and
makes two calls, both on the floor of half the size. Zero is included in the base cases.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 2(f), pp. 31–32,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This instantiates the exercise's
recurrence with floor division. -/
def work (n : Nat) : Nat := if n ≤ 10 then 1 else 2*work (n/2)+n
termination_by n

private theorem add_level (n j : Nat) : (n/2)/(2^j) = n/(2^(j+1)) := by
  rw [Nat.div_div_eq_div_mul,pow_succ'];

/-- **Exact cost through the first base generation.**
Suppose the nodes at depth $h$ are base cases and every earlier depth is above ten. There
are $2^h$ leaves, each costing one. At level $j<h$ there are $2^j$ calls on inputs of
size $\lfloor n / 2 ^ j\rfloor$. Thus that level contributes $n-(n\bmod 2^j)$, not necessarily
$n$. This formula includes input sizes at or below ten by taking depth zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 2(f), pp. 31–32,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise asks for the asymptotic
growth. The exact integer level formula is proved here. -/
theorem exact_cost (n h : Nat) (base : n / 2 ^ h ≤ 10) (prior : ∀ j < h, 10 < n / 2 ^ j) :
    work n = 2^h + ∑ j ∈ Finset.range h, (n - n%2^j) := by
  have levels (d m : Nat) (b : m/2^d ≤ 10) (p : ∀ j < d, 10 < m/2^j) :
      work m = 2^d + ∑ j ∈ Finset.range d, 2^j*(m/2^j) := by
    induction d generalizing m with
    | zero => simp [work,show m ≤ 10 by simpa using b]
    | succ d ih =>
      have big : 10 < m := by simpa using p 0 (by omega)
      have lower := ih (m/2) (by rwa [add_level]) (by
        intro j hj; rw [add_level]; exact p _ (by omega))
      rw [work,ite_eq_right (by omega),lower,pow_succ',Nat.mul_add]
      rw [Finset.sum_range_succ',Finset.mul_sum]; simp only [pow_zero,Nat.div_one,Nat.one_mul]
      have term (i : Nat) : 2*(2^i*((m/2)/2^i)) = 2^(i+1)*(m/2^(i+1)) := by
        rw [add_level,pow_succ',Nat.mul_assoc]
      simp only [term]; omega
  rw [levels h n base prior]; congr 1; apply Finset.sum_congr rfl; intro j _
  have e := Nat.mod_add_div n (2^j); omega

/-- **Uniform cost bounds in terms of the actual number of non-base levels.**
If depth $h$ is the first base generation, work is at most $hn+2^h$. It is at least
$hn+2^h-(2^h-1)$: across all internal generations the aggregate rounding loss is at most
$2^h-1$. These additive estimates need no divisibility assumption on $n$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 2(f), pp. 31–32,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These bounds quantify the effect of
flooring the recursive input sizes. -/
theorem bounds (n h : Nat) (base : n / 2 ^ h ≤ 10) (prior : ∀ j < h, 10 < n / 2 ^ j) :
    h*n+2^h-(2^h-1) ≤ work n ∧ work n ≤ h*n+2^h := by
  rw [exact_cost n h base prior]
  have b (k : Nat) : k*n ≤ (∑ j ∈ Finset.range k, (n-n%2^j)) + (2^k-1) ∧
      (∑ j ∈ Finset.range k, (n-n%2^j)) ≤ k*n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,Nat.succ_mul,pow_succ]
      have lt := Nat.mod_lt n (show 0 < 2^k by positivity); omega
  have := b h; have pos : 0 < 2^h := by positivity
  omega

/-- **The floor-halving recurrence grows on the order of $n\log n$.**
For $n≥256$, its work is between one half and twice $n\lfloor\log_2 n\rfloor$. These
bounds include the unit-cost leaves and use the exercise's base cutoff ten, not a power
of two. No restriction to power-of-two input sizes is needed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 2(f), pp. 31–32,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These explicit constants solve the
asymptotic question for the floor convention. -/
theorem growth (n : Nat) (hn : 256 ≤ n) :
    n*Nat.log 2 n ≤ 2*work n ∧ work n ≤ 2*n*Nat.log 2 n := by
  let L := Nat.log 2 n
  have low : 2^L ≤ n := Nat.pow_log_le_self _ (by omega)
  have high : n < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) n
  have L8 : 8 ≤ L := by
    by_contra! h; have z := Nat.pow_le_pow_right (by decide : 0 < 2) (show L+1 ≤ 8 by omega)
    norm_num at z; omega
  have existsBase : ∃ h, n / 2^h ≤ 10 := ⟨L+1,by rw [Nat.div_eq_of_lt high]; decide⟩
  let h := Nat.find existsBase
  have hb : n / 2^h ≤ 10 := Nat.find_spec existsBase
  have hp (j) (hj : j < h) : 10 < n / 2^j := Nat.lt_of_not_ge (Nat.find_min existsBase hj)
  have above : h ≤ L := Nat.find_min' existsBase (by
    apply Nat.le_of_lt_succ; rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rw [pow_succ] at high; omega)
  have below : L ≤ h+4 := by
    have q := (Nat.div_lt_iff_lt_mul (show 0 < 2^h by positivity)).1 (show n/2^h < 11 by omega)
    by_contra! no; have z := Nat.pow_le_pow_right (by decide : 0 < 2) (show h+4 ≤ L by omega)
    rw [pow_add] at z; norm_num at z; omega
  obtain ⟨small,big⟩ := bounds n h hb hp
  have ph := Nat.pow_le_pow_right (by decide : 0 < 2) above
  have hn' : 0 < 2^h := by positivity
  have bot : h*n ≤ work n := by omega
  have m := Nat.mul_le_mul_right n (show L ≤ 2*h by omega)
  have u := Nat.mul_le_mul_right n above
  change n*L ≤ _ ∧ _ ≤ 2*n*L
  constructor <;> nlinarith [Nat.mul_le_mul_right n (show 1 ≤ L by omega)]

end HalvingTree
