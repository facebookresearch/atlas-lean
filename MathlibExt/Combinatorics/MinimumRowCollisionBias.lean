/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Bias of the minimum of independent hash rows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21 and static dictionaries, pp. 64, 66–67; §3.6, Problem 3.6, pp.
75–76. Vadhan discusses static hash collisions and asks about frequency sketches. The
minimum-counter statistic and its exact bias are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.MinimumRowCollisionBias
open Finset
variable {I : Type*} [Fintype I]

/-- **Mean of a bounded minimum counter excess.** Fix a queried key in a finite
hash family. A seed $i$ has weight $p_i$ and gives a nonnegative integer excess $v_i$ above the
true count. Starting with a bound $b$, the recursion takes $n$ rows and keeps their smallest
excess: `bias p v (n+1) b` is $\sum_i p_i$ times `bias p v n (min b (v i))`. When $p$ is
nonnegative and sums to one, this is the mean of the smallest capped excess over $n$ independent
row counters; for other $p$ it is the same recursion with no probabilistic meaning. At zero rows
the value is the initial bound, not an unbounded empty minimum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21 and static dictionaries, pp. 64, 66–67; §3.6, Problem 3.6, pp.
75–76. Vadhan discusses static dictionary collisions and frequency sketches. This minimum-counter
model is specified here. -/
noncomputable def bias (p : I → ℝ) (v : I → ℕ) : ℕ → ℕ → ℝ
  | 0,b => b
  | n+1,b => ∑ i,p i*bias p v n (min b (v i))

/-- **Tail powers and exact value of another independent row.** Given a finite
normalized nonnegative row law, the expected capped excess after $n$ draws is the sum
of the $n$th powers of single-row survival probabilities at thresholds one through the
cap. A further independent draw saves the sum of those powers times their failure
probabilities. Once at least one row has been read, this saving vanishes exactly when
all positive-mass rows have identical capped excess.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21 and static dictionaries, pp. 64, 66–67; §3.6, Problem 3.6, pp.
75–76. Vadhan discusses finite hash functions and asks about stream frequency counters. This
minimum-row bias and its equality condition are proved here. -/
theorem gain (p : I → ℝ) (v : I → ℕ) (nn : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1) (b n : ℕ) :
    let s := fun k ↦ ∑ i,if k<v i then p i else 0
    bias p v n b=(∑ k ∈ range b,(s k)^n) ∧
      bias p v n b-bias p v (n+1) b=(∑ k ∈ range b,(s k)^n*(1-s k)) ∧
      (0<n → (bias p v n b=bias p v (n+1) b ↔ ∀ i j,0<p i → 0<p j → min b (v i)=min b (v j))) := by
  classical
  intro s
  have formula t m : bias p v m t=∑ k ∈ range t,(s k)^m := by
    induction m generalizing t with
    | zero => simp [bias]
    | succ m ih =>
      simp only [bias,ih]
      have cut i : (∑ k ∈ range (min t (v i)),(s k)^m)=
          ∑ k ∈ range t,if k<v i then (s k)^m else 0 := by
        rw [← sum_filter]; congr 1; ext k; simp [lt_min_iff]
      simp_rw [cut,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro k _
      simp_rw [mul_ite,mul_zero,← sum_filter,← sum_mul]; dsimp only [s]
      rw [pow_succ]; simp only [sum_filter]; ring
  have cmp k : 0 ≤ s k ∧ s k ≤ 1 := by
    constructor
    · exact sum_nonneg (fun i _ ↦ by split_ifs <;> simp [nn])
    · rw [← norm]; apply sum_le_sum; intro i _; split_ifs <;> simp [nn]
  have dif : bias p v n b-bias p v (n+1) b=∑ k ∈ range b,(s k)^n*(1-s k) := by
    rw [formula,formula,← sum_sub_distrib]; apply sum_congr rfl; intro k _; rw [pow_succ]; ring
  have nz i j k (pi : 0<p i) (pj : 0<p j) (lo : v i≤k) (hi : k<v j) : 0<s k ∧ s k<1 := by
    have l := single_le_sum (f := fun a ↦ if k<v a then p a else 0) (s := univ)
      (fun a _ ↦ by split_ifs <;> simp [nn]) (mem_univ j)
    have g := sum_lt_sum (s := univ) (f := fun a ↦ if k<v a then p a else 0) (g := p)
      (fun a _ ↦ by split_ifs <;> simp [nn]) ⟨i,mem_univ _,by simp [not_lt.mpr lo,pi]⟩
    exact ⟨(by simpa [hi] using pj.trans_le (show p j ≤ s k from by simpa [hi] using l)),norm ▸ g⟩
  refine ⟨formula ..,dif,?_⟩; intro pos; constructor
  · intro eq; rw [eq,sub_self] at dif
    have z k (hk : k<b) := (sum_eq_zero_iff_of_nonneg (s := range b) (fun a _ ↦ mul_nonneg
      (pow_nonneg (cmp a).1 n) (sub_nonneg.mpr (cmp a).2))).mp dif.symm k (mem_range.mpr hk)
    have no i j (pi : 0<p i) (pj : 0<p j) : ¬min b (v i)<min b (v j) := by
      intro h; let k := min b (v i); have hb : k<b := lt_of_lt_of_le h (min_le_left ..)
      have vi : v i≤k := by dsimp [k]; omega
      have r := nz i j k pi pj vi (lt_of_lt_of_le h (min_le_right ..))
      exact (mul_pos (pow_pos r.1 _) (sub_pos.mpr r.2)).ne' (z k hb)
    intro i j pi pj; exact le_antisymm (le_of_not_gt (no j i pj pi)) (le_of_not_gt (no i j pi pj))
  · intro same; have term k (hk : k ∈ range b) : (s k)^n*(1-s k)=0 := by
      by_cases ex : ∃ i,0<p i ∧ k<v i
      · obtain ⟨i,pi,gt⟩ := ex; have one : s k=1 := by
          rw [← norm]; apply sum_congr rfl; intro j _; by_cases pz : p j=0; · simp [pz]
          have eq := same i j pi (lt_of_le_of_ne (nn j) (Ne.symm pz)); have hb := mem_range.mp hk
          have h : k<v j := by omega
          simp [h]
        simp [one]
      · have zero : s k=0 := by
          apply sum_eq_zero; intro i _; split_ifs with h
          · exact le_antisymm (le_of_not_gt (fun g ↦ ex ⟨i,g,h⟩)) (nn i)
          · rfl
        simp [zero,zero_pow pos.ne']
    rw [sum_eq_zero term] at dif; linarith

end MathlibExt.Combinatorics.MinimumRowCollisionBias
