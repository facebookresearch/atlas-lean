/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Sharp finite bias under a single random omission

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and oracle sampling, pp. 24–25. Vadhan studies finite oracle
averages and the effect of unread positions. The count-only omission experiment, feasibility
contrast and its minimax bias are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.OneOmissionMinimaxBias
open Finset

/-- **Expected count-based payment after one omission.** There are $N>0$ binary
items and $k$ are marked. One uniformly chosen item is left unread. The payment table is
indexed by the count among the other items; only indices below $N$ matter.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and oracle sampling, pp. 24–25. Vadhan considers estimation by
probing a bounded finite oracle. This single-omission count experiment is defined here. -/
noncomputable def reading (N : ℕ) (a : ℕ → ℝ) (k : ℕ) :=
  (((N:ℝ)-k)*a k+k*a (k-1))/N

/-- **Best uniformly bounded bias for a missing ticket.** For a positive population
size and any real target depending on its marked count, let $D$ be its alternating binomial
contrast divided by $2^N$. An unbiased payment exists exactly when $D=0$. A payment attaining
signed error $(-1)^k D$ at every count always exists, and no payment has worst absolute bias
less than $|D|$. The payments are unrestricted real numbers; this is not a variance optimum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and oracle sampling, pp. 24–25. Vadhan discusses unread
positions in oracle sampling. The exact range of the count channel and its minimax bias are
proved here. -/
theorem minimax (N : ℕ) (pos : 0 < N) (f : ℕ → ℝ) :
    let s := fun k : ℕ ↦ (-1:ℝ)^k; let w := fun k ↦ (N.choose k:ℝ)
    let C := fun t : ℕ → ℝ ↦ ∑ k ∈ range (N+1),s k*w k*t k
    let D := C f/(2:ℝ)^N
    (∃ a,∀ k≤N,f k-reading N a k=s k*D) ∧
      ((∃ a,∀ k≤N,reading N a k=f k) ↔ D=0) ∧
      ∀ a e,(∀ k≤N,|f k-reading N a k|≤e) → |D|≤e := by
  intro s w C D; have np : (N:ℝ)≠0 := by exact_mod_cast pos.ne'
  have tw : (2:ℝ)^N≠0 := by positivity
  have mass : (∑ k ∈ range (N+1),w k)=(2:ℝ)^N := by
    dsimp [w]; exact_mod_cast Nat.sum_range_choose N
  have ann a : C (reading N a)=0 := by
    let L := fun k ↦ s k*w k*((N:ℝ)-k)*a k
    let R := fun k ↦ s k*w k*(k:ℝ)*a (k-1)
    have cell k : s k*w k*reading N a k=(L k+R k)/N := by dsimp [reading,L,R]; ring
    dsimp only [C]; simp_rw [cell,← sum_div,sum_add_distrib]; apply div_eq_zero_iff.mpr; left
    rw [sum_range_succ L,sum_range_succ' R]; have lz : L N=0 := by simp [L]
    have rz : R 0=0 := by simp [R];
    have cancel k (hk : k ∈ range N) : R (k+1)= -L k := by
      have hn := (mem_range.mp hk).le; have ch := Nat.choose_succ_right_eq N k
      have rel : w (k+1)*((k:ℝ)+1)=w k*((N:ℝ)-k) := by
        dsimp [w]; exact_mod_cast (show _ from ch)
      dsimp only [L,R,s]; rw [pow_succ,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
      linear_combination -((-1:ℝ)^k)*a k*rel
    rw [lz,rz,add_zero,add_zero,sum_congr rfl cancel,sum_neg_distrib,add_neg_cancel]
  have realize (t : ℕ → ℝ) (zero : C t=0) : ∃ a,∀ k≤N,reading N a k=t k := by
    let a : ℕ → ℝ := fun k ↦ Nat.rec (t 0)
      (fun j z ↦ ((N:ℝ)*t (j+1)-(j+1:ℕ)*z)/((N:ℝ)-(j+1:ℕ))) k
    have fit k (hk : k<N) : reading N a k=t k := by
      cases k with
      | zero => dsimp [reading,a]; field_simp [np]; ring
      | succ k =>
        have lt : ((k+1:ℕ):ℝ)<N := by exact_mod_cast hk
        change (((N:ℝ)-(k+1:ℕ))*(((N:ℝ)*t (k+1)-(k+1:ℕ)*a k)/((N:ℝ)-(k+1:ℕ)))+(k+1:ℕ)*a k)/N=_
        field_simp [np,sub_ne_zero.mpr lt.ne.symm]; ring
    refine ⟨a,fun k hk ↦ ?_⟩; rcases lt_or_eq_of_le hk with h|rfl; · exact fit k h
    have e := ann a; dsimp only [C] at e zero; rw [sum_range_succ] at e zero
    have eq := sum_congr (s₁ := range k) rfl
      (fun j hj ↦ congrArg (s j*w j * ·) (fit j (mem_range.mp hj)))
    rw [eq] at e; have wn : w k=1 := by simp [w]
    rw [wn,mul_one] at e zero
    have h : s k*reading k a k=s k*t k := by linarith only [e,zero]
    exact mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1:ℝ)≠0)) h
  let g := fun k ↦ f k-s k*D
  have sq k : s k*s k=1 := by dsimp [s]; rw [← mul_pow]; norm_num
  have orth : C g=0 := by
    have cell k : s k*w k*g k=s k*w k*f k-w k*D := by dsimp [g]; linear_combination -(w k*D)*(sq k)
    dsimp only [C]; simp_rw [cell,sum_sub_distrib,← sum_mul,mass]; change C f-(2:ℝ)^N*D=0
    dsimp [D]; field_simp [tw]; ring
  obtain ⟨a,fit⟩ := realize g orth
  refine ⟨⟨a,fun k hk ↦ by rw [fit _ hk]; dsimp [g]; ring⟩,?_,?_⟩
  · constructor
    · rintro ⟨b,h⟩; have z := ann b; dsimp only [C] at z
      have same k (hk : k ∈ range (N+1)) := h k (Nat.le_of_lt_succ (mem_range.mp hk))
      rw [sum_congr rfl (fun k hk ↦ congrArg (s k*w k * ·) (same k hk))] at z
      exact div_eq_zero_iff.mpr (Or.inl z)
    · intro z; exact ⟨a,fun k hk ↦ by rw [fit _ hk]; simp [g,z]⟩
  · intro b e bound
    have diff : C f=∑ k ∈ range (N+1),s k*w k*(f k-reading N b k) := by
      simp_rw [mul_sub,sum_sub_distrib]; change _=C f-C (reading N b); rw [ann,sub_zero]
    have le := abs_sum_le_sum_abs (fun k ↦ s k*w k*(f k-reading N b k)) (range (N+1))
    have term k (hk : k ∈ range (N+1)) : |s k*w k*(f k-reading N b k)|≤w k*e := by
      have hw : 0≤w k := by dsimp [w]; positivity
      simp only [abs_mul,s,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (bound k (by have := mem_range.mp hk; omega)) hw
    dsimp only [D]; rw [abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^N)]
    apply (div_le_iff₀ (by positivity)).mpr; rw [diff]
    exact le.trans ((sum_le_sum term).trans_eq (by rw [← sum_mul,mass,mul_comm]))

end MathlibExt.Probability.OneOmissionMinimaxBias
