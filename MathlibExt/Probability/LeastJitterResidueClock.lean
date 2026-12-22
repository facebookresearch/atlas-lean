/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# A clock with uniform binary and ternary phases

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan represents walks by their transition laws. The
simultaneous residue constraints and the minimum-jitter finite clock are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.LeastJitterResidueClock
open Finset

/-- **Extremal five-tick mass table for an integer observation clock.** Time is
measured relative to a nominal tick. A mean displacement $d$ in the centered unit
cell moves probability between the two signs of each nonzero magnitude. Both binary
and ternary residues are separately uniform; joint uniformity modulo six is not assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan evolves walks by successive transitions. This
residue-balanced timing law is defined here. -/
noncomputable def law (d : ℝ) (i : ℤ) :=
  if i= -2 then 1/12-d/6 else if i= -1 then 1/4-d/6 else if i=0 then 1/3 else
    if i=1 then 1/4+d/6 else if i=2 then 1/12+d/6 else 0

/-- **The exact least second moment of a binary-and-ternary phase clock is seven sixths.**
Fix a finite allowed set of offsets containing minus two through two. Use nonnegative
probabilities, a prescribed mean within half a tick of zero, equal total mass in each
binary residue and in each ternary residue. The minimum second moment is $7/6$ (so
subtract the squared mean for the minimum variance). Equality forces the five named
masses on the entire allowed set. In particular, allowing more remote offsets cannot
improve the optimum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan discusses transitions of finite walks. The
simultaneous residue balance and least-jitter integer clock are proved here. -/
theorem minimum (K : Finset ℤ) (d : ℝ) (phase : -1 / 2 ≤ d ∧ d ≤ 1 / 2)
    (room : ({-2,-1,0,1,2} : Finset ℤ) ⊆ K) :
    let mass := fun (p : ℤ → ℝ) (f : ℤ → ℝ) ↦ ∑ i∈K,p i*f i
    let ok := fun p ↦ (∀ i∈K,0≤p i) ∧ mass p (fun _ ↦ 1)=1 ∧ mass p (fun i ↦ i)=d ∧
      mass p (fun i ↦ if i%2=1 then 1 else 0)=1/2 ∧
      mass p (fun i ↦ if i%3=1 then 1 else 0)=1/3 ∧ mass p (fun i ↦ if i%3=2 then 1 else 0)=1/3
    let second := fun p ↦ mass p (fun i ↦ (i:ℝ)^2)
    ok (law d) ∧ second (law d)=7/6 ∧ ∀ p,ok p → 7/6≤second p ∧
      (second p=7/6 ↔ ∀ i∈K,p i=law d i) := by
  classical
  intro mass ok second
  let T : Finset ℤ := {-2,-1,0,1,2}
  have five p (z : ∀ i∈K,i∉T → p i=0) (f : ℤ → ℝ) : mass p f=
      p (-2)*f (-2)+p (-1)*f (-1)+p 0*f 0+p 1*f 1+p 2*f 2 := by
    have red : mass p f=∑ i∈T,p i*f i :=
      (sum_subset room (fun i hi no ↦ by rw [z i hi no,zero_mul])).symm
    rw [red]; dsimp [T]; norm_num [sum_insert]; ring
  have outside i (h : i∉T) : law d i=0 := by simp [T] at h; simp [law,h]
  have reg := five (law d) (fun i _ h ↦ outside i h)
  have admissible : ok (law d) := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i _; dsimp [law]; split_ifs <;> linarith [phase.1,phase.2]
    all_goals rw [reg]; norm_num [law]
    all_goals ring
  have exactVal : second (law d)=7/6 := by dsimp only [second]; rw [reg]; norm_num [law]; ring
  refine ⟨admissible,exactVal,?_⟩; rintro p ⟨nn,total,mean,odd,one,two⟩
  let excess := fun (i : ℤ) ↦ (i:ℝ)^2+3*(if i%2=1 then 1 else 0)-
    4*((if i%3=1 then 1 else 0)+(if i%3=2 then 1 else 0))
  have off i (hi : i∉T) : 0<excess i := by
    simp [T] at hi
    have far : (3:ℝ) ≤ i ∨ (i:ℝ) ≤ -3 := by exact_mod_cast (show 3 ≤ i ∨ i ≤ -3 by omega)
    have sq : 9≤(i:ℝ)^2 := by
      rcases far with h|h
      · nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤3) h]
      · have neg : (3:ℝ)≤ -(i:ℝ) := by linarith
        nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤3) neg]
    dsimp only [excess]; split_ifs <;> linarith only [sq]
  have non i : 0≤excess i := by
    by_cases h : i∈T
    · simp only [T,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> norm_num [excess]
    · exact (off i h).le
  have cost : mass p excess=second p-7/6 := by
    dsimp only [mass,excess,second] at *; simp only [mul_sub,mul_add] ;
    simp_rw [show ∀ x y : ℝ,x*(3*y)=3*(x*y) by intros; ring,
      show ∀ x y : ℝ,x*(4*y)=4*(x*y) by intros; ring]
    simp only [sum_sub_distrib,sum_add_distrib,←mul_sum]; linarith only [odd,one,two]
  have positive i (hi : i∈K) := mul_nonneg (nn i hi) (non i)
  have bound : 0≤mass p excess := sum_nonneg positive
  refine ⟨by linarith only [bound,cost],⟨?_,?_⟩⟩
  · intro eq; have all : ∀ i∈K,p i*excess i=0 := (sum_eq_zero_iff_of_nonneg positive).mp
      (by change mass p excess=0; linarith)
    have out i (hi : i∈K) (no : i∉T) := (mul_eq_zero.mp (all i hi)).resolve_right (off i no).ne'
    rw [five p out] at total mean odd one two; norm_num at total mean odd one two
    intro i hi; by_cases h : i∈T
    · simp only [T,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> norm_num [law] <;> linarith
    · rw [out i hi h,outside i h]
  · intro h; rw [←exactVal]; apply sum_congr rfl; intro i hi; rw [h i hi]

end MathlibExt.Probability.LeastJitterResidueClock
