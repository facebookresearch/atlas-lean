/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Disclosure of a refining signal before a prover reply -/

@[expose] public section
namespace ReplySignal
open Finset

/-- **A deterministic reply earns the score assigned to its bit in the corresponding row.**
Scores are natural ticket masses, not normalized conditional probabilities. The two
entries give the acceptance scores for replying false and true to the same signal.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.2, Example 8.4 and Remark 8.6, pp. 149–150,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines optimal prover
behavior. Proved here. -/
def pay (r : Nat × Nat) (b : Bool) := if b then r.2 else r.1

/-- **The gain from the refining bit vanishes exactly when every signal has a common best reply.**
For finitely many coarse signals, each has two rows of nonnegative integer scores, one per
value of a refining bit. A coarse policy cannot distinguish those two rows; a fine policy
can. Each nonnegative score difference denotes $\max\{x-y,0\}$. The difference of the two
optimal scores is the sum, over signals, of the smaller loss from always giving one reply
there. Ties are allowed, including rows of zero mass.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.2, Example 8.4 and Remark 8.6, pp. 149–150,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines optimal prover
behavior. Proved here. -/
theorem refinement {I : Type*} [Fintype I] (a b : I → Nat × Nat) :
    let coarse := ∑ i, max ((a i).1+(b i).1) ((a i).2+(b i).2)
    let fine := ∑ i, (max (a i).1 (a i).2+max (b i).1 (b i).2)
    (IsGreatest {s | ∃ f : I → Bool, s=∑ i, (pay (a i) (f i)+pay (b i) (f i))} coarse) ∧
    (IsGreatest {s | ∃ f g : I → Bool, s=∑ i, (pay (a i) (f i)+pay (b i) (g i))} fine) ∧
    fine=coarse+∑ i, min (((a i).1-(a i).2)+((b i).1-(b i).2))
      (((a i).2-(a i).1)+((b i).2-(b i).1)) ∧
    (fine=coarse ↔ ∀ i, ∃ r, pay (a i) r=max (a i).1 (a i).2 ∧
      pay (b i) r=max (b i).1 (b i).2) := by
  intro coarse fine
  let choose (r : Nat × Nat) := decide (r.1<r.2)
  have best (r : Nat × Nat) : pay r (choose r)=max r.1 r.2 := by simp [pay,choose]; split <;> omega
  have bound (r : Nat × Nat) (x : Bool) : pay r x≤max r.1 r.2 := by cases x <;> simp [pay]
  let delta (r s : Nat × Nat) := min ((r.1-r.2)+(s.1-s.2)) ((r.2-r.1)+(s.2-s.1))
  have localLaw (r s : Nat × Nat) : max r.1 r.2+max s.1 s.2=
      max (r.1+s.1) (r.2+s.2)+delta r s := by dsimp [delta]; omega
  have common (r s : Nat × Nat) : delta r s=0 ↔ ∃ x, pay r x=max r.1 r.2 ∧ pay s x=max s.1 s.2 := by
    simp [delta,Bool.exists_bool,pay]; omega
  have law : fine=coarse+∑ i, delta (a i) (b i) := by
    dsimp [fine,coarse]; rw [←sum_add_distrib]; apply sum_congr rfl; intro i _; exact localLaw ..
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,law,?_⟩
  · refine ⟨fun i => choose ((a i).1+(b i).1,(a i).2+(b i).2),?_⟩
    apply sum_congr rfl; intro i _; simp [pay,choose]; split <;> omega
  · rintro _ ⟨f,rfl⟩; apply sum_le_sum; intro i _; cases f i <;> simp [pay]
  · exact ⟨fun i => choose (a i),fun i => choose (b i),by simp [fine,best]⟩
  · rintro _ ⟨f,g,rfl⟩; exact sum_le_sum (fun i _ => Nat.add_le_add (bound _ _) (bound _ _))
  · rw [law]; simp only [Nat.add_eq_left,Finset.sum_eq_zero_iff,mem_univ,true_implies,common]

end ReplySignal
