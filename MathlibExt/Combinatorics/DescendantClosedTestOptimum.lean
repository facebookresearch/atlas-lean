/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Descendant-closed distinguishing events

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.1, Definition 7.1, p. 214; §6.1.1, Definition 6.2, p. 169. Vadhan defines advantage for
restricted tests. The rooted-tree restriction and its optimization are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.DescendantClosedTestOptimum

/-- **Finite tree of signed masses.** A branching node carries the difference of
two masses at that point; either subtree may be empty. A descendant-closed Boolean event
that accepts a node must accept its whole subtree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.1, Definition 7.1, p. 214; §6.1.1, Definition 6.2, p. 169. Vadhan defines a test by its
acceptance probabilities. This tree restricts the permitted events by ancestry. -/
inductive Tree where
  | nil
  | branch (w : ℝ) (l r : Tree)

/-- **Total and optimal signed subtree value.** The first component is the full
mass difference. The second is the best signed discrepancy among descendant-closed tests,
including the empty test. Neither input table has to be normalized for the recursion.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.1, Definition 7.1, p. 214; §6.1.1, Definition 6.2, p. 169. The source defines distinguishing
advantage for a restricted test class. This particular class and its optimum are specified here.
-/
noncomputable def values : Tree → ℝ × ℝ
  | .nil => (0,0)
  | .branch w l r => let x := values l; let y := values r
    (w+x.1+y.1,max (w+x.1+y.1) (x.2+y.2))

/-- **Monotone-score feasibility.** For a finite tree and inherited acceptance
floor $a$, every node chooses a probability from its floor to one. Each child inherits
the probability at its parent. The reported real is the signed mass-weighted score.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.1, Definition 7.1, p. 214; §6.1.1, Definition 6.2, p. 169. Vadhan distinguishes
deterministic and randomized tests. The monotone probability constraint on this tree is specified
here. -/
inductive Feasible : ℝ → Tree → ℝ → Prop where
  | nil (a) : Feasible a .nil 0
  | branch {a b w l r s t} : a ≤ b → b ≤ 1 → Feasible b l s → Feasible b r t →
      Feasible a (.branch w l r) (b*w+s+t)

/-- **Boolean descendant-closed score.** At a node an event either takes the entire
subtree or leaves that node out and chooses independently in its children.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.1, Definition 7.1, p. 214; §6.1.1, Definition 6.2, p. 169. The source restricts tests by
computational resources. This combinatorial test restriction is studied here. -/
inductive BooleanScore : Tree → ℝ → Prop where
  | nil : BooleanScore .nil 0
  | take (w l r) : BooleanScore (.branch w l r) (values (.branch w l r)).1
  | skip {w l r s t} : BooleanScore l s → BooleanScore r t → BooleanScore (.branch w l r) (s+t)

/-- **No Boolean descendant-closed score exceeds the recursion optimum.** Every score
obtained by taking whole subtrees, or skipping a node and choosing in its children, is at most
the second component of `values`.

Source: proved here. -/
theorem booleanScore_le {T : Tree} {s : ℝ} (h : BooleanScore T s) : s ≤ (values T).2 := by
  induction h with
  | nil => exact le_rfl
  | take w l r => exact le_max_left _ _
  | skip _ _ hl hr => exact (add_le_add hl hr).trans (le_max_right _ _)

/-- **Sign condition on whole subtrees.** Every rooted subtree must have total
mass at most zero, including the complete tree; the empty tree satisfies the condition.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.1, Definition 7.1, p. 214; §6.1.1, Definition 6.2, p. 169. This condition is used for the
restricted distinguishing tests considered here. -/
def nonpos : Tree → Prop
  | .nil => True
  | .branch w l r => (values (.branch w l r)).1 ≤ 0 ∧ nonpos l ∧ nonpos r

/-- **Randomized monotone acceptance gives no additional signed advantage.** At floor zero the
recurrence optimum is attained by a Boolean descendant-closed event, no Boolean
descendant-closed score exceeds it, and no feasible randomized score is larger. More generally
at floor $a\in[0,1]$ the upper bound is $a$ times total plus $(1-a)$ times the Boolean optimum.
The optimum is zero exactly when every rooted subtree has nonpositive total: otherwise one
whole subtree already has positive discrepancy. This is signed advantage, not its absolute
value.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.1, Definition 7.1, p. 214; §6.1.1, Definition 6.2, p. 169. Vadhan defines advantage through
acceptance gaps. The attainment, randomized bound and zero criterion for this class are proved
here. -/
theorem optimum (T : Tree) : BooleanScore T (values T).2 ∧ Feasible 0 T (values T).2 ∧
    (∀ a s,0 ≤ a → a ≤ 1 → Feasible a T s → s ≤ a*(values T).1+(1-a)*(values T).2) ∧
    ((values T).2=0 ↔ nonpos T) ∧ (∀ s, BooleanScore T s → s ≤ (values T).2) := by
  suffices H : BooleanScore T (values T).2 ∧ Feasible 0 T (values T).2 ∧
      (∀ a s,0 ≤ a → a ≤ 1 → Feasible a T s → s ≤ a*(values T).1+(1-a)*(values T).2) ∧
      ((values T).2=0 ↔ nonpos T) from
    ⟨H.1, H.2.1, H.2.2.1, H.2.2.2, fun _ h => booleanScore_le h⟩
  have full (U : Tree) (a : ℝ) (ha : a≤1) : Feasible a U (values U).1 := by
    induction U generalizing a with
    | nil => exact .nil _
    | branch w l r il ir =>
      simpa [values] using Feasible.branch ha le_rfl (il 1 le_rfl) (ir 1 le_rfl) (w := w)
  have pos (U : Tree) : 0 ≤ (values U).2 := by
    induction U with
    | nil => rfl
    | branch w l r il ir => exact (add_nonneg il ir).trans (le_max_right ..)
  induction T with
  | nil => refine ⟨.nil,.nil _,?_,by simp [values,nonpos]⟩; intro a s _ _ h; cases h; simp [values]
  | branch w l r il ir =>
    let v := w+(values l).1+(values r).1; let z := (values l).2+(values r).2
    have achieves : BooleanScore (.branch w l r) (max v z) ∧
        Feasible 0 (.branch w l r) (max v z) := by
      rcases le_total v z with h|h
      · rw [max_eq_right h]; refine ⟨.skip il.1 ir.1,?_⟩
        simpa [z] using Feasible.branch (w := w) (le_refl 0) (by norm_num) il.2.1 ir.2.1
      · rw [max_eq_left h]; exact ⟨.take ..,full _ _ (by norm_num)⟩
    refine ⟨achieves.1,achieves.2,?_,?_⟩
    · intro a s lo hi h; cases h with
      | @branch _ b _ _ _ s t ab bh left right =>
        have ls := il.2.2.1 b s (lo.trans ab) bh left
        have rs := ir.2.2.1 b t (lo.trans ab) bh right
        change _ ≤ a*v+(1-a)*max v z
        have h₁ := mul_le_mul_of_nonneg_left (le_max_left v z) (sub_nonneg.mpr ab)
        have h₂ := mul_le_mul_of_nonneg_left (le_max_right v z) (sub_nonneg.mpr bh)
        dsimp [v,z] at *; nlinarith
    · change max v z=0 ↔ v ≤ 0 ∧ nonpos l ∧ nonpos r
      have zl := pos l; have zr := pos r
      constructor
      · intro e; have hv := le_max_left v z; have hz := le_max_right v z; rw [e] at hv hz
        exact ⟨hv,il.2.2.2.mp (by dsimp [z] at hz; linarith),
          ir.2.2.2.mp (by dsimp [z] at hz; linarith)⟩
      · rintro ⟨hv,hl,hr⟩; dsimp [z]; rw [il.2.2.2.mpr hl,ir.2.2.2.mpr hr,add_zero,max_eq_right hv]

end MathlibExt.Combinatorics.DescendantClosedTestOptimum
