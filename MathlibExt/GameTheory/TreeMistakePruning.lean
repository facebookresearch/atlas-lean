/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Exact mistake costs on binary continuation trees -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TreeMistakePruning

/-- **Binary continuation tree.** The leaves end prediction; at a branch the next observed
outcome is zero on the left or one on the right. Each edge costs the predictor its probability
of predicting the other bit. A history is public and the next bit is not chosen after seeing
a private realized prediction. The tree need not be balanced or full at a common horizon.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §18.1, equations (18.1)–(18.2), p. 313, compare
the two binary mistake continuations. This finite possibility tree is defined here. -/
inductive Tree where
  | leaf
  | branch (l r : Tree)

/-- **Adaptive prediction plan.** At each branch a probability in $[0,1]$ is placed on
predicting one, with a separate plan for each observed outcome. The plan specifies only
prediction probabilities, so its cost on a fixed outcome path is the sum of its one-round
mistake probabilities, not the realized count in one random run.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §18.1, p. 313, uses randomized binary prediction.
The tree plan notation is defined here. -/
inductive Plan : Tree → Type where
  | leaf : Plan .leaf
  | branch {l r} (p : ℝ) (valid : p ∈ Set.Icc (0 : ℝ) 1) : Plan l → Plan r → Plan (.branch l r)

/-- **Worst expected mistakes on a path.** Starting with the root plan, sum one-round
expected errors on each allowed path and take the largest such sum. The stopping leaf has
zero further cost. In particular a zero branch adds $p$ and a one branch adds $1-p$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, equations (18.1)–(18.2), p. 313, bound the two
outcome costs. This finite worst-path objective is defined here. -/
def worst {T : Tree} : Plan T → ℝ
  | .leaf => 0
  | .branch p _ l r => max (p + worst l) (1 - p + worst r)

/-- **Minimax continuation value.** If child values are $A,B$, the branch value is the
largest of $A$, $B$ and $(1+A+B)/2$. Thus a sufficiently expensive continuation can set
the value alone even when the other branch is available. This recurrence concerns arbitrary
finite trees of possible outcomes, not an adversary constrained only by a number of experts.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §18.1, equations (18.1)–(18.2), p. 313, give
two continuation inequalities. The exact value recurrence is defined here. -/
def value : Tree → ℝ
  | .leaf => 0
  | .branch l r => max (value l) (max (value r) ((1 + value l + value r) / 2))

/-- **Attained worst-path guarantee and optimal branch probabilities.** The tree value is
the least possible worst-path expected mistake count. Given child values $A,B$, the local
minimizer is $(1+B-A)/2$ clipped to $[0,1]$: it equalizes the two continuations when
interior. Thus one plan realizes the value at every subtree visited by the recursion.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §18.1, p. 313, considers two bounds for a
randomized guess. The minimax tree theorem is proved here. -/
theorem minimax (T : Tree) : IsLeast (Set.range (worst (T := T))) (value T) := by
  induction T with
  | leaf => refine ⟨⟨.leaf, rfl⟩, ?_⟩; rintro _ ⟨p, rfl⟩; cases p; rfl
  | branch l r il ir =>
    let A := value l; let B := value r; let p := max 0 (min 1 ((1 + B - A) / 2))
    obtain ⟨L, e⟩ := il.1; obtain ⟨R, f⟩ := ir.1
    constructor
    · refine ⟨.branch p ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩ L R, ?_⟩
      rw [worst, e, f]; change max (p + A) (1 - p + B) = max A (max B ((1 + A + B) / 2))
      dsimp [p]; simp only [max_def, min_def]; split_ifs <;> linarith
    · rintro _ ⟨P, rfl⟩; cases P with
      | branch q fit a b =>
        have U := il.2 (show worst a ∈ Set.range (worst (T := l)) from ⟨_, rfl⟩)
        have V := ir.2 (show worst b ∈ Set.range (worst (T := r)) from ⟨_, rfl⟩)
        have left := le_max_left (q + worst a) (1 - q + worst b)
        have right := le_max_right (q + worst a) (1 - q + worst b)
        dsimp [value, worst]; apply max_le
        · linarith [fit.1]
        · apply max_le <;> linarith [fit.1, fit.2]

/-- **Counted fair-split pruning.** A pruning may keep just one child at a branch, paying
no split count, or keep both, count that branch, and follow each child with probability
one half. Its real number is the expected number of counted branches on the resulting path.
Dropped branches may occur at any depth, independently of whether other branches are kept.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §18.1, p. 313, uses binary prediction continuations.
This pruning certificate is defined here. -/
inductive Prunes : Tree → ℝ → Prop where
  | leaf : Prunes .leaf 0
  | left {l r a} : Prunes l a → Prunes (.branch l r) a
  | right {l r b} : Prunes r b → Prunes (.branch l r) b
  | both {l r a b} : Prunes l a → Prunes r b → Prunes (.branch l r) (1 + (a + b) / 2)

/-- **Dual pruning certificate.** The greatest expected number of counted fair splits
among all prunings is twice the minimax expected mistake count. Both extrema are attained,
including at ties between a one-child choice and a fair split. In particular this is a
shape-sensitive certificate, not just a bound in terms of tree depth or leaf count.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, equations (18.1)–(18.2), p. 313, discuss the
two adversarial continuation costs. The exact pruning dual is proved here. -/
theorem pruning (T : Tree) : IsGreatest {a | Prunes T a} (2 * value T) := by
  have cap {t z} (h : Prunes t z) : z ≤ 2 * value t := by
    induction h with
    | leaf => simp [value]
    | left _ ih => dsimp [value]; grind
    | right _ ih => dsimp [value]; grind
    | both _ _ il ir => dsimp [value]; grind
  refine ⟨?_, fun _ h => cap h⟩; induction T with
  | leaf => simpa [value] using Prunes.leaf
  | branch l r il ir =>
    dsimp [value]; simp only [max_def]; split_ifs
    all_goals first | exact Prunes.left il | exact Prunes.right ir |
      convert Prunes.both il ir using 1; ring

end MathlibExt.GameTheory.TreeMistakePruning
