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
# Terminal parity gaps of series-parallel cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, pp. 31–32. Vadhan defines MaxCut and gives
an unrestricted randomized approximation. These exact two-terminal recursions use series-parallel
composition and arbitrary real edge weights.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SeriesParallelCutParityGap

/-- **Two-terminal weighted network.** A leaf joins its terminals by one weighted edge.
Parallel composition identifies corresponding terminals; series composition identifies the
right terminal of one network with the left terminal of the other. Other vertices of the
children are disjoint, so compatible child colorings can always be combined.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, pp. 31–32. Vadhan defines an unweighted
crossing objective. The recursive network here supports arbitrary real edge weights. -/
inductive Net where
  | edge (w : ℝ)
  | series (l r : Net)
  | parallel (l r : Net)

/-- **Attainable cut weights at a given terminal parity.** True means the two terminal
colors differ. Parallel children must realize the same parity. Series children's parities
combine by exclusive or, since the color at the shared terminal is common. Complementing
all colors of a child preserves every edge contribution.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, pp. 31–32. The source uses binary vertex
sides for MaxCut. This compositional semantics retains the two boundary colors only through their
parity. -/
inductive Attains : Net → Bool → ℝ → Prop
  | edge (w : ℝ) (b : Bool) : Attains (.edge w) b (if b then w else 0)
  | par {l r b x y} : Attains l b x → Attains r b y → Attains (.parallel l r) b (x+y)
  | ser {l r b c x y} : Attains l b x → Attains r c y → Attains (.series l r) (xor b c) (x+y)

/-- **Largest cut value for a prescribed terminal parity.** Parallel composition adds
the two compatible optima. A series node takes the better of two possible assignments to
its interior terminal. The recursion gives actual attained values, even for negative weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, pp. 31–32. The book asks for the
unconstrained best cut. This two-terminal exact recursion is derived for a restricted graph
family. -/
noncomputable def best : Net → Bool → ℝ
  | .edge w,b => if b then w else 0
  | .parallel l r,b => best l b+best r b
  | .series l r,b => max (best l false+best r b) (best l true+best r (!b))

/-- **Attainment and signed terminal influence.** The two cached cut values are exact
maxima over attainable colorings of the specified parity. Subtract the equal-terminal value
from the opposite-terminal value. In parallel these signed gaps add. In series the absolute
gap is the smaller absolute child gap: children preferring the same parity favor equal outer
terminals, and opposite preferences favor different outer terminals. A zero gap in either
series child makes both outer parities equally good.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, pp. 31–32. Computational Problem 2.38
asks for MaxCut in general graphs. The signed series and parallel identities here use independent
interiors and shared terminals. -/
theorem summarize (G : Net) :
    (∀ b,Attains G b (best G b) ∧ ∀ w,Attains G b w → w ≤ best G b) ∧
    (∀ l r : Net,let gap := fun t ↦ best t true-best t false
      gap (.parallel l r)=gap l+gap r ∧
        gap (.series l r)=(|gap l-gap r|-|gap l+gap r|)/2 ∧
        |gap (.series l r)|=min |gap l| |gap r|) := by
  have bound {t b w} (a : Attains t b w) : w ≤ best t b := by
    induction a with
    | edge => rfl
    | par _ _ il ir => exact add_le_add il ir
    | @ser l r b c x y hl hr il ir => cases b <;> cases c <;> simp [best] <;> grind
  have att (t : Net) (b : Bool) : Attains t b (best t b) := by
    induction t generalizing b with
    | edge w => exact Attains.edge w b
    | parallel l r il ir => exact (il b).par (ir b)
    | series l r il ir =>
      by_cases h : best l false+best r b ≤ best l true+best r (!b)
      · rw [best,max_eq_right h]; cases b
        · exact (il true).ser (ir true)
        · exact (il true).ser (ir false)
      · rw [best,max_eq_left (le_of_not_ge h)]; cases b
        · exact (il false).ser (ir false)
        · exact (il false).ser (ir true)
  refine ⟨fun b ↦ ⟨att G b,fun _ h ↦ bound h⟩,?_⟩
  intro l r gap; dsimp [gap,best]; simp only [Bool.not_true,Bool.not_false]; constructor
  · ring
  · simp only [max_def,min_def]; constructor <;> grind

end MathlibExt.Combinatorics.SeriesParallelCutParityGap
