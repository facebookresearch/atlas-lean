/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-! # Swing and arrival power need not agree about a voting agreement -/

@[expose] public section
namespace MathlibExt.GameTheory.BlocIndexConflict

/-- **Two normalized measures of a member's pivotality in a quota game.** Entries of
$w$ are nonnegative integer votes; absent names have weight zero. For a coalition not
containing member $i$, it swings for $i$ if its weight is below the positive quota but
adding $i$ reaches it. The first component is $i$'s number of swings divided by the sum
for all names. The second weights each swing by the number of orders putting exactly
that coalition before $i$, divided by the factorial of the number of names. The two
subtractions in the factorial index mean the nonnegative number of other names still
after $i$. A zero denominator in rational arithmetic yields zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 12.3.5, p. 208, gives marginal
contributions in random order. The paired voting-power measurements are defined here. -/
def power (w : List ℕ) (q i : ℕ) : ℚ × ℚ :=
  let names := List.range w.length
  let swings := fun j => (List.range (2 ^ w.length)).filter fun mask =>
    let S := names.filter mask.testBit
    let v := (S.map fun k => (w[k]?.getD 0)).sum
    !mask.testBit j && decide (v<q ∧ q ≤ v + (w[j]?.getD 0))
  let orders := fun mask : ℕ => let k := (names.filter mask.testBit).length
    k.factorial * (w.length - k - 1).factorial
  (((swings i).length : ℚ) / (names.map fun j => (swings j).length).sum,
   (((swings i).map orders).sum : ℚ) / w.length.factorial)

/-- **Exactly two quotas reverse the two indices' verdicts on a merger.** Six separate
voters each hold one vote. The first two may bind their votes, leaving five names with
weights $(2,1,1,1,1)$. Compare the merged name's power with the sum of the two members'
old powers, at each integer quota from one to six. At two and five only, their combined
normalized swing share falls while their chance of being pivotal in random order rises.
At three and four both rise; at one and six both fall. In particular the disagreement
survives a strict supermajority requirement. It concerns normalized swings, not the
unnormalized probability that a given voter can change a random coalition's status.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 12.3.5, p. 208, characterizes the
arrival measure. The opposed merger verdicts across quotas are proved here. -/
theorem disagreement (q : Fin 6) :
    let quota := q.val + 1
    let A := power [1, 1, 1, 1, 1, 1] quota 0; let B := power [1, 1, 1, 1, 1, 1] quota 1
    let M := power [2, 1, 1, 1, 1] quota 0
    let s := M.1 - (A.1 + B.1); let r := M.2 - (A.2 + B.2)
    (s<0 ∧ 0<r ↔ quota=2 ∨ quota=5) ∧ (0<s ∧ 0<r ↔ quota=3 ∨ quota=4) ∧
      (s<0 ∧ r<0 ↔ quota=1 ∨ quota=6) ∧
      (quota=5 → s= -2 / 51 ∧ r=1 / 15) := by
  fin_cases q <;> decide +kernel

end MathlibExt.GameTheory.BlocIndexConflict
