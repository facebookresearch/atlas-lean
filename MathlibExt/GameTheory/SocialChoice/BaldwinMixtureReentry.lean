/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-! # Winner re-entry under iterative Borda elimination -/

@[expose] public section
namespace MathlibExt.GameTheory.BaldwinMixtureReentry

/-- **Margin from one complete bloc of paired rankings.** Each pair consists of two
strict ballots that agree on one designated comparison and cancel on the other five.
The two bloc types use different multiplicities for those six comparisons. The value
is the number preferring the first candidate minus the number preferring the second.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.3, p. 231, concerns elimination
from rankings. The two ballot collections are specified here. -/
def tally (b : Bool) (i j : Fin 4) : ℤ :=
  let pair := fun (w : ℤ) (i j k l : Fin 4) => [(w,[i, j, k, l]), (w,[l, k, i, j])]
  let ballots := pair (if b then 7 else 4) 0 1 2 3 ++ pair (if b then 1 else 4) 2 0 1 3 ++
    pair 1 0 3 1 2 ++ pair (if b then 7 else 5) 1 2 0 3 ++
    pair (if b then 2 else 4) 3 1 0 2 ++ pair (if b then 1 else 7) 2 3 0 1
  (ballots.map fun s => if s.2.idxOf i < s.2.idxOf j then s.1
    else if s.2.idxOf j < s.2.idxOf i then -s.1 else 0).sum

/-- **Pairwise ballot margin in a mixture of two four-candidate electorates.** Each bloc
contains pairs of complete strict ballots: one puts a designated ordered pair first,
the other puts it last and reverses the two remaining candidates. In the directions
$01,20,03,12,31,23$ the numbers of such pairs are $(4,4,1,5,4,7)$ in the first bloc
and $(7,1,1,7,2,1)$ in the second. With nonnegative integer bloc counts $x,y$, add the
resulting numbers preferring $i$ to $j$ and subtract the reverse counts. Restricted
Borda comparisons can use sums of margins over the surviving candidates, since the
same affine change takes their usual Borda scores to these sums in each round.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.3, p. 231, asks about repeated
last-ranked elimination. The weighted ballot family is defined here. -/
def margin (x y : ℤ) (i j : Fin 4) := x * tally false i j + y * tally true i j

/-- **The winner leaves and returns without a single pairwise majority reversal.** Mix
$x,y≥0$ copies of the two blocs, not both zero. At each round eliminate the unique
lowest restricted Borda scorer. For $2y<x$ the elimination order is $3,2,1$ and zero
wins; for $x<2y$ and $y<3x$ the order is $1,3,0$ and two wins; for $3x<y$ the order
is $2,1,3$ and zero wins. Exactly at either boundary the two displayed neighboring
first losers tie for the minimum. All six original majority directions persist. At
fixed total bloc count, replacing a first bloc by a second actually improves zero's
margins against one and two by six each and leaves its margin against three unchanged.
This claim concerns changes in mixture, not withdrawal of a candidate from a fixed vote.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.3, p. 231, discusses iterating
elimination. The exact re-entry ranges and the margin comparisons are derived here. -/
theorem reentry (x y : ℤ) (left : 0 ≤ x) (right : 0 ≤ y) (live : 0 < x + y) :
    let m := margin x y
    let s := fun i => m i 0 + m i 1 + m i 2 + m i 3
    let trace := fun i j k l => s i < s j ∧ s i < s k ∧ s i < s l ∧
      m j k + m j l < m k j + m k l ∧ m j k + m j l < m l j + m l k ∧ m k l < m l k
    (0 < m 0 1 ∧ 0 < m 2 0 ∧ 0 < m 0 3 ∧ 0 < m 1 2 ∧ 0 < m 3 1 ∧ 0 < m 2 3) ∧
      (trace 3 2 1 0 ↔ 2 * y < x) ∧ (trace 1 3 0 2 ↔ x < 2 * y ∧ y < 3 * x) ∧
      (trace 2 1 3 0 ↔ 3 * x < y) ∧
      (2 * y=x → s 3=s 1 ∧ s 1 < s 0 ∧ s 1 < s 2) ∧
      (y=3 * x → s 1=s 2 ∧ s 1 < s 0 ∧ s 1 < s 3) ∧
      ∀ z : ℤ, 0 ≤ z → z ≤ x → margin (x - z) (y + z) 0 1=m 0 1 + 6 * z ∧
        margin (x - z) (y + z) 0 2=m 0 2 + 6 * z ∧ margin (x - z) (y + z) 0 3=m 0 3 := by
  intro m s trace
  have tab (b : Bool) (i j : Fin 4) : tally b i j =
      (if b then ![![0, 14,-2, 2],![-14, 0, 14,-4],![2,-14, 0, 2],![-2, 4,-2, 0]]
       else ![![0, 8,-8, 2],![-8, 0, 10,-8],![8,-10, 0, 14],![-2, 8,-14, 0]]) i j := by
    cases b <;> fin_cases i <;> fin_cases j <;> decide
  dsimp only [trace, s, m, margin]; simp only [tab]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro z _ _; omega

end MathlibExt.GameTheory.BaldwinMixtureReentry
