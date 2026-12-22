/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# Composing saturated bucket updates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, finite hash tables, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan uses finite hash
addresses and asks about signed stream counters. The bounded saturating update and its exactly
composable history summary are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SaturatedBucketStreamSummary

/-- **Clipping an integer.** For integers $a$, $b$ and $x$, `clip a b x` is
$\max(a, \min(b, x))$. When $a \le b$ this clamps $x$ to the interval $[a, b]$; when
$a > b$ it returns $a$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, finite hash tables, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan asks about signed
stream counters. This bounded-counter semantics is an additional choice, not a property of the
source algorithm. -/
def clip (a b x : ℤ) := max a (min b x)

/-- **Chronological saturated-counter history.** For an integer $C$, a list of integer
increments and an initial integer $x$, `run C ds x` processes the increments in order: each
increment $d$ sends the current value $x$ to `clip 0 C (x + d)`. The empty list returns $x$.
For $C \ge 0$ this is a counter kept between $0$ and the capacity $C$, clipped after every
event, so opposite increments need not cancel.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, finite hash tables, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. The source uses an address
table and a separate streaming exercise. This recurrence concerns a single bounded bucket
receiving additions and deletions. -/
def run (C : ℤ) : List ℤ → ℤ → ℤ
  | [],x => x
  | d::ds,x => run C ds (clip 0 C (x+d))

/-- **Exact three-number summary and its composition.** For a nonnegative capacity and
valid initial counter, replay equals the initial value plus the net stream sum, clipped to
the final outcomes from empty and full. Consequently, concatenation acts on the two stored
endpoints by the second summary. All admissible starts have the same final value iff the
two endpoints coincide. These identities hold for arbitrary signed integer updates, including
large jumps, without pretending that a clipped update can later be inverted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, finite hash tables, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan discusses one-pass
updates to counters. The composable bounded-history formula and precise forgetting test are
derived here. -/
theorem summarize (C : ℤ) (cap : 0 ≤ C) (ds es : List ℤ) :
    (∀ x,0 ≤ x → x ≤ C → run C ds x=clip (run C ds 0) (run C ds C) (x+ds.sum)) ∧
      (run C (ds++es) 0=clip (run C es 0) (run C es C) (run C ds 0+es.sum) ∧
       run C (ds++es) C=clip (run C es 0) (run C es C) (run C ds C+es.sum)) ∧
      ((∀ x,0 ≤ x → x ≤ C → run C ds x=run C ds 0) ↔ run C ds 0=run C ds C) := by
  have valid (xs : List ℤ) (x : ℤ) (h : 0 ≤ x ∧ x ≤ C) : 0 ≤ run C xs x ∧ run C xs x ≤ C := by
    induction xs generalizing x with
    | nil => exact h
    | cons d xs ih => apply ih; dsimp [clip]; omega
  have mono (xs : List ℤ) (x y : ℤ) (h : x ≤ y) : run C xs x ≤ run C xs y := by
    induction xs generalizing x y with
    | nil => exact h
    | cons d xs ih => apply ih; dsimp [clip]; omega
  have app (p q : List ℤ) (x : ℤ) : run C (p++q) x=run C q (run C p x) := by
    induction p generalizing x with
    | nil => rfl
    | cons d p ih => exact ih _
  have rep (xs : List ℤ) (x : ℤ) (lo : 0 ≤ x) (hi : x ≤ C) :
      run C xs x=clip (run C xs 0) (run C xs C) (x+xs.sum) := by
    induction xs using List.reverseRecOn with
    | nil => dsimp [run,clip]; omega
    | append_singleton xs d ih =>
      rw [app,app,app,List.sum_append]; simp only [run,List.sum_singleton]; rw [ih]
      have h := mono xs 0 C cap; dsimp [clip]; omega
  refine ⟨rep ds,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [app]; exact rep es _ (valid ds 0 ⟨le_rfl,cap⟩).1 (valid ds 0 ⟨le_rfl,cap⟩).2
  · rw [app]; exact rep es _ (valid ds C ⟨cap,le_rfl⟩).1 (valid ds C ⟨cap,le_rfl⟩).2
  · intro h; exact (h C cap le_rfl).symm
  · intro e x lo hi; have l := mono ds 0 x lo; have r := mono ds x C hi; omega

end MathlibExt.Combinatorics.SaturatedBucketStreamSummary
