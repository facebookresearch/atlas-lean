/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RealProgressionFinsetFacts

/-!
# Extending a finite real arithmetic progression by one term
-/

namespace MetaMathlibExt

/-- **A progression with one more term.** For a real start $x$, a real step $d$, and a natural
number $m$, inserting $x+(m+1)d$ into $J(x,m,d)$ gives $J(x,m+1,d)$. -/
public theorem realAPSet_succ (x : ℝ) (m : ℕ) (d : ℝ) :
    realAPSet x (m + 1) d = insert (x + ((m : ℝ) + 1) * d) (realAPSet x m d) := by
  classical
  simp only [realAPSet, Finset.range_add_one (n := m + 1), Finset.image_insert, Nat.cast_add,
    Nat.cast_one]

end MetaMathlibExt
