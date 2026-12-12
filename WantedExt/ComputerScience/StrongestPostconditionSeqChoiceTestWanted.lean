/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Rel

@[expose] public section

namespace Cslib.StrongestPostcondition

open scoped SetRel

/-- **Test (guard) relation.** The test `?B`: the identity relation restricted to stores
satisfying `B`. -/
def guard {Store : Type*} (B : Set Store) : SetRel Store Store :=
  {(s₁, s₂) | s₁ = s₂ ∧ s₁ ∈ B}

/-- **Forward rules for sequencing, choice and tests.** The strongest postcondition
(`SetRel.image`) of `P` under a sequencing `c;d` is the composition of the two images;
under a nondeterministic choice `c∪d` it is the union of the two images; and under a test
`?B` it is `P ∩ B`.

Source: F. Pfenning, *Weakest Preconditions and Strongest Postconditions*, CMU 15-414,
lecture 11 (2022), §5, "Sequential composition", "Nondeterministic choice" and "Guard",
pp. L11.6–L11.7, <https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf>. -/
theorem_wanted sp_seq_choice_test {Store : Type*} (c d : SetRel Store Store)
    (B P : Set Store) :
    (SetRel.image (c ○ d) P = SetRel.image d (SetRel.image c P)) ∧
      (SetRel.image (c ∪ d) P = SetRel.image c P ∪ SetRel.image d P) ∧
      (SetRel.image (guard B) P = P ∩ B)

end Cslib.StrongestPostcondition
