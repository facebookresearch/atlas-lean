/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.GeneratedSemigroup
public import Mathlib.Data.Int.Basic

/-!
# Zero in the upper-left corner of a matrix semigroup

A finite set of positive-dimensional square integer matrices is a yes-instance if
some nonempty ordered product of its generators has a zero upper-left entry. The
remaining entries need not be zero. This file states the condition, not a decision
procedure for it.

## Reference

* V. Halava, T. Harju and M. Hirvensalo, *Undecidability bounds for integer matrices
  using Claus instances*, §1, Problem 6, in the
  [authors' copy](https://users.utu.fi/harju/articles/HHH_ClausInst.pdf).
-/

@[expose] public section

namespace Matrix

variable {n : ℕ} [NeZero n]

/-- **Zero in the upper-left corner.** A finite set `G` of `n × n` integer matrices,
with `n ≠ 0`, is a yes-instance if its generated semigroup contains a matrix whose
upper-left entry is zero. The product must use at least one generator, and there is
no restriction on the other entries. -/
def HasUpperLeftZeroProduct (G : Finset (Matrix (Fin n) (Fin n) ℤ)) : Prop :=
  ∃ M ∈ generatedSemigroup (fun g : G ↦ g.val), M 0 0 = 0

/-- The upper-left entry of an ordered product of generators is zero for some
nonempty word exactly when the generated semigroup has such an entry. The fold
starts with a mandatory first generator; an empty tail is a singleton word. -/
theorem hasUpperLeftZeroProduct_iff_word (G : Finset (Matrix (Fin n) (Fin n) ℤ)) :
    HasUpperLeftZeroProduct G ↔
      ∃ (g : G) (gs : List G), gs.foldl (fun P a ↦ P * a.val) g.val 0 0 = 0 := by
  constructor
  · rintro ⟨M, hM, hzero⟩
    obtain ⟨g, gs, hprod⟩ := (mem_generatedSemigroup_iff _).mp hM
    exact ⟨g, gs, (congrArg (fun X : Matrix (Fin n) (Fin n) ℤ ↦ X 0 0) hprod).trans hzero⟩
  · rintro ⟨g, gs, hzero⟩
    exact ⟨_, (mem_generatedSemigroup_iff _).mpr ⟨g, gs, rfl⟩, hzero⟩

end Matrix
