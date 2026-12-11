/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Assembly.ColexEdgeRank

/-! # Tests of the length-two edge ranks -/

namespace Cslib.Bioinformatics.Assembly.ColexEdgeRank

private def a : Edge ℕ := ⟨0, [], 1⟩
private def b : Edge ℕ := ⟨1, [], 0⟩
private def c : Edge ℕ := ⟨1, [], 1⟩

-- Source order puts a before b; target order puts b before a.
example : SourceLT a b := by
  exact Or.inl (List.Lex.rel (by decide))

example : TargetLT b a := by
  rw [targetLT_iff (by rfl)]
  exact Or.inl (by decide)

-- Equal target keys still preserve the comparison by the initial symbol.
example : TargetLT a c := by
  rw [targetLT_iff (by rfl)]
  exact Or.inr ⟨rfl, Or.inl (List.Lex.rel (by decide))⟩

example : targetRank ({a} : Finset (Edge ℕ)) a = 0 := by
  classical
  rw [targetRank_eq (l := 0)]
  · simp [SourceLT, Edge.sourceKey, Edge.targetKey]
  · intro d hd
    have : d = a := Finset.mem_singleton.mp hd
    subst d
    rfl
  · exact Finset.mem_singleton.mpr rfl

end Cslib.Bioinformatics.Assembly.ColexEdgeRank
