/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.TheoryOfClass

/-! # Classes of structures, their theories and the quantifier-alternation fragments -/

namespace Cslib.Logic.SentenceFragments

open FirstOrder FirstOrder.Language

-- The theory of the class of all structures of a language is the set of sentences true in
-- every one of them, so the empty class, which has no members, has every sentence in its
-- theory.
example {L : Language} : theoryOfClass.{0} (L := L) (fun _ _ => False) = Set.univ := by
  ext φ
  simp [theoryOfClass]

-- A sentence of the theory of a class holds in each of its members.
example {L : Language} (𝒦 : StructureClass.{0} L) (φ : L.Sentence) (h : φ ∈ theoryOfClass 𝒦)
    (M : Type) (inst : L.Structure M) (hM : 𝒦 M inst) : @Sentence.Realize L M inst φ :=
  h M inst hM

-- The finite part of a class holds of exactly its finite members.
example {L : Language} (𝒦 : StructureClass.{0} L) (M : Type) (inst : L.Structure M) :
    𝒦.finitePart M inst ↔ 𝒦 M inst ∧ Finite M := Iff.rfl

-- Taking the finite members only adds sentences to the theory.
example {L : Language} (𝒦 : StructureClass.{0} L) :
    theoryOfClass 𝒦 ⊆ theoryOfClass 𝒦.finitePart :=
  fun _ h M inst hM => h M inst hM.1

-- A quantifier-free sentence is both `Σ 0` and `Π 0`, and the blocks may be empty, so it is
-- `Σ k` and `Π k` for every `k`.
example {L : Language} :
    IsSigmaFormula (L := L) (α := Empty) 0 (BoundedFormula.falsum : L.Sentence) :=
  .qf BoundedFormula.IsQF.falsum

example {L : Language} : IsPiFormula (L := L) (α := Empty) 1 (BoundedFormula.falsum : L.Sentence) :=
  .ofIsSigma (.qf BoundedFormula.IsQF.falsum)

-- One existential quantifier over a quantifier-free matrix is `Σ 1`.
example {L : Language} :
    IsSigmaFormula (L := L) (α := Empty) 1
      (∃' (BoundedFormula.falsum : L.BoundedFormula Empty 1)) :=
  .ex (.ofIsPi (.qf BoundedFormula.IsQF.falsum))

-- A universal quantifier over an existential one is `Π 2`.
example {L : Language} :
    IsPiFormula (L := L) (α := Empty) 2
      (∀' (∃' (BoundedFormula.falsum : L.BoundedFormula Empty 2))) :=
  .all (.ofIsSigma (.ex (.ofIsPi (.qf BoundedFormula.IsQF.falsum))))

-- The fragments are subsets of the theory of the class.
example {L : Language} (k : ℕ) (𝒦 : StructureClass.{0} L) :
    sigmaTheoryOfClass k 𝒦 ⊆ theoryOfClass 𝒦 := fun _ h => h.1

example {L : Language} (k : ℕ) (𝒦 : StructureClass.{0} L) :
    piTheoryOfClass k 𝒦 ⊆ theoryOfClass 𝒦 := fun _ h => h.1

-- One existential quantifier over a quantifier-free matrix is both `Σ 1` here, under the
-- empty-block convention, and `IsExistential` in Mathlib. This example checks that one formula,
-- not an equivalence between the two notions.
example {L : Language} :
    IsSigmaFormula (L := L) (α := Empty) 1
      (∃' (BoundedFormula.falsum : L.BoundedFormula Empty 1)) ∧
      (∃' (BoundedFormula.falsum : L.BoundedFormula Empty 1)).IsExistential :=
  ⟨.ex (.ofIsPi (.qf BoundedFormula.IsQF.falsum)),
    BoundedFormula.IsExistential.ex (BoundedFormula.IsQF.falsum.isExistential)⟩

end Cslib.Logic.SentenceFragments
