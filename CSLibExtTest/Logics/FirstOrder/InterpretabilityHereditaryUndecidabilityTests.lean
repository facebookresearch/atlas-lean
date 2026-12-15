/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.InterpretabilityHereditaryUndecidability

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

-- Willard's ordering, unfolded: the witness class models the theory, has it as its theory, and
-- is uniformly interpretable in the models of the larger theory.
example {L₁ L₂ : Language} (UI : StructureClass.{0} L₁ → L₂.Theory → Prop) (T₁ : L₁.Theory)
    (T₂ : L₂.Theory) (𝒦₁ : StructureClass.{0} L₁) (hmod : 𝒦₁.ModelsTheory T₁)
    (hth : theoryOfClass 𝒦₁ = T₁) (hui : UI 𝒦₁ T₂) : InterpretsBelow UI T₁ T₂ :=
  ⟨𝒦₁, hmod, hth, hui⟩

-- Hereditary undecidability in Willard's sense gives undecidability of every theory above, and
-- so, applied to the theory itself when it is above itself, of that theory.
example {L₁ : Language}
    (UI : ∀ {L₂ : Language}, StructureClass.{0} L₁ → L₂.Theory → Prop) (T₁ : L₁.Theory)
    (h : HereditarilyUndecidableBelow UI T₁) (L₂ : Language) (A₂ : Theory.FiniteAlphabet L₂)
    (T₂ : L₂.Theory) (hle : InterpretsBelow (UI (L₂ := L₂)) T₁ T₂) :
    ¬ DecidesSentenceSet A₂ T₂ :=
  h L₂ A₂ T₂ hle

end Cslib.Logic.SentenceFragments
