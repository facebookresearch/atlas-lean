/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.NormalProgram.SetSemantics

/-!
# Supported models

`MathlibExt.Logic.SupportedModelsWanted.IsSupported` requires a supporting rule for every atom
of an interpretation. `MathlibExt.Logic.SupportedModelsWanted.IsSupportedModel` combines this
condition with modelhood.

## Main results

- `MathlibExt.Logic.SupportedModelsWanted.supportedModels_selfLoop`: over any atom type with
  decidable equality, the supported models of `p ← p` are exactly `∅` and `{p}`, with `∅ ⊂ {p}`.
  Support restricts the interpretation to a subset of `{p}`; the self-loop is always satisfied.

## References

- P. Hitzler, *Operator-based semantics for logic programs*, lecture notes, TU Dresden,
  2004/05, Definition 2.17 and Program 2.20,
  https://people.cs.ksu.edu/~hitzler/topics/teaching/ws04/plecture.pdf.
- V. Lifschitz, *Foundations of logic programming*, in G. Brewka (ed.), *Principles of Knowledge
  Representation*, CSLI Publications, 1996, Section 3.1,
  https://www.cs.utexas.edu/~vl/papers/flp.ps.

Hitzler, Definition 2.17, defines support, and Program 2.20 gives ∅ and {p} as supported models.
The classification among all sets in an arbitrary ambient atom type is the additional claim here.
Lifschitz, §3.1, is background on support.
-/

@[expose] public section

namespace MathlibExt.Logic.SupportedModelsWanted

open Cslib.LogicProgramming

/-- An interpretation is supported when each of its atoms is the head of a program rule whose
body holds in that interpretation. -/
def IsSupported {α : Type*} (P : NormalProgram α) (I : Set α) : Prop :=
  ∀ a ∈ I, ∃ r ∈ P, r.head = a ∧ r.BodyHolds I

/-- A supported model is a model that is supported by the program. -/
def IsSupportedModel {α : Type*} (P : NormalProgram α) (I : Set α) : Prop :=
  P.IsModel I ∧ IsSupported P I

/-- The finite ground normal program consisting of the single rule `p ← p` has exactly the
supported models `∅` and `{p}`. Since `∅` is strictly contained in `{p}`, supported models need
not be minimal models.

Sources: P. Hitzler, *Operator-based semantics for logic programs*, lecture notes, TU Dresden,
2004/05, Definition 2.17 and Program 2.20,
https://people.cs.ksu.edu/~hitzler/topics/teaching/ws04/plecture.pdf;
V. Lifschitz, *Foundations of logic programming*, in G. Brewka (ed.), *Principles of Knowledge
Representation*, CSLI Publications, 1996, Section 3.1, https://www.cs.utexas.edu/~vl/papers/flp.ps.
Hitzler, Definition 2.17, defines support, and Program 2.20 gives ∅ and {p} as supported models.
The classification among all sets in an arbitrary ambient atom type is the additional claim here.
Lifschitz, §3.1, is background on support. -/
public theorem supportedModels_selfLoop {α : Type*} [DecidableEq α] (p : α) :
    (∀ I : Set α,
      IsSupportedModel ({GroundRule.ofLists p [p] []} : NormalProgram α) I ↔
        I = ∅ ∨ I = {p}) ∧
      (∅ : Set α) ⊂ {p}
    := by
  constructor
  · intro I
    rw [← Set.subset_singleton_iff_eq]
    constructor
    · intro h a ha
      obtain ⟨r, hr, hhead, _⟩ := h.2 a ha
      have hr' := Finset.mem_singleton.mp hr
      subst r
      simpa [GroundRule.ofLists] using hhead.symm
    · intro h
      constructor
      · simp [NormalProgram.IsModel, GroundRule.Satisfies, GroundRule.BodyHolds,
          GroundRule.ofLists]
      · intro a ha
        have hap : a = p := Set.mem_singleton_iff.mp (h ha)
        subst a
        refine ⟨GroundRule.ofLists p [p] [], by simp, rfl, ?_⟩
        simpa [GroundRule.BodyHolds, GroundRule.ofLists] using ha
  · exact Set.empty_ssubset.mpr ⟨p, by simp⟩

end MathlibExt.Logic.SupportedModelsWanted
