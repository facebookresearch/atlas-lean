/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LogicProgramming.NormalProgram.SetSemantics

/-! # Supported models -/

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
public theorem_wanted supportedModels_selfLoop {α : Type*} [DecidableEq α] (p : α) :
    (∀ I : Set α,
      IsSupportedModel ({GroundRule.ofLists p [p] []} : NormalProgram α) I ↔
        I = ∅ ∨ I = {p}) ∧
      (∅ : Set α) ⊂ {p}

end MathlibExt.Logic.SupportedModelsWanted
