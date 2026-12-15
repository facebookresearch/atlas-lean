/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.ZFAxioms

/-!
# ZFC as a first-order theory

`ZFCTheory` is the first-order theory ZFC: `ZFTheory` of `CSLibExt.Logics.FirstOrder.ZFAxioms`
with the object-language axiom of choice `ZFCAxiom.choice` adjoined.
-/

@[expose] public section

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

local notation "#ₛ" i => Term.var (Sum.inr i)
local notation:50 i:51 " ∈ₒ " j:51 => Language.adj.boundedFormula₂ (#ₛ i) (#ₛ j)
local notation:50 i:51 " =ₒ " j:51 => Term.bdEqual (#ₛ i) (#ₛ j)

/-- The object-language axiom of choice: for every set of nonempty, pairwise disjoint sets,
there is a set that meets each of them in exactly one element.
Source: Peter Koepke, *Models of Set Theory I* (2013), §1. -/
def ZFCAxiom.choice : Language.graph.Sentence :=
  let nonemptyMembers : Language.graph.BoundedFormula Empty 1 :=
    ((1 ∈ₒ 0).imp ((2 ∈ₒ 1) : Language.graph.BoundedFormula Empty 3).ex).all
  let pairwiseDisjoint : Language.graph.BoundedFormula Empty 1 :=
    (((1 ∈ₒ 0) ⊓ ((2 ∈ₒ 0) ⊓ (1 =ₒ 2).not)).imp
      (((3 ∈ₒ 1) ⊓ (3 ∈ₒ 2) : Language.graph.BoundedFormula Empty 4).ex).not).all.all
  let hasChoiceSet : Language.graph.BoundedFormula Empty 1 :=
    ((2 ∈ₒ 0).imp
      ((3 ∈ₒ 2) ⊓ ((3 ∈ₒ 1) ⊓
        (((4 ∈ₒ 2) ⊓ (4 ∈ₒ 1)).imp (4 =ₒ 3) :
          Language.graph.BoundedFormula Empty 5).all)).ex).all.ex
  ((nonemptyMembers ⊓ pairwiseDisjoint).imp hasChoiceSet).all

/-- ZFC is the first-order theory obtained by adjoining `ZFCAxiom.choice` to `ZFTheory`.
For every set `x` of nonempty, pairwise disjoint sets, choice asserts the existence of a set
`y` meeting each member of `x` in exactly one element. The empty family is allowed, and no
condition is imposed on elements of `y` outside the members of `x`.

Source: Peter Koepke, *Models of Set Theory I*, University of Bonn, summer semester 2013,
§1, <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>. -/
def ZFCTheory :
    {T : Language.graph.Theory // T = insert ZFCAxiom.choice ZFTheory} :=
  ⟨insert ZFCAxiom.choice ZFTheory, rfl⟩

end Cslib.Logic.FOL
