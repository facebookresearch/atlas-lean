/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Concepts of branching-time ALC and EL
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.LTS.Basic
public import CSLibExt.Foundations.Semantics.LTS.OmegaRun
public import CSLibExt.Logics.CTL.Basic
public import CSLibExt.Logics.Modal.ALC
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Finite.Defs

@[expose] public section

namespace MathlibExt.Logic.BranchingTimeConceptsWanted

universe u v

inductive BranchingConcept (ConceptName : Type u) (Role : Type v) : Type (max u v) where
  | top : BranchingConcept ConceptName Role
  | atom (A : ConceptName) : BranchingConcept ConceptName Role
  | not (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role
  | and (C D : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role
  | existsRole (r : Role) (C : BranchingConcept ConceptName Role) :
    BranchingConcept ConceptName Role
  | existsNext (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role
  | existsGlobally (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role
  | existsUntil (C D : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role

namespace BranchingConcept

def bot (ConceptName : Type u) (Role : Type v) : BranchingConcept ConceptName Role :=
  .not .top

def or {ConceptName : Type u} {Role : Type v}
    (C D : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .not (.and (.not C) (.not D))

def forallRole {ConceptName : Type u} {Role : Type v}
    (r : Role) (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .not (.existsRole r (.not C))

def existsFinally {ConceptName : Type u} {Role : Type v}
    (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .existsUntil .top C

def forallGlobally {ConceptName : Type u} {Role : Type v}
    (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .not (existsFinally (.not C))

def forallFinally {ConceptName : Type u} {Role : Type v}
    (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .not (.existsGlobally (.not C))

def forallUntil {ConceptName : Type u} {Role : Type v}
    (C D : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .and (.not (.existsUntil (.not D) (.and (.not C) (.not D))))
    (.not (.existsGlobally (.not D)))

def existsGloballyStrict {ConceptName : Type u} {Role : Type v}
    (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .existsNext (.existsGlobally C)

def existsUntilStrict {ConceptName : Type u} {Role : Type v}
    (C D : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .existsNext (.existsUntil C D)

def existsFinallyStrict {ConceptName : Type u} {Role : Type v}
    (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .existsNext (existsFinally C)

def forallGloballyStrict {ConceptName : Type u} {Role : Type v}
    (C : BranchingConcept ConceptName Role) : BranchingConcept ConceptName Role :=
  .not (existsFinallyStrict (.not C))

end BranchingConcept

inductive TemporalOp where
  | ex | eg | eu | ef | ag | af | efStrict | agStrict | egStrict | euStrict

inductive Fragment where
  | full : Fragment
  | el (Ops : Set TemporalOp) : Fragment
  | alc (Ops : Set TemporalOp) : Fragment

inductive IsFragmentConcept (ConceptName : Type u) (Role : Type v) :
    Fragment → BranchingConcept ConceptName Role → Prop where
  | top (f) : IsFragmentConcept ConceptName Role f .top
  | atom (f) (A : ConceptName) : IsFragmentConcept ConceptName Role f (.atom A)
  | and {f C D} : IsFragmentConcept ConceptName Role f C →
    IsFragmentConcept ConceptName Role f D →
    IsFragmentConcept ConceptName Role f (.and C D)
  | existsRole {f r C} : IsFragmentConcept ConceptName Role f C →
    IsFragmentConcept ConceptName Role f (.existsRole r C)
  | not {C} : IsFragmentConcept ConceptName Role .full C →
    IsFragmentConcept ConceptName Role .full (.not C)
  | notAlc {Ops C} : IsFragmentConcept ConceptName Role (.alc Ops) C →
    IsFragmentConcept ConceptName Role (.alc Ops) (.not C)
  | nextFull {C} : IsFragmentConcept ConceptName Role .full C →
    IsFragmentConcept ConceptName Role .full (.existsNext C)
  | globallyFull {C} : IsFragmentConcept ConceptName Role .full C →
    IsFragmentConcept ConceptName Role .full (.existsGlobally C)
  | untilFull {C D} : IsFragmentConcept ConceptName Role .full C →
    IsFragmentConcept ConceptName Role .full D →
    IsFragmentConcept ConceptName Role .full (.existsUntil C D)
  | opNext {Ops C} : TemporalOp.ex ∈ Ops →
    IsFragmentConcept ConceptName Role (.el Ops) C →
    IsFragmentConcept ConceptName Role (.el Ops) (.existsNext C)
  | opGlobally {Ops C} : TemporalOp.eg ∈ Ops →
    IsFragmentConcept ConceptName Role (.el Ops) C →
    IsFragmentConcept ConceptName Role (.el Ops) (.existsGlobally C)
  | opUntil {Ops C D} : TemporalOp.eu ∈ Ops →
    IsFragmentConcept ConceptName Role (.el Ops) C →
    IsFragmentConcept ConceptName Role (.el Ops) D →
    IsFragmentConcept ConceptName Role (.el Ops) (.existsUntil C D)
  | opFinally {Ops C} : TemporalOp.ef ∈ Ops →
    IsFragmentConcept ConceptName Role (.el Ops) C →
    IsFragmentConcept ConceptName Role (.el Ops) (BranchingConcept.existsFinally C)
  | opAlways {Ops C} : TemporalOp.ag ∈ Ops →
    IsFragmentConcept ConceptName Role (.el Ops) C →
    IsFragmentConcept ConceptName Role (.el Ops) (BranchingConcept.forallGlobally C)
  | opEventually {Ops C} : TemporalOp.af ∈ Ops →
    IsFragmentConcept ConceptName Role (.el Ops) C →
    IsFragmentConcept ConceptName Role (.el Ops) (BranchingConcept.forallFinally C)
  | opFinallyStrict {Ops C} : TemporalOp.efStrict ∈ Ops →
    IsFragmentConcept ConceptName Role (.el Ops) C →
    IsFragmentConcept ConceptName Role (.el Ops) (BranchingConcept.existsFinallyStrict C)
  | opAlwaysStrict {Ops C} : TemporalOp.agStrict ∈ Ops →
    IsFragmentConcept ConceptName Role (.el Ops) C →
    IsFragmentConcept ConceptName Role (.el Ops) (BranchingConcept.forallGloballyStrict C)
  | opGloballyStrict {Ops C} : TemporalOp.egStrict ∈ Ops →
    IsFragmentConcept ConceptName Role (.el Ops) C →
    IsFragmentConcept ConceptName Role (.el Ops) (BranchingConcept.existsGloballyStrict C)
  | opUntilStrict {Ops C D} : TemporalOp.euStrict ∈ Ops →
    IsFragmentConcept ConceptName Role (.el Ops) C →
    IsFragmentConcept ConceptName Role (.el Ops) D →
    IsFragmentConcept ConceptName Role (.el Ops) (BranchingConcept.existsUntilStrict C D)
  | nextAlc {Ops C} : TemporalOp.ex ∈ Ops →
    IsFragmentConcept ConceptName Role (.alc Ops) C →
    IsFragmentConcept ConceptName Role (.alc Ops) (.existsNext C)
  | globallyAlc {Ops C} : TemporalOp.eg ∈ Ops →
    IsFragmentConcept ConceptName Role (.alc Ops) C →
    IsFragmentConcept ConceptName Role (.alc Ops) (.existsGlobally C)
  | untilAlc {Ops C D} : TemporalOp.eu ∈ Ops →
    IsFragmentConcept ConceptName Role (.alc Ops) C →
    IsFragmentConcept ConceptName Role (.alc Ops) D →
    IsFragmentConcept ConceptName Role (.alc Ops) (.existsUntil C D)
  | finallyAlc {Ops C} : TemporalOp.ef ∈ Ops →
    IsFragmentConcept ConceptName Role (.alc Ops) C →
    IsFragmentConcept ConceptName Role (.alc Ops) (BranchingConcept.existsFinally C)
  | alwaysAlc {Ops C} : TemporalOp.ag ∈ Ops →
    IsFragmentConcept ConceptName Role (.alc Ops) C →
    IsFragmentConcept ConceptName Role (.alc Ops) (BranchingConcept.forallGlobally C)
  | eventuallyAlc {Ops C} : TemporalOp.af ∈ Ops →
    IsFragmentConcept ConceptName Role (.alc Ops) C →
    IsFragmentConcept ConceptName Role (.alc Ops) (BranchingConcept.forallFinally C)
  | globallyStrictAlc {Ops C} : TemporalOp.egStrict ∈ Ops →
    IsFragmentConcept ConceptName Role (.alc Ops) C →
    IsFragmentConcept ConceptName Role (.alc Ops) (BranchingConcept.existsGloballyStrict C)
  | untilStrictAlc {Ops C D} : TemporalOp.euStrict ∈ Ops →
    IsFragmentConcept ConceptName Role (.alc Ops) C →
    IsFragmentConcept ConceptName Role (.alc Ops) D →
    IsFragmentConcept ConceptName Role (.alc Ops) (BranchingConcept.existsUntilStrict C D)
  | finallyStrictAlc {Ops C} : TemporalOp.efStrict ∈ Ops →
    IsFragmentConcept ConceptName Role (.alc Ops) C →
    IsFragmentConcept ConceptName Role (.alc Ops) (BranchingConcept.existsFinallyStrict C)
  | alwaysStrictAlc {Ops C} : TemporalOp.agStrict ∈ Ops →
    IsFragmentConcept ConceptName Role (.alc Ops) C →
    IsFragmentConcept ConceptName Role (.alc Ops) (BranchingConcept.forallGloballyStrict C)

/-- **Concepts of branching-time ALC and EL.** Fix countably infinite sets of concept names
`ConceptName` and role names `Role`, with the roles partitioned by `isRigid` into countably
infinite rigid (`isRigid r = true`) and local (`isRigid r = false`) names. A `CTL_ALC` concept
(`BranchingConcept`) is generated by `⊤`, concept names `A`, negation `¬C`, conjunction `C ⊓ D`,
existential role restriction `∃r.C`, and the CTL existential constructors `EX C`, `EG C` and
`E[C U D]`. Abbreviations: `⊥ = ¬⊤`, disjunction `¬(¬C ⊓ ¬D)`, universal restriction
`∀r.C = ¬∃r.¬C`, `EF C = E[⊤ U C]`, `AG C = ¬EF ¬C` and, with the source's definition,
`AF C = ¬EG ¬C`; existential until is primitive while universal until is the abbreviation
`A[C U D] = ¬E[¬D U (¬C ⊓ ¬D)] ⊓ ¬EG ¬D` (`forallUntil`). The strict versions of existential
until and `EG` apply `EX` before the non-strict operator: `EG^< C = EX EG C` and
`E[C U^< D] = EX E[C U D]`, with the derived strict eventually `EF^< C = EX EF C`; separately,
`AG^< C = ¬EF^< ¬C`. The `EF`/`AG` abbreviations follow `Cslib.CTL.Formula.existsFinally` and
`Cslib.CTL.Formula.forallGlobally`; `AF` uses the source's `¬EG¬` form rather than the linked CTL
grammar's `A[⊤ U ·]`, and universal until uses the source's formula rather than that grammar's
primitive `forallUntil`. In a fragment, the superscript lists its only temporal constructors,
possibly an operator that is an abbreviation in full `CTL_ALC`: `Fragment.full` is full `CTL_ALC`,
`Fragment.alc Ops` keeps the ALC Boolean and role constructors with only the selected temporal
operators `Ops`, and in `CTL_EL` fragments (`Fragment.el Ops`) concepts use only names, `⊤`,
conjunction, existential restriction and the selected operators `Ops` as primitives, each with the
source's meaning, with no negation, disjunction or universal restriction. In `Fragment.el`,
selected operators that are abbreviations in full `CTL_ALC` are represented by their abbreviation
terms, so `.not` appears only inside those encodings. `branchingTimeConcepts f` is the set of
concepts of fragment `f`: those generated by its constructors.

Sources: V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, "Lightweight Description Logics and
Branching Time: a Troublesome Marriage," KR 2014, AAAI Press,
https://www.informatik.uni-bremen.de/tdki/research/papers/2014/GJS-KR14.pdf, pp. 2-5. -/
public def_wanted branchingTimeConcepts (ConceptName : Type u) (Role : Type v)
    [Countable ConceptName] [Infinite ConceptName]
    [Countable Role] [Infinite Role]
    (isRigid : Role → Bool)
    [Countable { r : Role // isRigid r = true }]
    [Infinite { r : Role // isRigid r = true }]
    [Countable { r : Role // isRigid r = false }]
    [Infinite { r : Role // isRigid r = false }]
    (f : Fragment) :
    { S : Set (BranchingConcept ConceptName Role) //
      ∀ C, C ∈ S ↔ IsFragmentConcept ConceptName Role f C }

end MathlibExt.Logic.BranchingTimeConceptsWanted
