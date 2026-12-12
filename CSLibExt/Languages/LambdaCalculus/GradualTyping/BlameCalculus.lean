/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.GradualTyping.Syntax

/-!
# The blame calculus subtyping relations

This module records the type grammar, compatibility, ground types, entailment interface, and the
four subtyping judgments from Wadler and Findler's blame calculus. Refinement predicates are
indexed by their base type, so an element of `Predicate B` represents a closed Boolean term with
one free variable of type `B`. The semantic entailment judgment is a parameter because it depends
on the term language, casts, and reduction relation.

## References

* Philip Wadler and Robert Bruce Findler, *Well-typed programs can't be blamed*, ESOP 2009,
  Section 3.3 and Figure 5.
-/

universe u v

public section

namespace Cslib.Languages.LambdaCalculus.BlameCalculus

/-- Types of the blame calculus: base, function, dynamic, and refinement types. The family
`Predicate B` represents well-formed Boolean predicates with one free variable of base type `B`. -/
inductive Ty (Base : Type u) (Predicate : Base → Type v) where
  | base (B : Base)
  | arrow (domain codomain : Ty Base Predicate)
  | dynamic
  | refine (B : Base) (predicate : Predicate B)

/-- Ground types are base types and the function type `Dyn → Dyn`. -/
inductive IsGround {Base : Type u} {Predicate : Base → Type v} :
    Ty Base Predicate → Prop where
  | base (B : Base) : IsGround (.base B)
  | dynamicArrow : IsGround (.arrow .dynamic .dynamic)

/-- Compatibility is the least symmetric relation that relates equal base types, relates `Dyn`
to every type, acts componentwise on function types, and treats a refinement type like its base. -/
inductive Compatible {Base : Type u} {Predicate : Base → Type v} :
    Ty Base Predicate → Ty Base Predicate → Prop where
  | base (B : Base) : Compatible (.base B) (.base B)
  | dynamicLeft (T : Ty Base Predicate) : Compatible .dynamic T
  | dynamicRight (S : Ty Base Predicate) : Compatible S .dynamic
  | arrow {S T S' T' : Ty Base Predicate} :
      Compatible S S' → Compatible T T' → Compatible (.arrow S T) (.arrow S' T')
  | refineLeft {B : Base} (predicate : Predicate B) {T : Ty Base Predicate} :
      Compatible (.base B) T → Compatible (.refine B predicate) T
  | refineRight {B : Base} (predicate : Predicate B) {S : Ty Base Predicate} :
      Compatible S (.base B) → Compatible S (.refine B predicate)

namespace Compatible

/-- Compatibility is reflexive. -/
theorem refl {Base : Type u} {Predicate : Base → Type v} (T : Ty Base Predicate) :
    Compatible T T := by
  induction T with
  | base B => exact .base B
  | arrow S T hS hT => exact .arrow hS hT
  | dynamic => exact .dynamicLeft .dynamic
  | refine B predicate =>
      exact .refineLeft predicate (.refineRight predicate (.base B))

/-- Compatibility is symmetric. -/
theorem symm {Base : Type u} {Predicate : Base → Type v} {S T : Ty Base Predicate}
    (h : Compatible S T) : Compatible T S := by
  induction h with
  | base B => exact .base B
  | dynamicLeft T => exact .dynamicRight T
  | dynamicRight S => exact .dynamicLeft S
  | arrow _ _ hS hT => exact .arrow hS hT
  | refineLeft predicate _ h => exact .refineRight predicate h
  | refineRight predicate _ h => exact .refineLeft predicate h

/-- Compatibility is not transitive when there is a base type. -/
theorem not_transitive {Base : Type u} {Predicate : Base → Type v} (B : Base) :
    ¬ (∀ {S T U : Ty Base Predicate}, Compatible S T → Compatible T U → Compatible S U) := by
  intro h
  have impossible : Compatible (.base B) (.arrow (.base B) (.base B)) :=
    h (.dynamicRight (.base B)) (.dynamicLeft (.arrow (.base B) (.base B)))
  cases impossible

end Compatible

/-- The four blame-calculus subtyping judgments. -/
inductive Mode where
  | ordinary
  | positive
  | negative
  | naive
  deriving DecidableEq

/-- The semantic entailment judgment used when entering a refinement type. `entails S B predicate`
represents `x : B ⇐ S ⊨ predicate`: every successful cast of a value of `S` to `B` satisfies the
predicate. -/
abbrev Entailment (Base : Type u) (Predicate : Base → Type v) :=
  Ty Base Predicate → (B : Base) → Predicate B → Prop

/-- **Blame-calculus subtyping.** `Subtype entails mode S T` simultaneously defines ordinary,
positive, negative, and naive subtyping. It is the least reflexive and transitive family closed
under the rules in Wadler and Findler, Figure 5:

* ordinary functions are contravariant in their domain and covariant in their codomain;
* positive and negative function subtyping swap modes in the domain;
* naive function subtyping is covariant in both positions;
* ordinary subtypes of ground types are ordinary subtypes of `Dyn`;
* every type is a positive and naive subtype of `Dyn`, while `Dyn` is a negative subtype of every
  type, and a negative subtype of a ground type is a negative subtype of every type;
* a refinement is a subtype of anything its base type is a subtype of; entering a refinement uses
  entailment for ordinary, positive, and naive subtyping, but not for negative subtyping.

The reflexive-transitive closure is extensionally the source judgment by Proposition 3. -/
inductive Subtype {Base : Type u} {Predicate : Base → Type v}
    (entails : Entailment Base Predicate) :
    Mode → Ty Base Predicate → Ty Base Predicate → Prop where
  | refl (mode : Mode) (T : Ty Base Predicate) : Subtype entails mode T T
  | trans {mode : Mode} {S T U : Ty Base Predicate} :
      Subtype entails mode S T → Subtype entails mode T U → Subtype entails mode S U
  | ordinaryGround {S G : Ty Base Predicate} :
      Subtype entails .ordinary S G → IsGround G → Subtype entails .ordinary S .dynamic
  | positiveDynamic (S : Ty Base Predicate) : Subtype entails .positive S .dynamic
  | negativeDynamic (T : Ty Base Predicate) : Subtype entails .negative .dynamic T
  | negativeGround {S G T : Ty Base Predicate} :
      Subtype entails .negative S G → IsGround G → Subtype entails .negative S T
  | naiveDynamic (S : Ty Base Predicate) : Subtype entails .naive S .dynamic
  | ordinaryArrow {S T S' T' : Ty Base Predicate} :
      Subtype entails .ordinary S' S → Subtype entails .ordinary T T' →
        Subtype entails .ordinary (.arrow S T) (.arrow S' T')
  | positiveArrow {S T S' T' : Ty Base Predicate} :
      Subtype entails .negative S' S → Subtype entails .positive T T' →
        Subtype entails .positive (.arrow S T) (.arrow S' T')
  | negativeArrow {S T S' T' : Ty Base Predicate} :
      Subtype entails .positive S' S → Subtype entails .negative T T' →
        Subtype entails .negative (.arrow S T) (.arrow S' T')
  | naiveArrow {S T S' T' : Ty Base Predicate} :
      Subtype entails .naive S S' → Subtype entails .naive T T' →
        Subtype entails .naive (.arrow S T) (.arrow S' T')
  | refineLeft {mode : Mode} {B : Base} {predicate : Predicate B}
      {T : Ty Base Predicate} :
      Subtype entails mode (.base B) T → Subtype entails mode (.refine B predicate) T
  | ordinaryRefineRight {S : Ty Base Predicate} {B : Base} {predicate : Predicate B} :
      Subtype entails .ordinary S (.base B) → entails S B predicate →
        Subtype entails .ordinary S (.refine B predicate)
  | positiveRefineRight {S : Ty Base Predicate} {B : Base} {predicate : Predicate B} :
      Subtype entails .positive S (.base B) → entails S B predicate →
        Subtype entails .positive S (.refine B predicate)
  | negativeRefineRight {S : Ty Base Predicate} {B : Base} {predicate : Predicate B} :
      Subtype entails .negative S (.base B) →
        Subtype entails .negative S (.refine B predicate)
  | naiveRefineRight {S : Ty Base Predicate} {B : Base} {predicate : Predicate B} :
      Subtype entails .naive S (.base B) → entails S B predicate →
        Subtype entails .naive S (.refine B predicate)

namespace Subtype

/-- Every blame-calculus type is a subtype of itself in each mode. -/
theorem reflexive {Base : Type u} {Predicate : Base → Type v}
    (entails : Entailment Base Predicate) (mode : Mode) (T : Ty Base Predicate) :
    Subtype entails mode T T :=
  .refl mode T

/-- Each blame-calculus subtyping mode is transitive. -/
theorem transitive {Base : Type u} {Predicate : Base → Type v}
    {entails : Entailment Base Predicate} {mode : Mode} {S T U : Ty Base Predicate}
    (hST : Subtype entails mode S T) (hTU : Subtype entails mode T U) :
    Subtype entails mode S U :=
  .trans hST hTU

end Subtype

end Cslib.Languages.LambdaCalculus.BlameCalculus
