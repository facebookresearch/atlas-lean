/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.PDL.Basic

/-!
# Converse propositional dynamic logic

Converse PDL uses two literals for each atomic action, one forward and one backward. The
backward literal reverses the action's accessibility relation. The program combinators and
formula constructors are those of PDL.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.PDL.Converse

universe u v w

/-- Converse-PDL formulas over `Atom` and `Label`: propositional atoms, falsity, implication
and boxes, using forward and backward atomic action literals in programs. The Boolean basis
and the definition of diamonds are those of `PDL.Formula`. -/
abbrev Formula (Atom : Type v) (Label : Type w) := PDL.Formula Atom (Label ⊕ Label)

/-- Converse-PDL programs: forward and backward atomic action literals, sequencing, choice,
iteration and tests. The grammar has no converse constructor on compound programs. -/
abbrev Program (Atom : Type v) (Label : Type w) := PDL.Program Atom (Label ⊕ Label)

/-- The forward literal for atomic action `a`. -/
abbrev Program.forward {Atom : Type v} {Label : Type w} (a : Label) : Program Atom Label :=
  .atomic (.inl a)

/-- The backward literal for atomic action `a`. -/
abbrev Program.backward {Atom : Type v} {Label : Type w} (a : Label) : Program Atom Label :=
  .atomic (.inr a)

/-- **Converse-PDL formulas, programs and satisfaction.** Interpret the forward and backward
literals in a PDL model on the same worlds and with the same valuation. The forward literal
for `a` uses `Rₐ`; the backward literal relates `x` to `y` exactly when `Rₐ` relates `y` to `x`.
The model stores only the forward relations.

Source: K. Schild, “A correspondence theory for terminological logics: Preliminary report”,
IJCAI 1991, pp. 466–471, §4, pp. 468–469, https://ijcai.org/proceedings/1991/0070.pdf;
R. Goré and F. Widmann, “Optimal and Cut-Free Tableaux for Propositional Dynamic Logic with
Converse”, IJCAR 2010, pp. 225–239, arXiv:1002.0172v2, Definitions 1 and 9,
https://arxiv.org/pdf/1002.0172v2. The disjoint-sum encoding is derived here. -/
def toPDLModel {World : Type u} {Atom : Type v} {Label : Type w}
    (M : PDL.Model World Atom Label) : PDL.Model World Atom (Label ⊕ Label) where
  rel
    | .inl a => M.rel a
    | .inr a => Function.swap (M.rel a)
  valuation := M.valuation

/-- The binary relation denoted by a converse-PDL program in a model of its forward actions.
Forward and backward literals are interpreted by `toPDLModel`; sequencing, choice, iteration
and tests have the ordinary PDL semantics on those relations. -/
def ProgRel {World : Type u} {Atom : Type v} {Label : Type w}
    (M : PDL.Model World Atom Label) (α : Program Atom Label) : World → World → Prop :=
  PDL.ProgRel (toPDLModel M) α

/-- A converse-PDL formula holds at a world when it holds in the PDL model with the forward
and backward literal relations. In particular a box quantifies over every endpoint of its
program from that world. -/
def Sat {World : Type u} {Atom : Type v} {Label : Type w}
    (M : PDL.Model World Atom Label) (φ : Formula Atom Label) (x : World) : Prop :=
  PDL.Sat (toPDLModel M) φ x

/-- A converse-PDL formula is satisfiable if it holds at a world in some model of forward
actions. The universe of worlds is independent of the atom and label universes.

Source: Goré and Widmann, *Optimal and Cut-Free Tableaux for Propositional Dynamic Logic with
Converse*, arXiv:1002.0172v2, Definition 10, https://arxiv.org/pdf/1002.0172v2. -/
def Satisfiable {Atom : Type v} {Label : Type w} (φ : Formula Atom Label) : Prop :=
  ∃ (World : Type u) (M : PDL.Model World Atom Label) (x : World), Sat M φ x

end Cslib.PDL.Converse
