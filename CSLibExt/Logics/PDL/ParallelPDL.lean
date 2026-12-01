/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.PDL.Basic

/-!
# Propositional dynamic logic with parallel composition

The programs of PRSPDL include parallel composition, component recovery and component storage,
but not nondeterministic choice. A state can decompose in several ways, and two components
can compose to several states. Parallel composition finds a decomposition of the source,
runs each program on its own component, and composes the two results to obtain the target.

The semantics interprets a program in ordinary PDL with relations as atomic labels. This
reuses the interpretation of tests, sequential composition, iteration, and boxes.

See [Rybakov and Shkatov, §2](https://arxiv.org/abs/1901.06407v1).
-/

@[expose] public section

namespace Cslib.PDL.Parallel

universe u v

/-- A separated model has a nonempty carrier and a set of possible compositions for each
ordered pair of component states, in addition to the ordinary PDL relations and valuation. -/
structure Model (W Atom Label : Type*) where
  /-- The relations for atomic labels and the valuation. -/
  base : PDL.Model W Atom Label
  /-- The states that can be composed from the given left and right states, respectively. -/
  compose : W → W → Set W
  /-- The set of states is nonempty. -/
  nonempty_world : Nonempty W

mutual

/-- Formulas of propositional dynamic logic with parallel composition. -/
inductive Formula (Atom : Type u) (Label : Type v) where
  | atom (a : Atom) : Formula Atom Label
  | bot : Formula Atom Label
  | imp (φ ψ : Formula Atom Label) : Formula Atom Label
  | box (α : Program Atom Label) (φ : Formula Atom Label) : Formula Atom Label

/-- Programs with parallel composition, first and second recovery and storage, but no choice. -/
inductive Program (Atom : Type u) (Label : Type v) where
  | atomic (a : Label) : Program Atom Label
  | recoverLeft : Program Atom Label
  | recoverRight : Program Atom Label
  | storeLeft : Program Atom Label
  | storeRight : Program Atom Label
  | test (φ : Formula Atom Label) : Program Atom Label
  | seq (α β : Program Atom Label) : Program Atom Label
  | parallel (α β : Program Atom Label) : Program Atom Label
  | star (α : Program Atom Label) : Program Atom Label

end

variable {W Atom Label : Type*}

/-- The PDL model on the same states and valuation with each relation naming itself. -/
def Model.toRelModel (M : Model W Atom Label) : PDL.Model W Atom (W → W → Prop) where
  rel := id
  valuation := M.base.valuation

mutual

/-- Interpret a parallel-PDL formula as a PDL formula in the relation-labeled model. -/
def Formula.toPDL (M : Model W Atom Label) : Formula Atom Label →
    PDL.Formula Atom (W → W → Prop)
  | .atom a => .atom a
  | .bot => .bot
  | .imp φ ψ => .imp (Formula.toPDL M φ) (Formula.toPDL M ψ)
  | .box α φ => .box (α.toPDL M) (Formula.toPDL M φ)
termination_by structural φ => φ

/-- Interpret a program in PDL using a relational label for each recovery, storage and
parallel step. Recovery selects the indicated component of the source; storage places the
source in the indicated component of the target. A parallel step relates compositions of
sources and compositions of their respective program results. -/
def Program.toPDL (M : Model W Atom Label) : Program Atom Label →
    PDL.Program Atom (W → W → Prop)
  | .atomic a => .atomic (M.base.rel a)
  | .recoverLeft => .atomic (fun s t ↦ ∃ x, s ∈ M.compose t x)
  | .recoverRight => .atomic (fun s t ↦ ∃ x, s ∈ M.compose x t)
  | .storeLeft => .atomic (fun s t ↦ ∃ x, t ∈ M.compose s x)
  | .storeRight => .atomic (fun s t ↦ ∃ x, t ∈ M.compose x s)
  | .test φ => .test (φ.toPDL M)
  | .seq α β => .seq (Program.toPDL M α) (Program.toPDL M β)
  | .parallel α β => .atomic (fun s t ↦ ∃ x₁ x₂ y₁ y₂,
      s ∈ M.compose x₁ x₂ ∧ t ∈ M.compose y₁ y₂ ∧
        PDL.ProgRel M.toRelModel (Program.toPDL M α) x₁ y₁ ∧
          PDL.ProgRel M.toRelModel (Program.toPDL M β) x₂ y₂)
  | .star α => .star (Program.toPDL M α)
termination_by structural α => α

end

/-- The binary relation denoted by a program in a separated model. -/
def ProgRel (M : Model W Atom Label) (α : Program Atom Label) : W → W → Prop :=
  PDL.ProgRel M.toRelModel (α.toPDL M)

/-- A formula is satisfied at a state if its PDL interpretation is satisfied there in the
relation-labeled model. A box requires truth at every result of its program. -/
def Sat (M : Model W Atom Label) (φ : Formula Atom Label) (w : W) : Prop :=
  PDL.Sat M.toRelModel (φ.toPDL M) w

/-- Parallel composition runs the left and right programs on corresponding components of
a source decomposition, and recomposes their results to obtain the target. -/
theorem progRel_parallel_iff (M : Model W Atom Label) (α β : Program Atom Label) (s t : W) :
    ProgRel M (.parallel α β) s t ↔ ∃ x₁ x₂ y₁ y₂,
      s ∈ M.compose x₁ x₂ ∧ t ∈ M.compose y₁ y₂ ∧ ProgRel M α x₁ y₁ ∧ ProgRel M β x₂ y₂ :=
  Iff.rfl

/-- Left component storage is the converse of left component recovery. -/
theorem progRel_storeLeft_iff (M : Model W Atom Label) (s t : W) :
    ProgRel M .storeLeft s t ↔ ProgRel M .recoverLeft t s :=
  Iff.rfl

/-- Right component storage is the converse of right component recovery. -/
theorem progRel_storeRight_iff (M : Model W Atom Label) (s t : W) :
    ProgRel M .storeRight s t ↔ ProgRel M .recoverRight t s :=
  Iff.rfl

mutual

/-- A formula is variable-free if it contains no atoms, including inside program tests. -/
def Formula.VariableFree : Formula Atom Label → Prop
  | .atom _ => False
  | .bot => True
  | .imp φ ψ => Formula.VariableFree φ ∧ Formula.VariableFree ψ
  | .box α φ => α.VariableFree ∧ Formula.VariableFree φ
termination_by structural φ => φ

/-- A program is variable-free if every formula inside it is variable-free. Atomic program
labels are allowed; only propositional atoms in formulas are excluded. -/
def Program.VariableFree : Program Atom Label → Prop
  | .atomic _ | .recoverLeft | .recoverRight | .storeLeft | .storeRight => True
  | .test φ => φ.VariableFree
  | .seq α β | .parallel α β => Program.VariableFree α ∧ Program.VariableFree β
  | .star α => Program.VariableFree α
termination_by structural α => α

end

/-- A formula is satisfiable if it holds at a state of a separated model. The state carrier
lies in the maximum of the atom and program label universes. -/
def Satisfiable {Atom : Type u} {Label : Type v} (φ : Formula Atom Label) : Prop :=
  ∃ (V : Type (max u v)) (M : Model V Atom Label) (w : V), Sat M φ w

/-- A formula is valid if it holds at every state in every separated model with carrier in
the maximum of the atom and program label universes. -/
def Valid {Atom : Type u} {Label : Type v} (φ : Formula Atom Label) : Prop :=
  ∀ (V : Type (max u v)) (M : Model V Atom Label) (w : V), Sat M φ w

end Cslib.PDL.Parallel
