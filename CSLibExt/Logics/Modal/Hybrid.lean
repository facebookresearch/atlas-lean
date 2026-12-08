/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Data.Set.Insert
public import Mathlib.Order.Defs.Unbundled

@[expose] public section

/-!
# Hybrid modal logic with two boxes and nominals

The hybrid language has two independent necessity operators and two kinds of atomic formula:
ordinary variables and nominals. A nominal names one world; distinct nominals may name the same
world. Substitution replaces variables, not nominals. We prove the semantic substitution lemma
and recover the ordinary one-box Kripke semantics on the embedded fragment.

`K` is validity over all two-relation frames, and `K45` restricts to frames with a transitive
first relation and a total second relation. In the latter class the second box quantifies over
all worlds. This module does not address the complexity of satisfiability.

## Sources

- Frank Wolter and Michael Zakharyaschev, *Undecidability of the unification and admissibility
  problems for modal and description logics*, arXiv:cs/0609052v1, §4, pp. 11–12.
-/

namespace Cslib.Modal.Hybrid

universe u v w

/-- Hybrid formulas over propositional variables `Atom` and world names `Nominal`.
The Boolean primitives are falsity and implication. -/
inductive Formula (Atom : Type u) (Nominal : Type v) : Type (max u v) where
  /-- An ordinary variable, whose extension can be any set of worlds. -/
  | atom : Atom → Formula Atom Nominal
  /-- A nominal, true at exactly one world. -/
  | nominal : Nominal → Formula Atom Nominal
  /-- Falsity. -/
  | bot : Formula Atom Nominal
  /-- Boolean implication. -/
  | imp : Formula Atom Nominal → Formula Atom Nominal → Formula Atom Nominal
  /-- Necessity for the first relation. -/
  | box : Formula Atom Nominal → Formula Atom Nominal
  /-- Necessity for the second relation. -/
  | boxH : Formula Atom Nominal → Formula Atom Nominal
  deriving DecidableEq, Repr

/-- The language $\mathcal H_2$ with countably many variables and countably many nominals. -/
abbrev H₂ := Formula ℕ ℕ

namespace Formula

variable {Atom : Type u} {Nominal : Type v}

/-- Boolean negation. -/
def neg (p : Formula Atom Nominal) : Formula Atom Nominal := .imp p .bot

/-- Possibility for the first relation. -/
def dia (p : Formula Atom Nominal) : Formula Atom Nominal := (box p.neg).neg

/-- Possibility for the second relation. -/
def diaH (p : Formula Atom Nominal) : Formula Atom Nominal := (boxH p.neg).neg

/-- Simultaneously replace every ordinary variable, leaving nominals and both operators fixed. -/
def subst (σ : Atom → Formula Atom Nominal) : Formula Atom Nominal → Formula Atom Nominal
  | .atom a => σ a
  | .nominal i => .nominal i
  | .bot => .bot
  | .imp p q => .imp (subst σ p) (subst σ q)
  | .box p => .box (subst σ p)
  | .boxH p => .boxH (subst σ p)

/-- Ordinary modal formulas embed without using nominals or the second box. -/
def ofModal : Modal.Formula Atom → Formula Atom Nominal
  | .atom a => .atom a
  | .bot => .bot
  | .imp p q => .imp (ofModal p) (ofModal q)
  | .box p => .box (ofModal p)

end Formula

/-- A nonempty two-relation frame. Neither accessibility relation constrains the other. -/
structure Frame (World : Type w) where
  /-- The carrier has at least one world. -/
  nonempty_world : Nonempty World
  /-- The relation for the ordinary box. -/
  rel : World → World → Prop
  /-- The separate relation for the second box. -/
  relH : World → World → Prop

/-- The frames defining $\mathbf{K}_{\mathcal H_2}\oplus 45$: the first relation is transitive
and the second is total. -/
def Frame.IsK45 {World : Type w} (F : Frame World) : Prop :=
  IsTrans World F.rel ∧ ∀ x y, F.relH x y

/-- A hybrid model assigns arbitrary truth sets to variables and one world to each nominal. -/
structure Model (World : Type w) (Atom : Type u) (Nominal : Type v) where
  /-- The two-relation frame. -/
  frame : Frame World
  /-- Truth of an ordinary variable at a world. -/
  valuation : World → Atom → Prop
  /-- The unique world named by each nominal. This map need not be injective. -/
  name : Nominal → World

namespace Model

variable {World : Type w} {Atom : Type u} {Nominal : Type v}

/-- Truth of a hybrid formula at a world of the model. -/
def Satisfies (M : Model World Atom Nominal) (x : World) : Formula Atom Nominal → Prop
  | .atom a => M.valuation x a
  | .nominal i => x = M.name i
  | .bot => False
  | .imp p q => M.Satisfies x p → M.Satisfies x q
  | .box p => ∀ y, M.frame.rel x y → M.Satisfies y p
  | .boxH p => ∀ y, M.frame.relH x y → M.Satisfies y p

/-- A nominal holds everywhere in its singleton valuation, and nowhere else. -/
theorem satisfies_nominal_iff_singleton (M : Model World Atom Nominal)
    (x : World) (i : Nominal) :
    M.Satisfies x (.nominal i) ↔ ({x} : Set World) = {M.name i} :=
  Set.singleton_eq_singleton_iff.symm

/-- On a total second relation, its box is a universal modality. -/
theorem satisfies_boxH_iff_of_total (M : Model World Atom Nominal)
    (h : ∀ x y, M.frame.relH x y) (x : World) (p : Formula Atom Nominal) :
    M.Satisfies x (.boxH p) ↔ ∀ y, M.Satisfies y p :=
  ⟨fun hp y ↦ hp y (h x y), fun hp y _ ↦ hp y⟩

/-- Validity at every point of this model. -/
def Valid (M : Model World Atom Nominal) (p : Formula Atom Nominal) : Prop :=
  ∀ x, M.Satisfies x p

/-- Forget the second relation and the nominal valuation. -/
def toKripke (M : Model World Atom Nominal) : Modal.KripkeModel World Atom where
  nonempty_world := M.frame.nonempty_world
  rel := M.frame.rel
  valuation := M.valuation

/-- The embedding agrees with ordinary Kripke truth at every world. -/
@[simp]
theorem satisfies_ofModal (M : Model World Atom Nominal) (x : World) (p : Modal.Formula Atom) :
    M.Satisfies x (Formula.ofModal p) ↔ M.toKripke.Satisfies x p := by
  induction p generalizing x <;> simp [Formula.ofModal, Satisfies, toKripke,
    Modal.KripkeModel.Satisfies, *]

/-- Interpret each ordinary variable by the truth set of its replacement; preserve names and
both accessibility relations. -/
def revalue (M : Model World Atom Nominal) (σ : Atom → Formula Atom Nominal) :
    Model World Atom Nominal :=
  { M with valuation := fun x a ↦ M.Satisfies x (σ a) }

/-- Evaluating a substitution is exactly evaluation under its induced valuation. -/
theorem satisfies_subst (M : Model World Atom Nominal) (σ : Atom → Formula Atom Nominal)
    (x : World) (p : Formula Atom Nominal) :
    M.Satisfies x (p.subst σ) ↔ (M.revalue σ).Satisfies x p := by
  induction p generalizing x <;> simp [Formula.subst, Satisfies, revalue, *]

/-- In a transitive first relation, an ordinary box implies its iteration. -/
theorem valid_four (M : Model World Atom Nominal) (h : IsTrans World M.frame.rel)
    (p : Formula Atom Nominal) : M.Valid (.imp (.box p) (.box (.box p))) :=
  fun x hp y hxy z hyz ↦ hp z (h.trans x y z hxy hyz)

end Model

/-- $\mathbf{K}_{\mathcal H_2}$: formulas valid on all two-relation frames over worlds in
universe `w`. Equivalently they hold at every point under every hybrid valuation. -/
def K : Set H₂ :=
  {p | ∀ (World : Type w) (M : Model World ℕ ℕ), M.Valid p}

/-- $\mathbf{K}_{\mathcal H_2}\oplus 45$: validity over frames satisfying `Frame.IsK45`.
The universe parameter `w` has the same meaning as in `K`. -/
def K45 : Set H₂ :=
  {p | ∀ (World : Type w) (M : Model World ℕ ℕ), M.frame.IsK45 → M.Valid p}

/-- Restricting the frame class preserves every validity of the unrestricted logic. -/
theorem K_subset_K45 : K.{w} ⊆ K45.{w} := by
  intro p hp World M _
  exact hp World M

/-- Transfer from the second box to the first is valid in the restricted logic. -/
theorem imp_boxH_box_mem_K45 (p : H₂) : Formula.imp (.boxH p) (.box p) ∈ K45.{w} :=
  fun _ M h x hp y _ ↦ (M.satisfies_boxH_iff_of_total h.2 x p).mp hp y

end Cslib.Modal.Hybrid
