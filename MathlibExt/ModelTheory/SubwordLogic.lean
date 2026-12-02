/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Semantics
public import Mathlib.Data.List.Basic

/-!
# First-order logic of the subword ordering

The words over an alphabet `A` are `List A`, ordered by the scattered subword relation
`List.Sublist`. The pure language has this relation and logical equality; the basic language
adds a constant for every word. The truth problem for a fixed alphabet is membership in the
complete theory of the word structure for that alphabet.

We use named-variable surface formulas so that the finite-variable fragment counts distinct
names, not binder depth or numbers of occurrences. Translation uses Mathlib's terms and
bounded formulas. The alternation fragments are defined on the surface syntax, without
requiring prenex form.

See [Karandikar and Schnoebelen, §2][subword] for the structures and fragments. The hierarchy
here uses the convention that `Σ₁` is existential and `Π₁` is universal: switching quantifier
kind consumes one level and is allowed only at levels at least two. We do not formalize any
decidability or complexity result.

[subword]: https://arxiv.org/abs/1510.03994v1
-/

@[expose] public section

namespace FirstOrder.SubwordLogic

universe u v

/-- The sole nonlogical predicate, the binary subword ordering. -/
inductive SubwordRelation : Nat → Type
  | below : SubwordRelation 2

/-- The word language with constant names `C` and no positive-arity function symbols. -/
def language (C : Type u) : Language.{u, 0} where
  Functions
    | 0 => C
    | _ + 1 => PEmpty
  Relations := SubwordRelation

/-- The pure language has no constant names. -/
abbrev pureLanguage : Language.{0, 0} := language Empty

/-- The basic language has a separate constant name for each word. -/
abbrev basicLanguage (A : Type u) : Language.{u, 0} := language (List A)

/-- The word structure over `A`, with each constant given its indicated word and the
binary predicate interpreted by scattered subword inclusion (not by substring inclusion). -/
abbrev wordStructure {C : Type u} {A : Type v} (constants : C → List A) :
    (language C).Structure (List A) where
  funMap := fun {n} => match n with
    | 0 => fun c _ => constants c
    | _ + 1 => fun c => PEmpty.elim c
  RelMap := fun r xs => match r with
    | .below => List.Sublist (xs 0) (xs 1)

/-- The pure truth problem at alphabet `A`, expressed as the set of true sentences. -/
def pureTruth (A : Type u) : pureLanguage.Theory :=
  letI : pureLanguage.Structure (List A) := wordStructure (Empty.elim : Empty → List A)
  pureLanguage.completeTheory (List A)

/-- The basic truth problem at alphabet `A`, with each word constant interpreted by itself. -/
def basicTruth (A : Type u) : (basicLanguage A).Theory :=
  letI : (basicLanguage A).Structure (List A) := wordStructure (id : List A → List A)
  (basicLanguage A).completeTheory (List A)

/-- Surface syntax over a first-order language `L` with variable names in `V`.
Different binders can use the same name; the nearest binder of the name binds an occurrence. -/
inductive NamedFormula (L : Language.{u, v}) (V : Type*) where
  | equal : L.Term V → L.Term V → NamedFormula L V
  | rel {arity : Nat} : L.Relations arity → (Fin arity → L.Term V) → NamedFormula L V
  | neg : NamedFormula L V → NamedFormula L V
  | and : NamedFormula L V → NamedFormula L V → NamedFormula L V
  | ex : V → NamedFormula L V → NamedFormula L V
  | all : V → NamedFormula L V → NamedFormula L V

namespace NamedFormula

variable {L : Language.{u, v}} {V : Type*}

/-- Turn the free occurrences of `x` into one newly bound slot, keeping other names free. -/
def bindName [DecidableEq V] (x : V) (φ : L.Formula V) : L.BoundedFormula V 1 :=
  @Language.BoundedFormula.relabel L V V 1
    (fun y => if y = x then Sum.inr 0 else Sum.inl y) 0 φ

/-- Translate named syntax to Mathlib's first-order formula type. Quantification relabels
only the selected free name; existing deeper bound slots are shifted by Mathlib's relabeling. -/
def toFormula [DecidableEq V] : NamedFormula L V → L.Formula V
  | .equal a b => a.equal b
  | .rel r ts => r.formula ts
  | .neg φ => φ.toFormula.not
  | .and φ ψ => φ.toFormula ⊓ ψ.toFormula
  | .ex x φ => (bindName x φ.toFormula).ex
  | .all x φ => (bindName x φ.toFormula).all

/-- All variable names occurring in a surface formula, including binder names, counted
without multiplicity. In particular, rebinding a name does not add a new name. -/
def names [DecidableEq V] : NamedFormula L V → Finset V
  | .equal a b => a.varFinset ∪ b.varFinset
  | .rel _ ts => Finset.univ.biUnion fun i => (ts i).varFinset
  | .neg φ => φ.names
  | .and φ ψ => φ.names ∪ ψ.names
  | .ex x φ | .all x φ => insert x φ.names

/-- Membership in the fragment `FOⁿ`: the formula uses at most `n` distinct variable names. -/
def IsFiniteVariable [DecidableEq V] (n : Nat) (φ : NamedFormula L V) : Prop :=
  φ.names.card ≤ n

/-- The initial polarity of a quantifier alternation fragment. -/
inductive Prefix
  | sigma
  | pi

/-- Exchange the existential and universal fragments, as negation does. -/
def Prefix.dual : Prefix → Prefix
  | .sigma => .pi
  | .pi => .sigma

/-- Membership of a formula in the nonprenex alternation fragment `Σₙ` or `Πₙ`.

Atomic formulas belong to both fragments at every level. Negation exchanges the fragments at the
same level; conjunction requires both conjuncts to belong to the indicated fragment.
An existential quantifier in `Σₙ` or a universal quantifier in `Πₙ` requires `0 < n` and a body in
the same fragment and level. An opposite-kind quantifier requires `2 ≤ n` and a body in the other
fragment at level `n - 1`. This last bound is the convention of the planned page, in place of the
printed `0 < n` for the opposite-kind clause in Karandikar and Schnoebelen, §2. In particular,
level zero is quantifier-free. At level one, a quantifier must match the polarity at its
occurrence. -/
def InFragment : NamedFormula L V → Prefix → Nat → Prop
  | .equal _ _, _, _ | .rel _ _, _, _ => True
  | .neg φ, s, n => φ.InFragment s.dual n
  | .and φ ψ, s, n => φ.InFragment s n ∧ ψ.InFragment s n
  | .ex _ φ, .sigma, n => 0 < n ∧ φ.InFragment .sigma n
  | .ex _ φ, .pi, n => 2 ≤ n ∧ φ.InFragment .sigma (n - 1)
  | .all _ φ, .pi, n => 0 < n ∧ φ.InFragment .pi n
  | .all _ φ, .sigma, n => 2 ≤ n ∧ φ.InFragment .pi (n - 1)

end NamedFormula

end FirstOrder.SubwordLogic
