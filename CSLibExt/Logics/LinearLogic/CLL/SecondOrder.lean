/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Logics.LinearLogic.CLL.Basic

/-!
# Second-order propositions of classical linear logic

The propositions of classical linear logic with second-order quantifiers, as in Wadler's
*Propositions as Sessions* (ICFP 2012), Section 2. They extend the propositions of the cslib
carrier `Cslib.Logic.CLL.Proposition` (atoms and their duals, units, multiplicatives, additives
and exponentials) by propositional variables `X`, their duals `X⊥`, and the quantifiers `∃X.B` and
`∀X.B`, which bind `X` in `B`.

Propositional variables are de Bruijn indices: `tvar i` is the variable bound by the `i`-th
enclosing quantifier, counting from the innermost, and `tvarDual i` is its dual, which is part of
the syntax. The atoms of the cslib carrier stay free names that no quantifier binds.

Duality (`SOProposition.dual`) extends the cslib clauses by `(X)⊥ = X⊥`, `(X⊥)⊥ = X` and
`(∃X.B)⊥ = ∀X.B⊥`, and it is an involution (`dual_dual`). Substitution `B{A/X}` (`subst`, and
`substAt` at a depth under binders) replaces the variable by `A` and its dual by `A⊥`, so duality
preserves substitution, `B{A/X}⊥ = B⊥{A/X}` (`substAt_dual`). `liftAt` shifts the free variables
at or above a cutoff; substitution lifts `A` under each binder, so no variable of `A` is captured,
and lifting and substitution satisfy the usual de Bruijn commutation laws.

The cslib carrier embeds by `ofCLL`, which is injective and commutes with duality. Its image is
exactly the propositions without variables or quantifiers (`isCLL_iff`), and lifting and
substitution fix them. The cslib carrier itself is unchanged.

## References

* P. Wadler, *Propositions as Sessions*, ICFP 2012, Section 2 (propositions, duality and
  substitution).
* J.-Y. Girard, *Linear logic*, Theoretical Computer Science 50, 1987.
-/

@[expose] public section

universe u

namespace Cslib.Logic.CLL.SecondOrder

/-- Second-order propositions of classical linear logic, with de Bruijn propositional
variables. -/
inductive SOProposition (Atom : Type u) : Type u where
  /-- An atom of the cslib carrier: a free name that no quantifier binds. -/
  | atom (x : Atom)
  /-- The dual of an atom. -/
  | atomDual (x : Atom)
  /-- The propositional variable bound by the `i`-th enclosing quantifier, counting from the
  innermost. -/
  | tvar (i : ℕ)
  /-- The dual of the propositional variable `tvar i`. -/
  | tvarDual (i : ℕ)
  /-- The unit of `tensor`. -/
  | one
  /-- The unit of `oplus`. -/
  | zero
  /-- The unit of `with`. -/
  | top
  /-- The unit of `parr`. -/
  | bot
  /-- The multiplicative conjunction connective. -/
  | tensor (a b : SOProposition Atom)
  /-- The multiplicative disjunction connective. -/
  | parr (a b : SOProposition Atom)
  /-- The additive disjunction connective. -/
  | oplus (a b : SOProposition Atom)
  /-- The additive conjunction connective. -/
  | with (a b : SOProposition Atom)
  /-- The "of course" exponential. -/
  | bang (a : SOProposition Atom)
  /-- The "why not" exponential. -/
  | quest (a : SOProposition Atom)
  /-- The existential quantifier `∃X.b`, which binds index `0` in `b`. -/
  | ex (b : SOProposition Atom)
  /-- The universal quantifier `∀X.b`, which binds index `0` in `b`. -/
  | all (b : SOProposition Atom)
deriving DecidableEq

namespace SOProposition

/-- Duality: the cslib clauses, together with `(X)⊥ = X⊥`, `(X⊥)⊥ = X` and
`(∃X.B)⊥ = ∀X.B⊥`. -/
def dual {Atom : Type u} : SOProposition Atom → SOProposition Atom
  | atom x => atomDual x
  | atomDual x => atom x
  | tvar i => tvarDual i
  | tvarDual i => tvar i
  | one => bot
  | bot => one
  | zero => top
  | top => zero
  | tensor a b => parr a.dual b.dual
  | parr a b => tensor a.dual b.dual
  | oplus a b => .with a.dual b.dual
  | .with a b => oplus a.dual b.dual
  | bang a => quest a.dual
  | quest a => bang a.dual
  | ex b => all b.dual
  | all b => ex b.dual

/-- Lifting at cutoff `c`: every free propositional variable with index at least `c` moves up by
one, as when a new quantifier is placed at depth `c`. Under a quantifier the cutoff grows by
one. -/
def liftAt {Atom : Type u} (c : ℕ) : SOProposition Atom → SOProposition Atom
  | atom x => atom x
  | atomDual x => atomDual x
  | tvar i => tvar (if i < c then i else i + 1)
  | tvarDual i => tvarDual (if i < c then i else i + 1)
  | one => one
  | zero => zero
  | top => top
  | bot => bot
  | tensor a b => tensor (a.liftAt c) (b.liftAt c)
  | parr a b => parr (a.liftAt c) (b.liftAt c)
  | oplus a b => oplus (a.liftAt c) (b.liftAt c)
  | .with a b => .with (a.liftAt c) (b.liftAt c)
  | bang a => bang (a.liftAt c)
  | quest a => quest (a.liftAt c)
  | ex b => ex (b.liftAt (c + 1))
  | all b => all (b.liftAt (c + 1))

/-- Substitution at depth `c`: the variable `tvar c` becomes `A`, its dual `tvarDual c` becomes
`A.dual`, and the variables above `c` move down by one, as when the quantifier that binds
`tvar c` is removed. Under a quantifier the depth grows by one and `A` is lifted, so no variable
of `A` is captured. -/
def substAt {Atom : Type u} (c : ℕ) (b A : SOProposition Atom) : SOProposition Atom :=
  match b with
  | atom x => atom x
  | atomDual x => atomDual x
  | tvar i => if i = c then A else tvar (if i < c then i else i - 1)
  | tvarDual i => if i = c then A.dual else tvarDual (if i < c then i else i - 1)
  | one => one
  | zero => zero
  | top => top
  | bot => bot
  | tensor a b => tensor (a.substAt c A) (b.substAt c A)
  | parr a b => parr (a.substAt c A) (b.substAt c A)
  | oplus a b => oplus (a.substAt c A) (b.substAt c A)
  | .with a b => .with (a.substAt c A) (b.substAt c A)
  | bang a => bang (a.substAt c A)
  | quest a => quest (a.substAt c A)
  | ex b => ex (b.substAt (c + 1) (A.liftAt 0))
  | all b => all (b.substAt (c + 1) (A.liftAt 0))

/-- The substitution `B{A/X}` of the source: `b.subst A` is the body `b` of a quantifier `∃X.b`
or `∀X.b` with `A` for `X` and `A.dual` for `X⊥`. -/
def subst {Atom : Type u} (b A : SOProposition Atom) : SOProposition Atom :=
  b.substAt 0 A

/-- Whether the propositional variable at depth `c` occurs, as `tvar c` or `tvarDual c`; under
`k` quantifiers it has index `c + k`. -/
def occursFree {Atom : Type u} (c : ℕ) : SOProposition Atom → Bool
  | atom _ | atomDual _ | one | zero | top | bot => false
  | tvar i | tvarDual i => decide (i = c)
  | tensor a b | parr a b | oplus a b | .with a b => a.occursFree c || b.occursFree c
  | bang a | quest a => a.occursFree c
  | ex b | all b => b.occursFree (c + 1)

/-- The embedding of the cslib carrier: each connective goes to the connective of the same
name. -/
def ofCLL {Atom : Type u} : Cslib.Logic.CLL.Proposition Atom → SOProposition Atom
  | .atom x => atom x
  | .atomDual x => atomDual x
  | .one => one
  | .zero => zero
  | .top => top
  | .bot => bot
  | .tensor a b => tensor (ofCLL a) (ofCLL b)
  | .parr a b => parr (ofCLL a) (ofCLL b)
  | .oplus a b => oplus (ofCLL a) (ofCLL b)
  | .with a b => .with (ofCLL a) (ofCLL b)
  | .bang a => bang (ofCLL a)
  | .quest a => quest (ofCLL a)

/-- A proposition built from the connectives of the cslib carrier only, with no propositional
variable and no quantifier. -/
def IsCLL {Atom : Type u} : SOProposition Atom → Prop
  | atom _ | atomDual _ | one | zero | top | bot => True
  | tvar _ | tvarDual _ | ex _ | all _ => False
  | tensor a b | parr a b | oplus a b | .with a b => a.IsCLL ∧ b.IsCLL
  | bang a | quest a => a.IsCLL

/-- Whether a proposition is a "why not" proposition `ʔa`. -/
def isQuest {Atom : Type u} : SOProposition Atom → Bool
  | quest _ => true
  | _ => false

/-- Duality is an involution. -/
@[simp]
theorem dual_dual {Atom : Type u} (a : SOProposition Atom) : a.dual.dual = a := by
  sorry

/-- Duality is injective. -/
@[simp]
theorem dual_inj {Atom : Type u} (a b : SOProposition Atom) : a.dual = b.dual ↔ a = b := by
  sorry

/-- Lifting commutes with duality. -/
theorem liftAt_dual {Atom : Type u} (c : ℕ) (b : SOProposition Atom) :
    b.dual.liftAt c = (b.liftAt c).dual := by
  sorry

/-- Duality preserves substitution, `B{A/X}⊥ = B⊥{A/X}` (Wadler, Section 2), at every
depth. -/
theorem substAt_dual {Atom : Type u} (c : ℕ) (b A : SOProposition Atom) :
    (b.substAt c A).dual = b.dual.substAt c A := by
  sorry

/-- Substituting at the cutoff of a lift undoes the lift. -/
@[simp]
theorem substAt_liftAt {Atom : Type u} (c : ℕ) (A b : SOProposition Atom) :
    (b.liftAt c).substAt c A = b := by
  sorry

/-- Two lifts commute, the higher cutoff moving up by one. -/
theorem liftAt_liftAt_of_le {Atom : Type u} {c d : ℕ} (h : c ≤ d) (b : SOProposition Atom) :
    (b.liftAt d).liftAt c = (b.liftAt c).liftAt (d + 1) := by
  sorry

/-- Lifting below the depth of a substitution commutes with it. -/
theorem liftAt_substAt_of_le {Atom : Type u} {c d : ℕ} (h : c ≤ d) (b A : SOProposition Atom) :
    (b.substAt d A).liftAt c = (b.liftAt c).substAt (d + 1) (A.liftAt c) := by
  sorry

/-- Lifting at or above the depth of a substitution commutes with it. -/
theorem substAt_liftAt_of_le {Atom : Type u} {c d : ℕ} (h : d ≤ c) (b A : SOProposition Atom) :
    (b.liftAt (c + 1)).substAt d (A.liftAt c) = (b.substAt d A).liftAt c := by
  sorry

/-- Two substitutions commute, the outer one moving inside. -/
theorem substAt_substAt_of_le {Atom : Type u} {c d : ℕ} (h : d ≤ c)
    (b a A : SOProposition Atom) :
    (b.substAt d a).substAt c A = (b.substAt (c + 1) (A.liftAt d)).substAt d (a.substAt c A) := by
  sorry

/-- A proposition is a lift at cutoff `c` exactly when the variable at depth `c` does not
occur in it. -/
theorem mem_range_liftAt_iff {Atom : Type u} {c : ℕ} {b : SOProposition Atom} :
    b ∈ Set.range (liftAt c) ↔ b.occursFree c = false := by
  sorry

/-- The embedding commutes with duality. -/
theorem ofCLL_dual {Atom : Type u} (a : Cslib.Logic.CLL.Proposition Atom) :
    ofCLL a.dual = (ofCLL a).dual := by
  sorry

/-- The embedding is injective. -/
theorem ofCLL_injective {Atom : Type u} : Function.Injective (ofCLL (Atom := Atom)) := by
  sorry

/-- The image of the embedding is exactly the propositions without variables or
quantifiers. -/
theorem isCLL_iff {Atom : Type u} {b : SOProposition Atom} : b.IsCLL ↔ ∃ a, ofCLL a = b := by
  sorry

/-- Lifting fixes the image of the embedding. -/
@[simp]
theorem liftAt_ofCLL {Atom : Type u} (c : ℕ) (a : Cslib.Logic.CLL.Proposition Atom) :
    (ofCLL a).liftAt c = ofCLL a := by
  sorry

/-- Substitution fixes the image of the embedding. -/
@[simp]
theorem substAt_ofCLL {Atom : Type u} (c : ℕ) (a : Cslib.Logic.CLL.Proposition Atom)
    (A : SOProposition Atom) : (ofCLL a).substAt c A = ofCLL a := by
  sorry

/-- Lifting preserves and reflects "why not" propositions. -/
@[simp]
theorem isQuest_liftAt {Atom : Type u} (c : ℕ) (b : SOProposition Atom) :
    (b.liftAt c).isQuest = b.isQuest := by
  sorry

/-- Substitution preserves "why not" propositions. The converse fails: substituting `ʔa` for a
variable makes a "why not" proposition. -/
theorem isQuest_substAt {Atom : Type u} {b : SOProposition Atom} (h : b.isQuest = true) (c : ℕ)
    (A : SOProposition Atom) : (b.substAt c A).isQuest = true := by
  sorry

end SOProposition

end Cslib.Logic.CLL.SecondOrder
