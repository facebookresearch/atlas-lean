/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation
public import Mathlib.ModelTheory.Semantics

/-!
# Equational consequence and E-algebras

For a set `E` of equations between terms of a first-order language `L` over a type `V` of
variables, each equation read as its universal closure, this file defines the `E`-algebras, the
equational theory `≈_E` of `E`, the rewrite relation `→_E`, its conversion `↔*_E`, and terminating,
confluent and convergent sets of equations.

## Main definitions

* `FirstOrder.Language.EquationalLogic.IsEAlgebra`: an `L`-structure is an `E`-algebra.
* `FirstOrder.Language.EquationalLogic.EquationalConsequence`: the relation `s ≈_E t`.
* `FirstOrder.Language.EquationalLogic.RewriteStep`: the rewrite relation `s →_E t`.
* `FirstOrder.Language.EquationalLogic.Conversion`: the relation `s ↔*_E t`.
* `FirstOrder.Language.EquationalLogic.IsTerminating`, `IsConfluent`, `IsConvergent`.

## Main statements

* `FirstOrder.Language.EquationalLogic.equational_consequence_characterizations`: the defining
  properties of all these notions together.

## References

* U. Waldmann, *Automated Reasoning*, lecture notes, winter semester 2019/20, Section 3.2
  ("Algebras", p. 50) and Section 4.2, pp. 106–107,
  https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf.
-/

@[expose] public section

namespace FirstOrder.Language.EquationalLogic

universe u v w w'

variable {L : Language.{u, v}} {V : Type w}

/-- **E-algebra.** For a set `E` of equations `s ≈ t` between terms, given as pairs `(s, t)`, an
`L`-structure on `M` is an `E`-algebra when it is a model of every equation of `E`, each equation
read as its universal closure: `M` is nonempty, as the universe of an algebra is, and both sides
of every equation of `E` have the same value under every assignment of the variables in `M`.
(Waldmann, *Automated Reasoning*, lecture notes, 2019/20, Section 3.2, "Algebras", p. 50, and
Section 4.2, "E-Algebras", p. 107.) -/
def IsEAlgebra (E : Set (L.Term V × L.Term V)) (M : Type w') [L.Structure M] : Prop :=
  Nonempty M ∧ ∀ e ∈ E, ∀ x : V → M, e.1.realize x = e.2.realize x

/-- **Equational consequence.** For a set `E` of equations between terms over the variables `V`,
`EquationalConsequence E s t`, written `s ≈_E t`, says that the universal closure of `s ≈ t`
holds in every `E`-algebra: for every `E`-algebra `M` (with carrier in the universe `w'`) and every
assignment `x` of the variables in `M`, the terms `s` and `t` have the same value. The relation
`≈_E` is the equational theory of `E`. Any type of variables is allowed; the countably infinite
set of variables of the source is a special case. (Waldmann, *Automated Reasoning*, lecture notes,
2019/20, Section 4.2, "E-Algebras", p. 107.) -/
def EquationalConsequence (E : Set (L.Term V × L.Term V)) (s t : L.Term V) : Prop :=
  ∀ (M : Type w') [L.Structure M], IsEAlgebra E M → ∀ x : V → M, s.realize x = t.realize x

/-- **Rewrite relation of a set of equations.** For a set `E` of equations, `s →_E t` holds when
`t` arises from `s` by replacing, at some position of `s`, an instance `l σ` of the left side of
an equation `(l, r)` of `E` by the instance `r σ` of its right side, with no restriction on `l`
and `r`. It is the least relation containing every substitution instance `(l σ, r σ)` of every
equation of `E` and closed under replacement in one argument of a function symbol. (Waldmann,
*Automated Reasoning*, lecture notes, 2019/20, Section 4.2, p. 106.) -/
inductive RewriteStep (E : Set (L.Term V × L.Term V)) : L.Term V → L.Term V → Prop
  /-- Every substitution instance of an equation of `E` is a rewrite step. -/
  | rule {l r : L.Term V} (h : (l, r) ∈ E) (σ : V → L.Term V) :
      RewriteStep E (l.subst σ) (r.subst σ)
  /-- A rewrite step in one argument of a function symbol is a rewrite step. -/
  | context {n : ℕ} (f : L.Functions n) (args : Fin n → L.Term V) (i : Fin n) {s t : L.Term V}
      (h : RewriteStep E s t) :
      RewriteStep E (.func f (Function.update args i s)) (.func f (Function.update args i t))

/-- **Conversion of a set of equations.** `Conversion E s t`, written `s ↔*_E t`, is the reflexive
transitive closure of the symmetric closure `↔_E` (`Relation.SymmGen (RewriteStep E)`) of the
rewrite relation `→_E`, as in the abstract reduction system of all terms with `→_E`. (Waldmann,
*Automated Reasoning*, lecture notes, 2019/20, Section 4.2, p. 107.) -/
def Conversion (E : Set (L.Term V × L.Term V)) : L.Term V → L.Term V → Prop :=
  Relation.ReflTransGen (Relation.SymmGen (RewriteStep E))

/-- **Terminating set of equations.** A set `E` of equations is terminating when its rewrite
relation `→_E` is: the converse of `→_E` is well founded, so there is no infinite chain of rewrite
steps. (Waldmann, *Automated Reasoning*, lecture notes, 2019/20, Section 4.2, p. 107.) -/
def IsTerminating (E : Set (L.Term V × L.Term V)) : Prop :=
  WellFounded (fun a b : L.Term V => RewriteStep E b a)

/-- **Confluent set of equations.** A set `E` of equations is confluent when its rewrite relation
`→_E` is: any two terms reachable by rewriting from a common term can be rewritten to a common
term. (Waldmann, *Automated Reasoning*, lecture notes, 2019/20, Section 4.2, p. 107.) -/
def IsConfluent (E : Set (L.Term V × L.Term V)) : Prop :=
  ∀ ⦃a b c : L.Term V⦄, Relation.ReflTransGen (RewriteStep E) a b →
    Relation.ReflTransGen (RewriteStep E) a c →
      Relation.Join (Relation.ReflTransGen (RewriteStep E)) b c

/-- **Convergent set of equations.** A set `E` of equations is convergent when its rewrite
relation `→_E` is confluent and terminating. (Waldmann, *Automated Reasoning*, lecture notes,
2019/20, Section 4.2, p. 107.) -/
def IsConvergent (E : Set (L.Term V × L.Term V)) : Prop :=
  IsConfluent E ∧ IsTerminating E

/-- **Equational consequence and E-algebras.** Let `E` be a set of equations `s ≈ t` between terms
of `L` over the variables `V`, given as pairs `(s, t)`, each read as its universal closure.
* An `L`-structure on a type `M` is an `E`-algebra exactly when `M` is nonempty and both sides of
  every equation of `E` have the same value under every assignment of the variables in `M`.
* `s ≈_E t` holds exactly when `s` and `t` have the same value in every `E`-algebra (with carrier
  in the universe `w'`) under every assignment; this relation is the equational theory of `E`.
* The rewrite relation `→_E` contains every substitution instance `(l σ, r σ)` of every equation
  `(l, r)` of `E`, with no restriction on `l` and `r`, is closed under replacement in one argument
  of a function symbol, and is the least such relation: `s →_E t` exactly when `t` arises from `s`
  by replacing an instance of a left side at some position by the instance of the right side.
* Its symmetric closure `↔_E` relates `s` and `t` exactly when `s →_E t` or `t →_E s`, and the
  conversion `↔*_E` is the reflexive transitive closure of `↔_E`.
* `E` is terminating, confluent or convergent exactly when `→_E` is: terminating means that the
  converse of `→_E` is well founded; confluent means that any two terms reachable by rewriting
  from a common term rewrite to a common term; convergent means confluent and terminating.

Any type of variables is allowed; the countably infinite set of variables of the source is a
special case. (Waldmann, *Automated Reasoning*, lecture notes, 2019/20, Section 3.2, "Algebras",
p. 50, and Section 4.2, pp. 106–107.) -/
theorem equational_consequence_characterizations (E : Set (L.Term V × L.Term V)) :
    (∀ (M : Type w') [L.Structure M], IsEAlgebra E M ↔
      Nonempty M ∧ ∀ e ∈ E, ∀ x : V → M, e.1.realize x = e.2.realize x) ∧
    (∀ s t : L.Term V, EquationalConsequence.{u, v, w, w'} E s t ↔
      ∀ (M : Type w') [L.Structure M], IsEAlgebra E M →
        ∀ x : V → M, s.realize x = t.realize x) ∧
    ((∀ (l r : L.Term V), (l, r) ∈ E → ∀ σ : V → L.Term V,
        RewriteStep E (l.subst σ) (r.subst σ)) ∧
      (∀ {n : ℕ} (f : L.Functions n) (args : Fin n → L.Term V) (i : Fin n) (s t : L.Term V),
        RewriteStep E s t →
          RewriteStep E (.func f (Function.update args i s)) (.func f (Function.update args i t))) ∧
      ∀ S : L.Term V → L.Term V → Prop,
        (∀ (l r : L.Term V), (l, r) ∈ E → ∀ σ : V → L.Term V, S (l.subst σ) (r.subst σ)) →
        (∀ {n : ℕ} (f : L.Functions n) (args : Fin n → L.Term V) (i : Fin n) (s t : L.Term V),
          S s t → S (.func f (Function.update args i s)) (.func f (Function.update args i t))) →
        ∀ s t : L.Term V, RewriteStep E s t → S s t) ∧
    (∀ s t : L.Term V, Relation.SymmGen (RewriteStep E) s t ↔
      RewriteStep E s t ∨ RewriteStep E t s) ∧
    (∀ s t : L.Term V, Conversion E s t ↔
      Relation.ReflTransGen (Relation.SymmGen (RewriteStep E)) s t) ∧
    (IsTerminating E ↔ WellFounded (fun a b : L.Term V => RewriteStep E b a)) ∧
    (IsConfluent E ↔ ∀ a b c : L.Term V, Relation.ReflTransGen (RewriteStep E) a b →
      Relation.ReflTransGen (RewriteStep E) a c →
        ∃ d, Relation.ReflTransGen (RewriteStep E) b d ∧
          Relation.ReflTransGen (RewriteStep E) c d) ∧
    (IsConvergent E ↔ IsConfluent E ∧ IsTerminating E) := by
  refine ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    ⟨fun _ _ h σ => .rule h σ, fun f args i _ _ h => .context f args i h, ?_⟩,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, Iff.rfl,
    ⟨fun h a b c hb hc => h hb hc, fun h a b c hb hc => h a b c hb hc⟩, Iff.rfl⟩
  intro S hrule hcontext s t h
  induction h with
  | rule h σ => exact hrule _ _ h σ
  | context f args i _ ih => exact hcontext f args i _ _ ih

end FirstOrder.Language.EquationalLogic
