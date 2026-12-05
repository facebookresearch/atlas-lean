/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Semantics

/-!
# Congruence closure of ground equations

Ground terms over a first-order language `L` are the terms `L.Term Empty`: function symbols
of each arity applied to tuples of ground terms, with constants as nullary symbols. This file
defines the subterm relation on ground terms, the subterms of a set of equations and
disequations, the congruence closure of a set of equations on a set of terms, and
satisfiability of ground equations and disequations in a nonempty `L`-structure, with ground
terms evaluated by `FirstOrder.Language.Term.realize`.

## Main definitions

* `IsSubterm s t`: `s` is a subterm of the ground term `t`.
* `subtermSet E D`: the subterms of the two sides of the pairs in `E` and `D`.
* `CongClosureOn S E`: the congruence closure of the equations `E` on the term set `S`.
* `Satisfiable E D`: some nonempty structure satisfies every equation of `E` and every
  disequation of `D`.

## Main results

* `CongClosureOn.mem`: the congruence closure on `S` relates only terms of `S`.

## References

* G. Nelson and D. C. Oppen, "Fast decision procedures based on congruence closure",
  Journal of the ACM 27(2):356–364, 1980.
* D. Kroening and O. Strichman, *Decision Procedures: An Algorithmic Point of View*, 2nd ed.,
  Springer, 2016, Chapter 4.
* M. Fredrikson, "Deciding uninterpreted functions (and arrays)", lecture notes for 15-414,
  Carnegie Mellon University, 2023, Section 4.1.
-/

@[expose] public section

universe u v w

namespace Cslib.Logic.GroundCongruence

open FirstOrder FirstOrder.Language

variable {L : Language.{u, v}}

/-- **Subterm of a ground term**: `IsSubterm s t` holds when `s` is `t` itself or, for an
application `t`, a subterm of one of its arguments. -/
inductive IsSubterm : L.Term Empty → L.Term Empty → Prop where
  /-- Every ground term is a subterm of itself. -/
  | refl (t : L.Term Empty) : IsSubterm t t
  /-- Each argument of an application is a subterm of it. -/
  | arg {l : ℕ} (f : L.Functions l) (ts : Fin l → L.Term Empty) (i : Fin l) :
      IsSubterm (ts i) (Term.func f ts)
  /-- A subterm of a subterm is a subterm. -/
  | trans {a b c : L.Term Empty} : IsSubterm a b → IsSubterm b c → IsSubterm a c

/-- **Subterms of equations and disequations**: the ground terms that are subterms of either
side of some pair in `E` or in `D`. -/
def subtermSet (E D : Set (L.Term Empty × L.Term Empty)) : Set (L.Term Empty) :=
  {t | ∃ p ∈ E ∪ D, IsSubterm t p.1 ∨ IsSubterm t p.2}

/-- **Congruence closure on a term set**: the least relation on the ground terms of `S` that
contains the equations of `E` whose two sides lie in `S`, is reflexive on `S`, symmetric and
transitive, and relates two applications `f(u₁, …, uₙ)` and `f(v₁, …, vₙ)` of the same symbol
whose arguments it relates pointwise, when both applications lie in `S`. Fredrikson, Section 4.1,
Definition 6 takes a binary relation over `S`, and the algorithm takes the subterms of its input
for `S`; here `E` may hold pairs outside `S × S`, and the generating relation is `E ∩ (S × S)`. -/
inductive CongClosureOn (S : Set (L.Term Empty)) (E : Set (L.Term Empty × L.Term Empty)) :
    L.Term Empty → L.Term Empty → Prop where
  /-- An equation of `E` whose two sides lie in `S`. -/
  | hyp {s t : L.Term Empty} : (s, t) ∈ E → s ∈ S → t ∈ S → CongClosureOn S E s t
  /-- Reflexivity on `S`. -/
  | refl {t : L.Term Empty} : t ∈ S → CongClosureOn S E t t
  /-- Symmetry. -/
  | symm {s t : L.Term Empty} : CongClosureOn S E s t → CongClosureOn S E t s
  /-- Transitivity. -/
  | trans {s u t : L.Term Empty} : CongClosureOn S E s u → CongClosureOn S E u t →
      CongClosureOn S E s t
  /-- Congruence: pointwise related arguments give related applications of one symbol, when
  both applications lie in `S`. -/
  | congr {l : ℕ} {f : L.Functions l} {u v : Fin l → L.Term Empty} :
      (∀ i, CongClosureOn S E (u i) (v i)) → Term.func f u ∈ S → Term.func f v ∈ S →
      CongClosureOn S E (Term.func f u) (Term.func f v)

/-- **The congruence closure stays in its term set**: if `CongClosureOn S E s t`, then `s`
and `t` both lie in `S`. -/
theorem CongClosureOn.mem {S : Set (L.Term Empty)} {E : Set (L.Term Empty × L.Term Empty)}
    {s t : L.Term Empty} (h : CongClosureOn S E s t) : s ∈ S ∧ t ∈ S := by
  induction h with
  | hyp _ hs ht => exact ⟨hs, ht⟩
  | refl ht => exact ⟨ht, ht⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | congr _ hu hv _ => exact ⟨hu, hv⟩

/-- **Satisfiability of ground equations and disequations**: some nonempty `L`-structure `M`
evaluates the two sides of every pair in `E` equally and the two sides of every pair in `D`
differently. -/
def Satisfiable (E D : Set (L.Term Empty × L.Term Empty)) : Prop :=
  ∃ (M : Type w) (_ : L.Structure M), Nonempty M ∧
    (∀ p ∈ E, p.1.realize (Empty.elim : Empty → M) = p.2.realize Empty.elim) ∧
    (∀ p ∈ D, p.1.realize (Empty.elim : Empty → M) ≠ p.2.realize Empty.elim)

end Cslib.Logic.GroundCongruence
