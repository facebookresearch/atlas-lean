/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.RelationalAlgebra
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.MvPolynomial.Basic

public section

namespace Cslib.Databases.KRelations

/-- Tuples defined exactly on the finite schema `S`. -/
abbrev Row (A D : Type*) (S : Finset A) := {t : Tuple A D // t.IsOver S}

/-- A `K`-relation is a finitely supported annotation of tuples over its schema. -/
abbrev Relation (A D K : Type*) [Zero K] (S : Finset A) := Row A D S →₀ K

/-- Restriction of a schema tuple to a sub-schema. -/
def restrictRow {A D : Type*} [DecidableEq A] {S T : Finset A} (h : T ⊆ S)
    (t : Row A D S) : Row A D T :=
  ⟨t.val.restrict T, t.property.restrict h⟩

/-- Transport a tuple along a bijection of schemas, reading values at inverse images. -/
def renameRow {A D : Type*} [DecidableEq A] {S T : Finset A} (e : S ≃ T)
    (t : Row A D S) : Row A D T :=
  ⟨fun a => if ha : a ∈ T then t.val (e.symm ⟨a, ha⟩) else none, fun a => by
    by_cases ha : a ∈ T
    · simpa [ha] using (t.property _).2 (e.symm ⟨a, ha⟩).property
    · simp [ha]⟩

/-- Boolean coefficients for set semantics: addition is OR and multiplication is AND. -/
@[reducible] def booleanSemiring : CommSemiring Bool where
  zero := false
  one := true
  add := (· || ·)
  mul := (· && ·)
  nsmul := @nsmulRec Bool ⟨false⟩ ⟨(· || ·)⟩
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  zero_mul := by decide
  mul_zero := by decide
  left_distrib := by decide
  right_distrib := by decide
  mul_comm := by decide

open scoped Classical in
/-- **K-relations and positive relational algebra.** For every commutative semiring `K`,
relations over finite schemas have union, projection, selection, natural join and renaming.
Union adds annotations; projection sums each restriction fiber; selection multiplies by the
predicate's zero-one indicator; natural join multiplies annotations at the two restrictions;
renaming pulls annotations back along a schema bijection. Every result has finite support,
as required by the codomain `Relation`. Neither the value domain nor the attribute type must
be finite. Projection is to a sub-schema, union uses a common schema, and renaming uses a
bijection, as in the named relational model.

Specializing to `Bool` with `booleanSemiring` gives set semantics, to `ℕ` gives bag semantics,
and to `MvPolynomial X ℕ` for any type `X` of variables gives provenance polynomials.

Source: T. J. Green, G. Karvounarakis and V. Tannen, *Provenance semirings*, PODS 2007,
Definition 3.2 and Proposition 3.3; polynomial provenance is described in Section 4. -/
theorem_wanted kRelation_positiveAlgebra (A D K : Type*) [DecidableEq A] [CommSemiring K] :
    ∃ (union : ∀ S : Finset A, Relation A D K S → Relation A D K S → Relation A D K S)
      (project : ∀ S T : Finset A, T ⊆ S → Relation A D K S → Relation A D K T)
      (select : ∀ S : Finset A, (Row A D S → Prop) → Relation A D K S → Relation A D K S)
      (join : ∀ S T : Finset A, Relation A D K S → Relation A D K T →
        Relation A D K (S ∪ T))
      (rename : ∀ S T : Finset A, (S ≃ T) → Relation A D K S → Relation A D K T),
      (∀ (S : Finset A) (r s : Relation A D K S) (t : Row A D S),
        union S r s t = r t + s t) ∧
      (∀ (S T : Finset A) (h : T ⊆ S) (r : Relation A D K S) (t : Row A D T),
        project S T h r t = ∑ u ∈ r.support with restrictRow h u = t, r u) ∧
      (∀ (S : Finset A) (p : Row A D S → Prop) (r : Relation A D K S) (t : Row A D S),
        select S p r t = r t * (if p t then 1 else 0)) ∧
      (∀ (S T : Finset A) (r : Relation A D K S) (s : Relation A D K T)
          (t : Row A D (S ∪ T)),
        join S T r s t = r (restrictRow Finset.subset_union_left t) *
          s (restrictRow Finset.subset_union_right t)) ∧
      (∀ (S T : Finset A) (e : S ≃ T) (r : Relation A D K S) (t : Row A D T),
        rename S T e r t = r (renameRow e.symm t))

end Cslib.Databases.KRelations
