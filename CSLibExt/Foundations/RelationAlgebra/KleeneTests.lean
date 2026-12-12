/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.RelationAlgebra.Tests
public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Logic.Relation

/-!
# Kleene algebras with tests

* D. Kozen, *Kleene Algebra with Tests*, ACM TOPLAS 19(3), 1997, pp. 427–443,
  §§2, 2.1 and 2.2 (https://www.cs.cornell.edu/~kozen/Papers/kat.pdf).
* D. Kozen, *On Hoare Logic and Kleene Algebra with Tests*, ACM TOCL 1(1), 2000,
  pp. 60–76, §2 (https://www.cs.cornell.edu/~kozen/Papers/Hoare.pdf).
-/

@[expose] public section

open scoped Computability

/-- **Kleene algebra with tests.** A Kleene algebra `K` with a Boolean algebra `B` embedded
in it so that Boolean bottom, top, join and meet become semiring zero, one, addition and
multiplication. The embedding presents `B` as a subset of `K`, not necessarily all elements
below `1`. Complement is an operation on `B` only. This is Kozen (1997), §2.1, with
Mathlib's `KleeneAlgebra` supplying the idempotent semiring and the star laws. -/
structure KleeneAlgebraWithTests (K B : Type*) [KleeneAlgebra K] [BooleanAlgebra B] where
  /-- Inclusion of the tests into the program algebra. -/
  test : B ↪ K
  /-- False is the zero program. -/
  test_bot : test ⊥ = 0
  /-- True is the skip program. -/
  test_top : test ⊤ = 1
  /-- Disjunction is nondeterministic choice. -/
  test_sup (b c : B) : test (b ⊔ c) = test b + test c
  /-- Conjunction is sequential composition. -/
  test_inf (b c : B) : test (b ⊓ c) = test b * test c

namespace KleeneAlgebraWithTests

variable {K B : Type*} [KleeneAlgebra K] [BooleanAlgebra B]

/-- Every embedded test is below the identity program in the natural order of the semiring.
This is the consequence of the Boolean embedding noted by Kozen (1997), §2.1. -/
theorem test_le_one (T : KleeneAlgebraWithTests K B) (b : B) : T.test b ≤ 1 := by
  apply add_eq_right_iff_le.mp
  rw [← T.test_top, ← T.test_sup, sup_top_eq]

/-- Conditional execution: run `p` under test `b` and `q` under its Boolean complement.
The semantics is `b * p + ¬b * q`, where each test in the formula is embedded into `K`. -/
def ifThenElse (T : KleeneAlgebraWithTests K B) (b : B) (p q : K) : K :=
  T.test b * p + T.test bᶜ * q

/-- While-loop execution: iterate `b * p` and then check the Boolean complement of `b`.
The semantics is `(b * p)∗ * ¬b`, where the tests in the formula are embedded into `K`. -/
def whileDo (T : KleeneAlgebraWithTests K B) (b : B) (p : K) : K :=
  (T.test b * p)∗ * T.test bᶜ

/-- The Kleene algebra of binary relations: union is addition, left-to-right composition is
multiplication, the empty relation is zero, the diagonal is one, and star is reflexive
transitive closure. The order is inclusion. See Kozen (2000), §2. -/
scoped instance instSetRelKleeneAlgebra (α : Type*) : KleeneAlgebra (SetRel α α) where
  __ := (inferInstance : SemilatticeSup (SetRel α α))
  __ := (inferInstance : OrderBot (SetRel α α))
  zero := ∅
  add := (· ∪ ·)
  zero_add := bot_sup_eq
  add_zero := sup_bot_eq
  add_assoc := sup_assoc
  add_comm := sup_comm
  nsmul n R := Nat.rec ∅ (fun _ S => S ∪ R) n
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  one := SetRel.id
  mul := SetRel.comp
  mul_assoc := SetRel.comp_assoc
  one_mul := SetRel.id_comp
  mul_one := SetRel.comp_id
  npow n R := Nat.rec SetRel.id (fun _ S => S.comp R) n
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  zero_mul R := by
    ext ⟨a, b⟩
    change (∃ c, False ∧ (c, b) ∈ R) ↔ False
    simp
  mul_zero R := by
    ext ⟨a, b⟩
    change (∃ c, (a, c) ∈ R ∧ False) ↔ False
    simp
  left_distrib R S T := by
    ext ⟨a, c⟩
    change (∃ b, (a, b) ∈ R ∧ ((b, c) ∈ S ∨ (b, c) ∈ T)) ↔
      (∃ b, (a, b) ∈ R ∧ (b, c) ∈ S) ∨ ∃ b, (a, b) ∈ R ∧ (b, c) ∈ T
    simp only [and_or_left, exists_or]
  right_distrib R S T := by
    ext ⟨a, c⟩
    change (∃ b, ((a, b) ∈ R ∨ (a, b) ∈ S) ∧ (b, c) ∈ T) ↔
      (∃ b, (a, b) ∈ R ∧ (b, c) ∈ T) ∨ ∃ b, (a, b) ∈ S ∧ (b, c) ∈ T
    simp only [or_and_right, exists_or]
  kstar R := {(a, b) | Relation.ReflTransGen (fun x y => (x, y) ∈ R) a b}
  one_le_kstar _ := by
    rintro ⟨a, b⟩ hab
    change a = b at hab
    subst b
    exact Relation.ReflTransGen.refl
  mul_kstar_le_kstar _ := by
    rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
    exact Relation.ReflTransGen.head hab hbc
  kstar_mul_le_kstar _ := by
    rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
    exact Relation.ReflTransGen.tail hab hbc
  mul_kstar_le_self R S h := by
    rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
    change Relation.ReflTransGen (fun x y => (x, y) ∈ R) b c at hbc
    induction hbc with
    | refl => exact hab
    | tail _ hstep ih => exact h ⟨_, ih, hstep⟩
  kstar_mul_le_self R S h := by
    rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
    change Relation.ReflTransGen (fun x y => (x, y) ∈ R) a b at hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact hbc
    | head hstep _ ih => exact h ⟨_, hstep, ih⟩

/-- **The relational Kleene algebra with tests.** Programs are binary relations on `α`, with
Kleene star given by reflexive transitive closure. A test is a subset of `α` embedded as the
identity relation restricted to that subset; its negation is the complement within identity,
not the complement of a binary relation. See Kozen (2000), §2. -/
def relational (α : Type*) : KleeneAlgebraWithTests (SetRel α α) (Set α) where
  test := ⟨Cslib.RelationAlgebra.testSet, fun {P Q} h => Set.ext fun a => by
    have hp : (a, a) ∈ Cslib.RelationAlgebra.testSet P ↔
        (a, a) ∈ Cslib.RelationAlgebra.testSet Q := by rw [h]
    simpa only [Cslib.RelationAlgebra.mem_testSet, true_and, eq_self] using hp⟩
  test_bot := Cslib.RelationAlgebra.testSet_empty
  test_top := Cslib.RelationAlgebra.testSet_univ
  test_sup := Cslib.RelationAlgebra.testSet_union
  test_inf P Q := (Cslib.RelationAlgebra.testSet_mul_testSet P Q).symm

end KleeneAlgebraWithTests
