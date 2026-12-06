/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import MathlibExt.GroupTheory.BurnsidePaqbReduction
public import MathlibExt.GroupTheory.ClassFunction

@[expose] public section

namespace MathlibExt.GroupTheory.ClassSumsCenterBasisWanted

open scoped BigOperators

/-- **Class sums form a basis of the center of the group algebra.** Let $G$ be a finite
group and $F$ a field. For each conjugacy class $C$, its class sum $\sum_{a \in C} a$
in $F[G]$ is a basis vector of the center, and these vectors, indexed by the conjugacy
classes, form an $F$-basis. In particular, the dimension of the center is the number
of conjugacy classes of $G$. An element of $F[G]$ is central if and only if its
coefficient function is a class function on $G$.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Proposition 7.38 and its
proof, p. 114, and Remark 7.39, https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
public theorem_wanted classSums_basis_center
    (G : Type*) [Group G] [Fintype G] (F : Type*) [Field F] :
    (∃ b : Module.Basis (ConjClasses G) F ↥(Subalgebra.center F (MonoidAlgebra F G)),
      ∀ g : G, (b (ConjClasses.mk g) : MonoidAlgebra F G) =
        ∑ a ∈ BurnsidePaqb.conjClass g, MonoidAlgebra.single a (1 : F)) ∧
    Module.finrank F ↥(Subalgebra.center F (MonoidAlgebra F G)) =
      Nat.card (ConjClasses G) ∧
    ∀ z : MonoidAlgebra F G,
      z ∈ Subalgebra.center F (MonoidAlgebra F G) ↔
        MathlibExt.GroupTheory.ClassFunctionWanted.IsClassFunction (fun a : G => z.coeff a)

end MathlibExt.GroupTheory.ClassSumsCenterBasisWanted
