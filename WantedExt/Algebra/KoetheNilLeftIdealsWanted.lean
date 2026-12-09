/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Köthe's Nil Left Ideals Conjecture
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

namespace MathlibExt.Algebra.KoetheNilLeftIdealsWanted

universe u

/-- **Nil left ideal.** A left ideal $I$ of a ring $R$ is nil if each of its elements is
nilpotent: for every $x \in I$ there is a natural number $n$ with $x^n = 0$. -/
def IsNilLeftIdeal {R : Type*} [Ring R] (I : Ideal R) : Prop :=
  ∀ x : R, x ∈ I → IsNilpotent x

/-- **Köthe's conjecture.** The statement that for every ring $R$ (associative, with identity)
and all nil left ideals $I$ and $J$ of $R$, the sum $I + J$ is again a nil left ideal. -/
def conjecture : Prop :=
  ∀ (R : Type u) [Ring R] (I J : Ideal R),
    IsNilLeftIdeal I → IsNilLeftIdeal J → IsNilLeftIdeal (I + J)

/--
**Negation of Köthe's conjecture for sums of nil left ideals.** The negation of `conjecture`, as a
statement: there are a ring $R$ (associative, with identity) and nil left ideals $I$ and $J$ of $R$
(left ideals all of whose elements are nilpotent) such that the sum $I + J$ is not nil.

Smoktunowicz (2006, §2) writes that "Köthe's conjecture is still open in the general case". The
unrefereed preprint T. Adamczewski, B. Böhmler and R. Marczinzik, "A counterexample to Köthe's
conjecture and a question of Rowen", arXiv:2609.07996 (2026), claims, for every countable field $F$,
a nil $F$-algebra $N$ such that the matrix ring $M_2(F1 + N)$ has two nil left ideals with non-nil
sum (Theorem 1.1). The unrefereed preprint B. Greenfeld, G. King and L. Vendramin, "The Köthe
conjecture via point modules", arXiv:2609.15080 (2026), claims "a finitely generated, graded, nil
algebra, admitting a point module, and therefore refuting the Köthe Conjecture" (Theorem 1.1).

Source: A. Smoktunowicz, Some results in noncommutative ring theory, in Proceedings of the
International Congress of Mathematicians (Madrid, 2006), Vol. II, European Mathematical Society,
2006, 259–269, §2, https://doi.org/10.4171/022-2/12; Tom Adamczewski, Bernhard Böhmler and René
Marczinzik, A counterexample to Köthe's conjecture and a question of Rowen, arXiv:2609.07996 (2026),
https://arxiv.org/abs/2609.07996; B. Greenfeld, G. King and L. Vendramin, The Köthe conjecture via
point modules, arXiv:2609.15080 (2026), https://arxiv.org/abs/2609.15080.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Algebra.KoetheNilLeftIdealsWanted
