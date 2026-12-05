/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RE
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The Diophantine problem with abelian predicates

Use signed words on a finite alphabet of generators and a common alphabet of variables. A
word encodes the left side of an equation with right side `1`. To evaluate a constraint in the
abelianization, apply the canonical projection after evaluating the word in the group. This
agrees with evaluating using the projected constants and variable values, since the projection
is a homomorphism. Surjectivity of the generating word map also supplies codes for all constants
in the abelianization.

## References

* L. Ciobanu and A. Garreta, *Group equations with abelian predicates*, Int. Math. Res. Not. 2024,
  no. 5, 4119–4159, [arXiv:2204.13946v1](https://arxiv.org/abs/2204.13946v1), §§2.1–2.2,
  especially the abelianization constraint in §2.2(3).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.DiophantineAbelianPredicates

variable {G : Type*} [Group G] {n : ℕ}

/-- A finite list of group equations and a finite list of abelianization constraints are
satisfiable together if one assignment in `G` makes the former words equal to `1` in `G` and
the projections of the latter words equal to `1` in `Group.Abelianization G`. Left-hand letters
name generator constants, right-hand letters name variables, and `false` denotes inversion. -/
def Satisfiable (generators : Fin n → G)
    (equations constraints : List (List ((Fin n ⊕ ℕ) × Bool))) : Prop :=
  ∃ assignment : ℕ → G,
    let evaluate := FreeGroup.lift (Sum.elim generators assignment)
    (∀ word ∈ equations, evaluate (FreeGroup.mk word) = 1) ∧
      ∀ word ∈ constraints, Group.Abelianization.of (evaluate (FreeGroup.mk word)) = 1

/-- The Diophantine problem with abelian predicates is decidable for this generating family if
its word evaluation map is surjective and a computable predicate decides joint satisfiability
for each pair of finite equation lists. This is a property of the given group and generators,
not a claim that all groups have such an algorithm. The word coding does not assert any
complexity bound. -/
def HasDecidableAbelianPredicateProblem (generators : Fin n → G) : Prop :=
  Function.Surjective (FreeGroup.lift generators) ∧
    ComputablePred fun problem :
        List (List ((Fin n ⊕ ℕ) × Bool)) × List (List ((Fin n ⊕ ℕ) × Bool)) ↦
      Satisfiable generators problem.1 problem.2

end MathlibExt.GroupTheory.DiophantineAbelianPredicates
