/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Finset.Basic

/-!
# E-tilings of countable groups

For a nonempty finite shape `E` in a countable group `G`, an `E`-tiling is a set of centers whose
left translates of `E` are pairwise disjoint and whose left translates of some finite shape cover
`G`. The covering shape need not equal `E`.

## References

* Tullio Ceccherini-Silberstein and Michel Coornaert, *The Garden of Eden theorem: old and new*,
  [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.3, p. 22, definition preceding
  Example 5.14. We restrict to countable groups and nonempty shapes as on the planned page.
-/

@[expose] public section

namespace MetaMathlibExt

open scoped Pointwise

variable {G : Type*} [Group G] {E : Finset G} {T : Set G}

/-- **$E$-tiling of a countable group.** For a finite subset $E$ of a countable group $G$, a set
$T \subseteq G$ is an $E$-tiling if $E$ is nonempty, the left translates $tE$ for distinct $t \in T$
are disjoint, and there is a finite subset $E'$ whose left translates $tE'$ for $t \in T$ cover
$G$. The covering shape $E'$ need not contain or equal $E$. In particular, the translates of $E$
need not cover $G$.

See Ceccherini-Silberstein and Coornaert, §5.3, p. 22, before Example 5.14. -/
def IsETiling [Countable G] (E : Finset G) (T : Set G) : Prop :=
  E.Nonempty ∧ T.PairwiseDisjoint (fun t => t • (E : Set G)) ∧
    ∃ E' : Finset G, T * (E' : Set G) = Set.univ

/-- **Elementwise covering criterion for an $E$-tiling.** In a countable group, a set of centers
gives an $E$-tiling exactly when the nonempty shape $E$ has disjoint translates and there is a
single finite shape $E'$ such that every element of the group factors as $te$ with $t \in T$ and
$e \in E'$. -/
theorem isETiling_iff_exists_mul [Countable G] : IsETiling E T ↔
    E.Nonempty ∧ T.PairwiseDisjoint (fun t => t • (E : Set G)) ∧
      ∃ E' : Finset G, ∀ g : G, ∃ t ∈ T, ∃ e ∈ E', t * e = g := by
  simp only [IsETiling, Set.eq_univ_iff_forall, Set.mem_mul, Finset.mem_coe]

end MetaMathlibExt
