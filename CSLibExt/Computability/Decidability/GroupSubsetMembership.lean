/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Computability.Reduce
public import MathlibExt.GroupTheory.WordProblemSolvableShared

/-!
# The membership problem for a fixed subset of a finitely generated group

A machine receives a signed generator word, not a description of the subset. Its task is
to decide whether the value of that word belongs to the fixed subset. A computable translation
between signed alphabets proves that solvability does not depend on the choice of generators.
The singleton consisting of the identity recovers the word problem.

## References

* R. D. Gray, *Undecidability of the word problem for one-relator inverse monoids via
  right-angled Artin subgroups of one-relator groups*, Invent. Math. 219 (2020), 987–1008,
  [arXiv:1902.03822v3](https://arxiv.org/abs/1902.03822v3), §2, p. 7 of the preprint,
  for the fixed-subset membership problem and its distinction from the uniform variants.
-/

public section

namespace Cslib.Decidability.GroupSubsetMembership

open MathlibExt.GroupTheory.WordProblemSolvableShared (WordProblemSolvable)

variable {G : Type*} [Group G] {m n : ℕ}

/-- A signed word on `n` generator symbols; `true` is a generator, `false` its inverse. -/
abbrev Word (n : ℕ) := List (Fin n × Bool)

/-- The membership predicate for a fixed subset `S`: the value of the signed word belongs to `S`.
The word evaluation `φ` need not be surjective to define this predicate. -/
@[expose] def subsetMembership (φ : FreeGroup (Fin n) →* G) (S : Set G) (w : Word n) : Prop :=
  φ (FreeGroup.mk w) ∈ S

/-- The fixed-subset membership problem is solvable if a multi-stack Turing machine decides
`subsetMembership φ S` on the standard encoding of signed words. The subset `S` is fixed, not part
of the machine input. For surjective `φ`, the words represent all elements of the group. -/
@[expose] def SubsetMembershipSolvable (φ : FreeGroup (Fin n) →* G) (S : Set G) : Prop :=
  TM2Decidable (subsetMembership φ S)

/-- Membership in the identity singleton is the word problem. -/
@[simp] theorem subsetMembership_singleton_one (φ : FreeGroup (Fin n) →* G) (w : Word n) :
    subsetMembership φ ({1} : Set G) w ↔ φ (FreeGroup.mk w) = 1 := by
  exact Set.mem_singleton_iff

/-- Deciding membership in the identity singleton is equivalent to solving the word problem
for the same evaluation map. -/
theorem subsetMembershipSolvable_singleton_one_iff (φ : FreeGroup (Fin n) →* G) :
    SubsetMembershipSolvable φ ({1} : Set G) ↔ WordProblemSolvable φ := by
  have he : subsetMembership φ ({1} : Set G) = (fun w : Word n ↦ φ (FreeGroup.mk w) = 1) :=
    funext fun w ↦ propext (subsetMembership_singleton_one φ w)
  rw [SubsetMembershipSolvable, tm2Decidable_iff_computablePred, he, WordProblemSolvable]

/-- Holding a finite set of subgroup generators fixed gives the generalized word problem for
that subgroup, tested by membership in its closure. -/
theorem subsetMembership_subgroup_closure (φ : FreeGroup (Fin n) →* G)
    (generators : Finset G) (w : Word n) :
    subsetMembership φ (Subgroup.closure (generators : Set G) : Set G) w ↔
      φ (FreeGroup.mk w) ∈ Subgroup.closure (generators : Set G) :=
  Iff.rfl

/-- To decide membership using another generating alphabet, replace each signed letter by a
fixed representative word and concatenate. Only the target evaluation `ψ` needs to be
surjective for this many-one reduction. -/
theorem subsetMembership_manyOneReducible (φ : FreeGroup (Fin m) →* G)
    (ψ : FreeGroup (Fin n) →* G) (hψ : Function.Surjective ψ) (S : Set G) :
    ManyOneReducible (subsetMembership φ S) (subsetMembership ψ S) := by
  have wordFor (i : Fin m) : ∃ w : Word n, ψ (FreeGroup.mk w) = φ (FreeGroup.of i) := by
    obtain ⟨v, hv⟩ := hψ (φ (FreeGroup.of i))
    exact ⟨v.toWord, by rw [FreeGroup.mk_toWord, hv]⟩
  choose images himages using wordFor
  let letters (p : Fin m × Bool) : Word n :=
    cond p.2 (images p.1) (FreeGroup.invRev (images p.1))
  let translate (w : Word m) : Word n := w.flatMap letters
  have hc : Computable translate :=
    (Primrec.list_flatMap Primrec.id ((Primrec.dom_finite letters).comp₂ Primrec₂.right)).to_comp
  have he (p : Fin m × Bool) : ψ (FreeGroup.mk (letters p)) = φ (FreeGroup.mk [p]) := by
    obtain ⟨i, b⟩ := p
    cases b
    · simp [letters, ← FreeGroup.inv_mk, FreeGroup.mk_eq_inv_of, himages]
    · simp [letters, FreeGroup.mk_eq_of, himages]
  have eval (w : Word m) : ψ (FreeGroup.mk (translate w)) = φ (FreeGroup.mk w) := by
    induction w with
    | nil => simp [translate, ← FreeGroup.one_eq_mk]
    | cons p w ih =>
      change ψ (FreeGroup.mk (letters p ++ translate w)) = φ (FreeGroup.mk ([p] ++ w))
      rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, he, ih]
  exact ⟨translate, hc, fun w ↦ by simp only [subsetMembership, eval]⟩

/-- Solvability of membership in a fixed subset is independent of the choice of finite
generators. Each direction uses the corresponding word translation. -/
theorem subsetMembershipSolvable_iff (φ : FreeGroup (Fin m) →* G) (ψ : FreeGroup (Fin n) →* G)
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) (S : Set G) :
    SubsetMembershipSolvable φ S ↔ SubsetMembershipSolvable ψ S := by
  simp only [SubsetMembershipSolvable, tm2Decidable_iff_computablePred]
  exact ⟨ComputablePred.computable_of_manyOneReducible (subsetMembership_manyOneReducible ψ φ hφ S),
    ComputablePred.computable_of_manyOneReducible (subsetMembership_manyOneReducible φ ψ hψ S)⟩

end Cslib.Decidability.GroupSubsetMembership
