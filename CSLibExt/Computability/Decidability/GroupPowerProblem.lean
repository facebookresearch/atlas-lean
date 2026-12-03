/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Undecidable
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import MathlibExt.GroupTheory.WordProblemSolvableShared

/-!
# Power problem of a finitely generated group

The input is a pair of signed words in a fixed finite generating alphabet. The question is
whether the value of the first word is an integer power of the value of the second. Solvability
is independent of the chosen finite generating alphabet, and implies solvability of the word
problem by making the second word empty.

## References

* J. McCool, *Unsolvable problems in groups with solvable word problem*, Canadian Journal of
  Mathematics 22 (1970), 836–838, [doi:10.4153/CJM-1970-094-6](https://doi.org/10.4153/CJM-1970-094-6),
  §1, p. 836, for the definition of the power problem.
-/

public section

namespace Cslib.Decidability.GroupPowerProblem

open MathlibExt.GroupTheory.WordProblemSolvableShared (WordProblemSolvable
  exists_computable_word_translation)

export MathlibExt.GroupTheory.WordProblemSolvableShared (Word)

variable {G : Type*} [Group G] {m n : ℕ}

/-- The **power problem** asks whether the first word's value is an integer power of the second
word's value. The homomorphism `φ` evaluates words; when it is surjective this concerns all
of the group. -/
@[expose] def powerProblem (φ : FreeGroup (Fin n) →* G) (xy : Word n × Word n) : Prop :=
  φ (FreeGroup.mk xy.1) ∈ Subgroup.zpowers (φ (FreeGroup.mk xy.2))

/-- The power problem for `φ` is solvable if a multi-stack Turing machine decides it on all
pairs of signed words in their standard `Primcodable` encoding. For surjective `φ`, this is
solvability for the given finite generators of the group. -/
@[expose] def PowerProblemSolvable (φ : FreeGroup (Fin n) →* G) : Prop :=
  TM2Decidable (powerProblem φ)

/-- Asking whether `x` is a power of the empty word is exactly the word problem for `x`. -/
@[simp] theorem powerProblem_nil_right (φ : FreeGroup (Fin n) →* G) (x : Word n) :
    powerProblem φ (x, []) ↔ φ (FreeGroup.mk x) = 1 := by
  simp [powerProblem, ← FreeGroup.one_eq_mk, Subgroup.zpowers_one_eq_bot]

/-- Solvability of the power problem implies solvability of the word problem for the same
word evaluation map. -/
theorem PowerProblemSolvable.wordProblemSolvable {φ : FreeGroup (Fin n) →* G}
    (h : PowerProblemSolvable φ) : WordProblemSolvable φ :=
  ComputablePred.computable_of_manyOneReducible
    ⟨fun x ↦ (x, []), Computable.id.pair (Computable.const []),
      fun x ↦ (powerProblem_nil_right φ x).symm⟩
    (tm2Decidable_iff_computablePred.mp h)

/-- Transfer a solution from a surjective evaluation `ψ` to any finite signed-word evaluation
`φ` in the same group. A decider can translate both words before invoking the solution for `ψ`. -/
theorem PowerProblemSolvable.of_surjective {φ : FreeGroup (Fin m) →* G}
    {ψ : FreeGroup (Fin n) →* G} (h : PowerProblemSolvable ψ)
    (hψ : Function.Surjective ψ) : PowerProblemSolvable φ := by
  obtain ⟨f, hf, he⟩ := exists_computable_word_translation φ hψ
  exact tm2Decidable_of_manyOneReducible
    ⟨fun xy ↦ (f xy.1, f xy.2), (hf.comp Computable.fst).pair (hf.comp Computable.snd),
      fun xy ↦ by simp only [powerProblem, he]⟩ h

/-- For two finite generating alphabets of the same group, the power problem is solvable over
one alphabet if and only if it is solvable over the other. One can hard-code a representative
word for each generator and translate both input words before invoking the other decider. -/
theorem powerProblemSolvable_iff {φ : FreeGroup (Fin m) →* G} {ψ : FreeGroup (Fin n) →* G}
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) :
    PowerProblemSolvable φ ↔ PowerProblemSolvable ψ :=
  ⟨fun h ↦ h.of_surjective hφ, fun h ↦ h.of_surjective hψ⟩

end Cslib.Decidability.GroupPowerProblem
