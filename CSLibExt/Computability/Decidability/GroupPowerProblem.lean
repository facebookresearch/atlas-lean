/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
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

open MathlibExt.GroupTheory.WordProblemSolvableShared (WordProblemSolvable)

variable {G : Type*} [Group G] {m n : ℕ}

/-- A finite signed word in `n` generator symbols. The sign `true` denotes a generator and
`false` denotes its inverse, as in `FreeGroup.mk`. -/
abbrev Word (n : ℕ) := List (Fin n × Bool)

/-- The **power problem** asks whether the first word's value is an integer power of the second
word's value. The homomorphism `φ` evaluates words; when it is surjective this concerns all
of the group. -/
@[expose] def powerProblem (φ : FreeGroup (Fin n) →* G) (xy : Word n × Word n) : Prop :=
  φ (FreeGroup.mk xy.1) ∈ Subgroup.zpowers (φ (FreeGroup.mk xy.2))

/-- The power problem for `φ` is solvable if a multi-stack Turing machine decides it on all
pairs of signed words. For surjective `φ`, this is solvability for the given finite generators
of the group. -/
@[expose] def PowerProblemSolvable (φ : FreeGroup (Fin n) →* G) : Prop :=
  TM2Decidable (powerProblem φ)

/-- Asking whether `x` is a power of the empty word is exactly the word problem for `x`. -/
@[simp] theorem powerProblem_nil_right (φ : FreeGroup (Fin n) →* G) (x : Word n) :
    powerProblem φ (x, []) ↔ φ (FreeGroup.mk x) = 1 := by
  simp [powerProblem, ← FreeGroup.one_eq_mk, Subgroup.zpowers_one_eq_bot]

private theorem computablePred_preimage {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred (fun x ↦ p (f x)) := by
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.mp hp
  exact ComputablePred.computable_iff.mpr ⟨g ∘ f, hg.comp hf, rfl⟩

/-- Solvability of the power problem implies solvability of the word problem for the same
word evaluation map. -/
theorem PowerProblemSolvable.wordProblemSolvable {φ : FreeGroup (Fin n) →* G}
    (h : PowerProblemSolvable φ) : WordProblemSolvable φ :=
  (computablePred_preimage (tm2Decidable_iff_computablePred.mp h)
    (Computable.id.pair (Computable.const ([] : Word n)))).of_eq (powerProblem_nil_right φ)

private def replaceLetter (images : Fin m → Word n) (a : Fin m × Bool) : Word n :=
  if a.2 then images a.1 else FreeGroup.invRev (images a.1)

private def replaceWord (images : Fin m → Word n) (xs : Word m) : Word n :=
  (xs.map (replaceLetter images)).flatten

private theorem primrec_lookup (words : Fin m → Word n) :
    Primrec (fun a : Fin m × Bool ↦ words a.1) := by
  refine ((Primrec.list_getD ([] : Word n)).comp (Primrec.const (List.ofFn words))
    (Primrec.fin_val.comp Primrec.fst)).of_eq ?_
  intro a
  have ha : (a.1 : ℕ) < (List.ofFn words).length := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem_ofFn]
  rfl

private theorem computable_replaceWord (images : Fin m → Word n) :
    Computable (replaceWord images) := by
  have h : Primrec (replaceLetter images) := by
    refine (Primrec.cond Primrec.snd (primrec_lookup images)
      (primrec_lookup (fun i ↦ FreeGroup.invRev (images i)))).of_eq ?_
    intro a
    rcases a with ⟨i, b⟩
    cases b <;> rfl
  exact (Primrec.list_flatten.comp (Primrec.list_map Primrec.id
    (Primrec₂.mk (h.comp Primrec.snd)))).to_comp

private theorem eval_replaceWord {φ : FreeGroup (Fin m) →* G} {ψ : FreeGroup (Fin n) →* G}
    (images : Fin m → Word n) (h : ∀ i, ψ (FreeGroup.mk (images i)) = φ (FreeGroup.of i))
    (w : Word m) : ψ (FreeGroup.mk (replaceWord images w)) = φ (FreeGroup.mk w) := by
  have letter (a : Fin m × Bool) : ψ (FreeGroup.mk (replaceLetter images a)) =
      φ (FreeGroup.mk [a]) := by
    rcases a with ⟨i, b⟩
    cases b
    · simp [replaceLetter, FreeGroup.mk_eq_inv_of, ← FreeGroup.inv_mk, h]
    · simp [replaceLetter, FreeGroup.mk_eq_of, h]
  induction w with
  | nil => simp [replaceWord, ← FreeGroup.one_eq_mk]
  | cons a w ih =>
    change ψ (FreeGroup.mk (replaceLetter images a ++ replaceWord images w)) =
      φ (FreeGroup.mk ([a] ++ w))
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, letter, ih]

private theorem transfer {φ : FreeGroup (Fin m) →* G} {ψ : FreeGroup (Fin n) →* G}
    (hψ : Function.Surjective ψ) (h : PowerProblemSolvable ψ) : PowerProblemSolvable φ := by
  have reps (g : G) : ∃ w : Word n, ψ (FreeGroup.mk w) = g := by
    obtain ⟨y, rfl⟩ := hψ g
    induction y using Quot.ind with
    | mk w => exact ⟨w, rfl⟩
  choose images hi using fun i : Fin m ↦ reps (φ (FreeGroup.of i))
  have hc := computable_replaceWord images
  refine tm2Decidable_iff_computablePred.mpr
    ((computablePred_preimage (tm2Decidable_iff_computablePred.mp h)
      ((hc.comp Computable.fst).pair (hc.comp Computable.snd))).of_eq ?_)
  intro xy
  simp only [powerProblem, eval_replaceWord images hi]

/-- For two finite generating alphabets of the same group, the power problem is solvable over
one alphabet if and only if it is solvable over the other. One can hard-code a representative
word for each generator and translate both input words before invoking the other decider. -/
theorem powerProblemSolvable_iff (φ : FreeGroup (Fin m) →* G) (ψ : FreeGroup (Fin n) →* G)
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) :
    PowerProblemSolvable φ ↔ PowerProblemSolvable ψ :=
  ⟨transfer hφ, transfer hψ⟩

end Cslib.Decidability.GroupPowerProblem
