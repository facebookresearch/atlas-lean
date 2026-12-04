/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/GroupTheory/BooneHigmanEmbedding.lean`,
`LeanEval/GroupTheory/BooneHigmanSimple.lean`, and
`LeanEval/GroupTheory/NovikovUnsolvable.lean` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e), for the definition of word-problem solvability.
Copyright 2026 Lean FRO, LLC.
Author (benchmark submitter): Kim Morrison.
The ATLAS adaptation retains the shared definition in its existing namespace.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Computability.RE
public import Mathlib.GroupTheory.FreeGroup.Reduce

import Mathlib.Basic.Finite.Prod

/-!
# Solvable word problem for a group presentation

`WordProblemSolvable` expresses the computability of the identity predicate on signed words.
The maximal reduction of words on `Fin n` is primitive recursive in the standard list encoding.

## References

* Vivien Cabannes, [the ATLAS proof of `primrec_reduce`][boone-higman], previously a private
  lemma in `MathlibExt.GroupTheory.BooneHigmanEmbedding`.

[boone-higman]: https://github.com/facebookresearch/atlas-lean/blob/11b10f1177f8716626092ca11c270eb546ee35d2/MathlibExt/GroupTheory/BooneHigmanEmbedding.lean#L73-L94
-/

@[expose] public section

namespace MathlibExt.GroupTheory.WordProblemSolvableShared

/-- A signed word on `n` generators, with `true` for a generator and `false` for its inverse. -/
abbrev Word (n : ℕ) := List (Fin n × Bool)

/-- **Solvable word problem.** Let $G$ be a group, $n$ a natural number and $\varphi$ a
homomorphism from the free group on $n$ generators to $G$. The word problem is solvable for
$\varphi$ when the predicate on words $w$ (finite lists of letters, each a generator together
with a sign) given by $\varphi(w) = 1$ in $G$ is computable: some algorithm decides, given a
word $w$, whether $\varphi(w) = 1$.

When $\varphi$ is surjective, for instance the quotient map of a presentation of $G$ on $n$
generators, this is the classical word problem for $G$ with respect to these generators. -/
def WordProblemSolvable {G : Type*} [Group G] {n : ℕ}
    (φ : FreeGroup (Fin n) →* G) : Prop :=
  ComputablePred (fun w : List (Fin n × Bool) => φ (FreeGroup.mk w) = 1)

/-- A signed word evaluated by `φ` can be translated computably to a word with the same value
under a surjective evaluation `ψ`. Only the target alphabet needs to generate the group: choose
one representative of each source generator and substitute its reversed inverse for a negative
letter. -/
theorem exists_computable_word_translation {G : Type*} [Group G] {m n : ℕ}
    (φ : FreeGroup (Fin m) →* G) {ψ : FreeGroup (Fin n) →* G}
    (hψ : Function.Surjective ψ) :
    ∃ f : Word m → Word n, Computable f ∧ ∀ w, ψ (FreeGroup.mk (f w)) = φ (FreeGroup.mk w) := by
  classical
  have repr (i : Fin m) : ∃ w : Word n, ψ (FreeGroup.mk w) = φ (FreeGroup.of i) := by
    obtain ⟨v, hv⟩ := hψ (φ (FreeGroup.of i))
    exact ⟨v.toWord, by rw [FreeGroup.mk_toWord, hv]⟩
  choose images himages using repr
  let letter (a : Fin m × Bool) : Word n :=
    if a.2 then images a.1 else FreeGroup.invRev (images a.1)
  refine ⟨List.flatMap letter, (Primrec.list_flatMap Primrec.id
    ((Primrec.dom_finite letter).comp₂ Primrec₂.right)).to_comp, ?_⟩
  have he (a : Fin m × Bool) : ψ (FreeGroup.mk (letter a)) = φ (FreeGroup.mk [a]) := by
    obtain ⟨i, b⟩ := a
    cases b
    · simp [letter, ← FreeGroup.inv_mk, FreeGroup.mk_eq_inv_of, himages]
    · simp [letter, FreeGroup.mk_eq_of, himages]
  intro w
  induction w with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons a w ih =>
    change ψ (FreeGroup.mk (letter a ++ w.flatMap letter)) = φ (FreeGroup.mk ([a] ++ w))
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, he, ih]

end MathlibExt.GroupTheory.WordProblemSolvableShared

end

namespace MetaMathlibExt

open FreeGroup
open MathlibExt.GroupTheory.WordProblemSolvableShared (Word)

/-- **Primitive recursiveness of free-group word reduction.** For every natural number `n`,
the maximal reduction of a finite list of generators from `Fin n` paired with Boolean signs
is primitive recursive in Mathlib's standard encoding. -/
public theorem primrec_free_group_reduce {n : ℕ} :
    Primrec (reduce : List (Fin n × Bool) → List (Fin n × Bool)) := by
  open Primrec in
  have step : Primrec (fun p : (Fin n × Bool) × Word n =>
      List.casesOn (motive := fun _ => Word n) p.2 [p.1] fun hd tl =>
        if p.1.1 = hd.1 ∧ p.1.2 = !hd.2 then tl else p.1 :: hd :: tl) := by
    refine list_casesOn (α := (Fin n × Bool) × Word n) (β := Fin n × Bool) (σ := Word n)
      (h := fun p q => if p.1.1 = q.1.1 ∧ p.1.2 = !q.1.2 then q.2 else p.1 :: q.1 :: q.2)
      snd (list_cons.comp fst (const ([] : Word n))) ?_
    have hfirst : Primrec (fun p : ((Fin n × Bool) × Word n) × ((Fin n × Bool) × Word n) =>
        p.1.1) := fst.comp fst
    have hnext : Primrec (fun p : ((Fin n × Bool) × Word n) × ((Fin n × Bool) × Word n) =>
        p.2.1) := fst.comp snd
    have hgen := Primrec.eq.comp (fst.comp hfirst) (fst.comp hnext)
    have hsign := Primrec.eq.comp (snd.comp hfirst) (Primrec.not.comp (snd.comp hnext))
    exact (Primrec.ite (hgen.and hsign) (snd.comp snd)
      (list_cons.comp (fst.comp fst) (list_cons.comp (fst.comp snd) (snd.comp snd)))).to₂
  refine (Primrec.list_foldr Primrec.id (Primrec.const []) (step.comp₂ Primrec₂.right)).of_eq ?_
  intro w
  simp only [id_eq]
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.foldr_cons, ih, reduce.cons]

end MetaMathlibExt
