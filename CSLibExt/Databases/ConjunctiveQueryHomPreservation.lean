/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueriesConstants

/-!
# Conjunctive queries are preserved under homomorphisms

If `t` is an answer of a conjunctive query `Q` on a database `D`, and `f` maps every fact of `D`
to a fact of a database `D'` while fixing every constant of `Q`, then `t.map f` is an answer of
`Q` on `D'`. This file works with the queries, databases and answer sets of
`CSLibExt.Databases.ConjunctiveQueriesConstants` and does not change them.

* `DBHom C D D' f`: `f` is the identity on the set `C` of domain elements and maps every fact
  `R(a₁, …, aₙ)` of `D` to the fact `R(f a₁, …, f aₙ)` of `D'`.
* `PreservedUnderHom C q`: a query `q`, given as a map from databases to sets of tuples, is
  preserved under the database homomorphisms fixing `C`.
* `WithConstants.map_mem_answers_of_hom`, `WithConstants.preservedUnderHom`: a conjunctive query
  with constants is preserved under the database homomorphisms fixing its constants.
* `map_mem_answers_of_hom`: a constant-free conjunctive query is preserved under every database
  homomorphism.

The source writes `(D, ā) →_C (D', b̄)` for a homomorphism from `D` and `ā`, with every constant
outside `C` first replaced by a variable (its notation `V_C`), to `D'` and `b̄`. Here such a
homomorphism is encoded, as our own choice, by a map `f : ℕ → ℕ` on domain elements that fixes
`C` and sends `ā` to `b̄`; `V_C` is not formalized. Assignments range over all of `ℕ`, not over
the active domain, and no safety condition is imposed on queries.

## References

* M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Principles of Databases*,
  preliminary version, July 8, 2022, Chapter 13: Proposition 13.6 and Definition 13.5 (p. 102),
  with the notation `V_C` and `→_C` introduced on p. 101.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries

/-- A database homomorphism fixing `C`: `f` is the identity on every element of `C` and maps
every fact `R(a₁, …, aₙ)` of `D` (a tuple of `D R`) to a fact `R(f a₁, …, f aₙ)` of `D'`.
The map `f` is total on `ℕ`, and its values off the facts of `D` and off `C` are unconstrained.
This encoding of the source's `→_C` is our own. -/
def DBHom (C : Set ℕ) (D D' : DB) (f : ℕ → ℕ) : Prop :=
  (∀ c ∈ C, f c = c) ∧ ∀ (r : ℕ), ∀ u ∈ D r, u.map f ∈ D' r

/-- A query `q`, given as a map from databases to sets of tuples, is preserved under the
database homomorphisms fixing `C`: for all databases `D`, `D'` and every `f` with
`DBHom C D D' f`, every tuple `t ∈ q D` gives `t.map f ∈ q D'`. Compare Definition 13.5,
p. 102 of Arenas, Barceló, Libkin, Martens and Pieris, *Principles of Databases*; the encoding
of queries and of `→_C` is our own. -/
def PreservedUnderHom (C : Set ℕ) (q : DB → Set (List ℕ)) : Prop :=
  ∀ (D D' : DB) (f : ℕ → ℕ), DBHom C D D' f → ∀ t ∈ q D, t.map f ∈ q D'

/-- A database homomorphism fixing `C` also fixes every subset of `C`. -/
theorem DBHom.mono {C C' : Set ℕ} {D D' : DB} {f : ℕ → ℕ} (hf : DBHom C D D' f)
    (hC : C' ⊆ C) : DBHom C' D D' f :=
  ⟨fun c hc => hf.1 c (hC hc), hf.2⟩

/-- Preservation under the homomorphisms fixing `C` implies preservation under those fixing
any superset `C'` of `C`. -/
theorem PreservedUnderHom.mono {C C' : Set ℕ} {q : DB → Set (List ℕ)}
    (hq : PreservedUnderHom C q) (hC : C ⊆ C') : PreservedUnderHom C' q :=
  fun D D' f hf => hq D D' f (hf.mono hC)

/-- **A constant-free conjunctive query is preserved under every database homomorphism.** If
`t ∈ answers D Q` and `f` maps every fact of `D` to a fact of `D'`, then
`t.map f ∈ answers D' Q`. No constant needs to be fixed (`C = ∅`). Assignments range over all
of `ℕ`; no safety condition is assumed. Compare Proposition 13.6, p. 102 of Arenas, Barceló,
Libkin, Martens and Pieris, *Principles of Databases*; this constant-free form is derived here. -/
theorem map_mem_answers_of_hom {D D' : DB} {Q : CQ} {f : ℕ → ℕ} (hf : DBHom ∅ D D' f)
    {t : List ℕ} (ht : t ∈ answers D Q) : t.map f ∈ answers D' Q := by
  obtain ⟨σ, hσ, rfl⟩ := ht
  refine ⟨f ∘ σ, fun a ha => ?_, by rw [List.map_map]⟩
  rw [← List.map_map]
  exact hf.2 a.1 _ (hσ a ha)

namespace WithConstants

/-- Evaluating a term under `f ∘ σ` is applying `f` to its value under `σ`, when `f` fixes the
constants of the term. -/
theorem Term.eval_comp {f : ℕ → ℕ} (σ : Assign) {s : Term} (hs : ∀ c ∈ s.consts, f c = c) :
    s.eval (f ∘ σ) = f (s.eval σ) := by
  cases s with
  | var v => rfl
  | const c => exact (hs c (by simp [Term.consts])).symm

/-- Evaluating a list of terms under `f ∘ σ` is mapping `f` over its values under `σ`, when `f`
fixes every constant of the list. -/
theorem Term.map_eval_comp {f : ℕ → ℕ} (σ : Assign) {l : List Term}
    (hl : ∀ c ∈ l.flatMap Term.consts, f c = c) :
    l.map (Term.eval (f ∘ σ)) = (l.map (Term.eval σ)).map f := by
  rw [List.map_map]
  refine List.map_congr_left fun s hs => ?_
  exact Term.eval_comp σ fun c hc => hl c (List.mem_flatMap.mpr ⟨s, hs, hc⟩)

/-- **Every conjunctive query with constants is preserved under homomorphisms.** If
`t ∈ answers D Q` and `f` fixes every constant of `Q` and maps every fact of `D` to a fact of
`D'` (`DBHom {c | c ∈ Q.consts} D D' f`), then `t.map f ∈ answers D' Q`. Assignments range over
all of `ℕ`; no safety condition is assumed, and `t` need not lie in the active domain of `D`.
Compare Proposition 13.6, p. 102 of Arenas, Barceló, Libkin, Martens and Pieris, *Principles of
Databases*; the formulation with `DBHom`, with assignments over all of `ℕ` and no safety
condition, is derived here. -/
theorem map_mem_answers_of_hom {D D' : DB} {Q : Query} {f : ℕ → ℕ}
    (hf : DBHom {c | c ∈ Q.consts} D D' f) {t : List ℕ} (ht : t ∈ answers D Q) :
    t.map f ∈ answers D' Q := by
  obtain ⟨σ, hσ, rfl⟩ := ht
  refine ⟨f ∘ σ, fun a ha => ?_, ?_⟩
  · rw [Term.map_eval_comp σ fun c hc => hf.1 c ?_]
    · exact hf.2 a.1 _ (hσ a ha)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hc⟩)
  · exact Term.map_eval_comp σ fun c hc => hf.1 c (List.mem_append_left _ hc)

/-- **Every conjunctive query with constants is preserved under homomorphisms**, in the form of
`PreservedUnderHom`: the answer-set map `D ↦ answers D Q` is preserved under the database
homomorphisms fixing the constants of `Q`. Assignments range over all of `ℕ`; no safety
condition is assumed. Compare Proposition 13.6, p. 102 of Arenas, Barceló, Libkin, Martens and
Pieris, *Principles of Databases*; the formulation with `DBHom`, with assignments over all of `ℕ`
and no safety condition, is derived here. -/
theorem preservedUnderHom (Q : Query) :
    PreservedUnderHom {c | c ∈ Q.consts} (fun D => answers D Q) :=
  fun _ _ _ hf _ ht => map_mem_answers_of_hom hf ht

end WithConstants

end Cslib.Databases.ConjunctiveQueries
