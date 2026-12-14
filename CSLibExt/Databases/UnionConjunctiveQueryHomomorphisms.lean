/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.ConjunctiveQueryHomomorphisms

/-!
# Unions of conjunctive queries are preserved under homomorphisms

An answer of a union of conjunctive queries is an answer of one disjunct under some assignment
`σ`. A database homomorphism `h` fixing the constants of the union that lie in the active domain
of the source turns `σ` into the assignment `h ∘ σ` for the same disjunct on the target. Every
constant of a satisfied body atom, and every constant of the head, lies in the active domain of
the source, so `h` fixes it. Disjuncts may have constants in the head, which covers equality
atoms `y = a`.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Proposition 28.10 (p. 257).
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

/-- **Unions of conjunctive queries are preserved under homomorphisms.** Let `U` be a union of
conjunctive queries with constants, given as the list of its disjuncts, in which any head or body
term may be a constant, and let `C` contain every constant of every disjunct. For databases `D`,
`D'` and tuples `a`, `b`, if `(D, a) →_C (D', b)` (`DatabaseHom`: a map of the active domain of
`D` into that of `D'` that is the identity on the constants of `C` in it, sends every fact of `D`
to a fact of `D'` and `a` to `b`) and `a` is an answer of `U` on `D`, then `b` is an answer of
`U` on `D'`. No admissibility is needed: heads may contain constants, which covers disjuncts with
equality atoms `y = a`, and disjuncts may have different head lengths.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Proposition 28.10 (p. 257). -/
theorem mem_uanswers_of_databaseHom (U : List Query) (C : Finset ℕ)
    (hC : ∀ q ∈ U, ∀ c ∈ q.consts, c ∈ C) (D D' : DB) (a b : List ℕ)
    (hhom : DatabaseHom C D D' a b) (ha : a ∈ uanswers D U) : b ∈ uanswers D' U := by
  obtain ⟨q, hq, σ, hσ, hhead⟩ := ha
  obtain ⟨-, haD, -, h, -, hconst, hfact, hab⟩ := hhom
  have hev : ∀ t : Term, (∀ c, t = .const c → c ∈ databaseActiveDomain D) →
      (∀ c, t = .const c → c ∈ q.consts) → t.eval (h ∘ σ) = h (t.eval σ) := by
    intro t hD hq'
    cases t with
    | var v => rfl
    | const c => exact (hconst c (hC q hq c (hq' c rfl)) (hD c rfl)).symm
  refine ⟨q, hq, h ∘ σ, fun x hx => ?_, ?_⟩
  · have hrow := hfact x.1 _ (hσ x hx)
    have e : x.2.map (Term.eval (h ∘ σ)) = (x.2.map (Term.eval σ)).map h := by
      rw [List.map_map]
      refine List.map_congr_left fun t ht => hev t (fun c hct => ?_) (fun c hct => ?_)
      · subst hct
        exact ⟨x.1, _, hσ x hx, List.mem_map.mpr ⟨_, ht, rfl⟩⟩
      · subst hct
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr
          ⟨_, ht, List.mem_singleton_self c⟩⟩)
    rw [e]
    exact hrow
  · rw [← hab, ← hhead, List.map_map]
    refine List.map_congr_left fun t ht => hev t (fun c hct => ?_) (fun c hct => ?_)
    · subst hct
      exact haD _ (hhead ▸ List.mem_map.mpr ⟨_, ht, rfl⟩)
    · subst hct
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, ht, List.mem_singleton_self c⟩)

end Cslib.Databases.ConjunctiveQueries.WithConstants
