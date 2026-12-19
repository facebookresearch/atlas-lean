/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueriesConstants
public import CSLibExt.Databases.Datalog.Fixpoint

/-!
# Containment of a conjunctive query in a Datalog query via the canonical database

A conjunctive query `Q` is contained in a Datalog query `(P, T)` exactly when the frozen head of
`Q` is an answer of `(P, T)` on the canonical database of `Q`, frozen above every constant of `Q`
and of `P`. One direction applies the containment to the canonical database. For the other, an
assignment satisfying `Q` in a database `D` reads back as a map of values that fixes the
constants of `P` and sends the canonical database into `D`, and Datalog answers are preserved
under such maps.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Corollaries 15.6 and 36.6.
-/

@[expose] public section

namespace Cslib.Databases.Datalog

open Cslib.Databases.ConjunctiveQueries (DB Assign)
open Cslib.Databases.ConjunctiveQueries.WithConstants

/-- Facts of the minimum model are preserved by a map `h` of values that fixes the constants of
every rule of `P` and sends the facts of `I` to facts of `J`. -/
private theorem map_mem_minModel {P : Program} {I J : Set Fact} {h : ℕ → ℕ}
    (hc : ∀ R ∈ P, ∀ c ∈ R.query.consts, h c = c) (hIJ : ∀ f ∈ I, (f.1, f.2.map h) ∈ J)
    {f : Fact} (hf : f ∈ P.minModel I) : (f.1, f.2.map h) ∈ P.minModel J := by
  have hJ : P.IsModel (P.minModel J) := (P.isLeast_minModel J).1.2
  have hev : ∀ R ∈ P, ∀ (σ : Assign) (t : Term), (∀ c, t = .const c → c ∈ R.query.consts) →
      t.eval (h ∘ σ) = h (t.eval σ) := by
    intro R hR σ t ht
    cases t with
    | var v => rfl
    | const c => exact (hc R hR c (ht c rfl)).symm
  let M : Set Fact := {g | (g.1, g.2.map h) ∈ P.minModel J}
  have hM : P.IsModel M := by
    intro R hR σ hb
    have hb' : BodyHolds (P.minModel J) R.query (h ∘ σ) := by
      intro a ha
      have e : a.2.map (Term.eval (h ∘ σ)) = (a.2.map (Term.eval σ)).map h := by
        rw [List.map_map]
        refine List.map_congr_left fun t ht => hev R hR σ t fun c hct => ?_
        subst hct
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr
          ⟨_, ht, List.mem_singleton_self c⟩⟩)
      rw [e]
      exact hb a ha
    have hconc := hJ R hR (h ∘ σ) hb'
    have e : R.query.head.map (Term.eval (h ∘ σ)) = (R.query.head.map (Term.eval σ)).map h := by
      rw [List.map_map]
      refine List.map_congr_left fun t ht => hev R hR σ t fun c hct => ?_
      subst hct
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, ht, List.mem_singleton_self c⟩)
    rw [e] at hconc
    exact hconc
  exact (P.isLeast_minModel I).2
    ⟨fun g hg => show (g.1, g.2.map h) ∈ P.minModel J from P.subset_minModel J (hIJ g hg), hM⟩ hf

/-- **Containment of a conjunctive query in a Datalog query via the canonical database.** Let
`Q` be a conjunctive query with constants, `(P, T)` a Datalog query and `N` a natural number
above every constant of `Q` and of every rule of `P`, so that freezing each variable `v` of `Q`
to `N + v` (`freeze N`) sends the variables of `Q` injectively to values that are not constants
of `Q` or `P`. Then `Q` is contained in `(P, T)`, that is, every answer of `Q` on every database
`D` is an answer of `(P, T)` on the facts of `D`, if and only if the frozen head of `Q` is an
answer of `(P, T)` on the canonical database `canonDB N Q`, the frozen body of `Q`.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Corollaries 15.6 and 36.6. -/
theorem contained_iff_mem_minModel_canonDB (Q : Query) (P : Program) (T N : ℕ)
    (hQ : ∀ c ∈ Q.consts, c < N) (hP : ∀ R ∈ P, ∀ c ∈ R.query.consts, c < N) :
    (∀ D : DB, ∀ t ∈ answers D Q, (T, t) ∈ P.minModel (ofDB D)) ↔
      (T, Q.head.map (Term.eval (freeze N))) ∈ P.minModel (ofDB (canonDB N Q)) := by
  constructor
  · intro hC
    exact hC (canonDB N Q) _ ⟨freeze N, satisfies_canonDB N Q, rfl⟩
  · rintro hmem D t ⟨σ, hσ, rfl⟩
    let h : ℕ → ℕ := fun c => if N ≤ c then σ (c - N) else c
    have hfix : ∀ c, c < N → h c = c := fun c hc => by simp [h, Nat.not_le.mpr hc]
    have hfreeze : ∀ t : Term, (∀ c, t = .const c → c < N) →
        h (t.eval (freeze N)) = t.eval σ := by
      intro t ht
      cases t with
      | var v =>
        change (if N ≤ N + v then σ (N + v - N) else N + v) = σ v
        simp
      | const c => exact hfix c (ht c rfl)
    have hmap : ∀ f ∈ ofDB (canonDB N Q), (f.1, f.2.map h) ∈ ofDB D := by
      rintro ⟨r, l⟩ hf
      change l ∈ canonDB N Q r at hf
      simp only [canonDB, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at hf
      obtain ⟨b, ⟨hb, rfl⟩, rfl⟩ := hf
      change (b.2.map (Term.eval (freeze N))).map h ∈ D b.1
      rw [List.map_map]
      have e : b.2.map (h ∘ Term.eval (freeze N)) = b.2.map (Term.eval σ) :=
        List.map_congr_left fun t ht => hfreeze t fun c hct => hQ c (by
          subst hct
          exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr
            ⟨_, ht, List.mem_singleton_self c⟩⟩))
      rw [e]
      exact hσ b hb
    have h' := map_mem_minModel (h := h) (fun R hR c hc => hfix c (hP R hR c hc)) hmap hmem
    have e : (Q.head.map (Term.eval (freeze N))).map h = Q.head.map (Term.eval σ) := by
      rw [List.map_map]
      exact List.map_congr_left fun t ht => hfreeze t fun c hct => hQ c (by
        subst hct
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, ht, List.mem_singleton_self c⟩))
    rw [e] at h'
    exact h'

end Cslib.Databases.Datalog
