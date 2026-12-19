/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.Datalog.Fixpoint

/-!
# Datalog queries are monotone and preserved under homomorphisms

A Datalog query `(P, R)` returns, on a database `D`, the tuples `t` with `R(t)` in the minimum
model `P(D)` of `P` containing `D`. Such queries are monotone, and they are preserved under maps
of the domain that fix the constants of `P` and send facts of `D` to facts of `D'`. The condition
on the constants cannot be dropped.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Definition 36.1 and Corollaries 36.6 and 36.7
(pp. 329–334).
-/

@[expose] public section

namespace Cslib.Databases.Datalog

open Cslib.Databases.ConjunctiveQueries.WithConstants

/-- **Answers of a Datalog query.** The answers of the Datalog query `(P, R)` on a set of facts
`D` are the tuples `t` such that `R(t)` lies in the minimum model `P(D)` of `P` containing `D`
(`Program.minModel`). -/
def Program.answers (P : Program) (R : ℕ) (D : Set Fact) : Set (List ℕ) :=
  {t | (R, t) ∈ P.minModel D}

/-- **Constants of a program.** The constants occurring in the head tuple or in a body atom of a
rule of `P`. -/
def Program.consts (P : Program) : Set ℕ :=
  {c | ∃ r ∈ P, Term.const c ∈ r.query.head ∨ ∃ a ∈ r.query.body, Term.const c ∈ a.2}

/-- The minimum model of `P` containing `D` is a model of `P`. -/
theorem Program.isModel_minModel (P : Program) (D : Set Fact) : P.IsModel (P.minModel D) :=
  (P.isLeast_minModel D).1.2

/-- **Datalog queries are monotone.** For a program `P`, a relation name `R` and sets of facts
`D ⊆ D'`, every answer of the Datalog query `(P, R)` on `D` is an answer on `D'`.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Corollary 36.7 (p. 334). -/
theorem Program.answers_mono (P : Program) (R : ℕ) {D D' : Set Fact} (h : D ⊆ D') :
    P.answers R D ⊆ P.answers R D' := fun _ ht =>
  (P.isLeast_minModel D).2 ⟨h.trans (P.subset_minModel D'), P.isModel_minModel D'⟩ ht

/-- Evaluating a term under `h ∘ σ` applies `h` to its value under `σ`, when `h` fixes the
constant of the term, if any. -/
private theorem eval_comp {h : ℕ → ℕ} {σ : ℕ → ℕ} {t : Term}
    (ht : ∀ c, t = Term.const c → h c = c) : t.eval (h ∘ σ) = h (t.eval σ) := by
  cases t with
  | var v => rfl
  | const c => exact (ht c rfl).symm

/-- **Datalog queries are preserved under homomorphisms.** Let `P` be a program and `R` a
relation name. If a map `h` of the domain fixes every constant of `P` and sends every fact of `D`
to a fact of `D'`, then it sends every answer of the Datalog query `(P, R)` on `D` to an answer
on `D'`. The condition on the constants cannot be dropped: some program, sets of facts `D` and
`D'`, map `h` sending the facts of `D` to facts of `D'`, and answer `t` on `D` have `h(t)` not
an answer on `D'`.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Definition 36.1 and Corollary 36.6 (pp. 329–334);
S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, Lemma 12.5.1
(p. 301), for constant-free programs. -/
theorem Program.answers_preserved_under_hom :
    (∀ (P : Program) (R : ℕ) (D D' : Set Fact) (h : ℕ → ℕ), (∀ c ∈ P.consts, h c = c) →
      (∀ f ∈ D, (f.1, f.2.map h) ∈ D') → ∀ t ∈ P.answers R D, t.map h ∈ P.answers R D') ∧
    ∃ (P : Program) (R : ℕ) (D D' : Set Fact) (h : ℕ → ℕ),
      (∀ f ∈ D, (f.1, f.2.map h) ∈ D') ∧ ∃ t ∈ P.answers R D, t.map h ∉ P.answers R D' := by
  refine ⟨fun P R D D' h hc hD t ht => ?_, ?_⟩
  · let M : Set Fact := {f | (f.1, f.2.map h) ∈ P.minModel D'}
    have hDM : D ⊆ M := fun f hf => P.subset_minModel D' (hD f hf)
    have hM : P.IsModel M := by
      intro r hr σ hb
      have hfix : ∀ t ∈ r.query.head, t.eval (h ∘ σ) = h (t.eval σ) := fun t htm =>
        eval_comp fun c hct => hc c ⟨r, hr, Or.inl (hct ▸ htm)⟩
      have hb' : BodyHolds (P.minModel D') r.query (h ∘ σ) := by
        intro a ha
        have hfa : a.2.map (Term.eval (h ∘ σ)) = (a.2.map (Term.eval σ)).map h := by
          rw [List.map_map]
          refine List.map_congr_left fun t htm => ?_
          exact eval_comp fun c hct => hc c ⟨r, hr, Or.inr ⟨a, ha, hct ▸ htm⟩⟩
        rw [hfa]
        exact hb a ha
      have hconc := P.isModel_minModel D' r hr (h ∘ σ) hb'
      change (r.rel, (r.query.head.map (Term.eval σ)).map h) ∈ P.minModel D'
      rw [List.map_map]
      have e : r.query.head.map (Term.eval (h ∘ σ)) = r.query.head.map (h ∘ Term.eval σ) :=
        List.map_congr_left fun t htm => hfix t htm
      rwa [← e]
    exact (P.isLeast_minModel D).2 ⟨hDM, hM⟩ ht
  · let P : Program := [⟨1, ⟨[.var 0], [(0, [.var 0, .const 0])]⟩⟩]
    let h : ℕ → ℕ := fun n => if n = 0 then 2 else n
    refine ⟨P, 1, {(0, [1, 0])}, {(0, [1, 2])}, h, ?_, [1], ?_, ?_⟩
    · intro f hf
      rw [Set.mem_singleton_iff] at hf
      subst hf
      simp [h]
    · have hmod := P.isModel_minModel {(0, [1, 0])}
      have hin : ((0, [1, 0]) : Fact) ∈ P.minModel {(0, [1, 0])} :=
        P.subset_minModel _ (Set.mem_singleton _)
      have := hmod _ (List.mem_singleton_self _) (fun _ => 1) (by
        intro a ha
        simp only [List.mem_singleton] at ha
        subst ha
        exact hin)
      exact this
    · intro hmem
      have hK : P.IsModel {(0, [1, 2])} := by
        intro r hr σ hb
        simp only [P, List.mem_singleton] at hr
        subst hr
        have := hb _ (List.mem_singleton_self _)
        simp [Term.eval] at this
      have hsub := (P.isLeast_minModel {(0, [1, 2])}).2 ⟨subset_rfl, hK⟩ hmem
      simp [h] at hsub

end Cslib.Databases.Datalog
