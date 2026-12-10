/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StableModelExistenceDefs
public import CSLibExt.Languages.LogicProgramming.NormalProgram.SetSemantics
public import Mathlib.Order.Defs.Unbundled

/-!
# Stable models are minimal models

`Cslib.LogicProgramming.NormalProgram.toStableModelInstance` represents finite ground normal
programs for the Gelfond–Lifschitz reduct.

## Main results

`Cslib.LogicProgramming.NormalProgram.isMinimalModel_of_isStableModel` proves inclusion
minimality among arbitrary sets of atoms and classifies the minimal and stable models of
`p ← not q`, `q ← not r`.

## References

- M. Gelfond and V. Lifschitz, "The stable model semantics for logic programming",
  ICLP/SLP 1988, pp. 1070–1080, Theorem 1 (https://www.cs.utexas.edu/~vl/papers/stable.ps).
- V. Lifschitz, "Foundations of logic programming", 1996, Proposition 3.18 and example (49)
  (https://www.cs.utexas.edu/~vl/papers/flp.ps).
- P. Hitzler, "Operator-based semantics for logic programs", TU Dresden lecture notes,
  2004/05, Theorem 2.22(ii)
  (https://people.cs.ksu.edu/~hitzler/topics/teaching/ws04/plecture.pdf).
-/

@[expose] public section

namespace Cslib.LogicProgramming.NormalProgram

open MetaMathlibExt.Complexity.NPComplete.StableModelExistence

/-- List representation of a finite ground normal program for the Gelfond–Lifschitz reduct. -/
noncomputable def toStableModelInstance (P : NormalProgram ℕ) : StableModelExistenceInstance :=
  P.toList.map fun r => (r.head, r.pos.toList, r.neg.toList)

private theorem mem_reduct_iff (P : NormalProgram ℕ) (M : Finset ℕ)
    (C : Cslib.Logic.LegacyPL.CNFClause) :
    C ∈ reduct P.toStableModelInstance M ↔
      ∃ r ∈ P, (∀ a ∈ r.neg, a ∉ M) ∧
        (r.head, true) :: r.pos.toList.map (fun a => (a, false)) = C := by
  classical
  simp [reduct, toStableModelInstance, List.mem_map, List.mem_filter, List.all_eq_true, and_assoc]

private theorem rule_body_iff (r : GroundRule ℕ) (S : Finset ℕ) :
    (∀ l ∈ (r.head, true) :: r.pos.toList.map (fun a => (a, false)),
      l.2 = false → l.1 ∈ S) ↔ r.pos ⊆ S := by
  simp [List.mem_map]
  rfl

private theorem mem_derive_reduct_iff (P : NormalProgram ℕ) (M S : Finset ℕ) (x : ℕ) :
    x ∈ Cslib.Algorithms.SAT.Horn.derive (reduct P.toStableModelInstance M) S ↔
      ∃ r ∈ P, (∀ a ∈ r.neg, a ∉ M) ∧ r.pos ⊆ S ∧ r.head = x := by
  rw [Cslib.Algorithms.SAT.Horn.mem_derive]
  constructor
  · rintro ⟨C, hC, hb, hx⟩
    obtain ⟨r, hr, hn, rfl⟩ := (mem_reduct_iff P M C).1 hC
    refine ⟨r, hr, hn, (rule_body_iff r S).1 hb, ?_⟩
    exact (by simpa using hx : x = r.head).symm
  · rintro ⟨r, hr, hn, hp, rfl⟩
    refine ⟨_, (mem_reduct_iff P M _).2 ⟨r, hr, hn, rfl⟩,
      (rule_body_iff r S).2 hp, ?_⟩
    simp

private theorem model_of_stable (P : NormalProgram ℕ) (M : Finset ℕ)
    (hM : IsStableModel P.toStableModelInstance M) : P.IsModel (M : Set ℕ) := by
  unfold IsStableModel at hM
  have hclosed : Cslib.Algorithms.SAT.Horn.derive (reduct P.toStableModelInstance M) M ⊆ M := by
    simpa only [hM] using
      Cslib.Algorithms.SAT.Horn.derive_close_subset (reduct P.toStableModelInstance M) ∅
  intro r hr hb
  exact hclosed ((mem_derive_reduct_iff P M M r.head).2 ⟨r, hr, hb.2, hb.1, rfl⟩)

private theorem minimal_of_stable (P : NormalProgram ℕ) (M : Finset ℕ)
    (hM : IsStableModel P.toStableModelInstance M) : Minimal P.IsModel (M : Set ℕ) := by
  classical
  refine ⟨model_of_stable P M hM, ?_⟩
  intro K hK hKM
  let S := M.filter (· ∈ K)
  have hS : (S : Set ℕ) = K := by
    ext a
    simp only [S, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hKM h, h⟩⟩
  have hclosed : Cslib.Algorithms.SAT.Horn.derive (reduct P.toStableModelInstance M) S ⊆ S := by
    intro x hx
    obtain ⟨r, hr, hn, hp, rfl⟩ := (mem_derive_reduct_iff P M S x).1 hx
    have hh : r.head ∈ K := hK r hr ⟨fun a ha => hS ▸ hp ha,
      fun a ha hk => hn a ha (hKM hk)⟩
    exact Finset.mem_filter.mpr ⟨hKM hh, hh⟩
  have hleast := Cslib.Algorithms.SAT.Horn.close_subset (Finset.empty_subset S) hclosed
  unfold IsStableModel at hM
  rw [hM] at hleast
  intro a ha
  rw [← hS]
  exact hleast ha

private def exampleProgram : NormalProgram ℕ := {⟨0, ∅, {1}⟩, ⟨1, ∅, {2}⟩}

private theorem example_model_iff (I : Set ℕ) :
    exampleProgram.IsModel I ↔ (1 ∉ I → 0 ∈ I) ∧ (2 ∉ I → 1 ∈ I) := by
  simp [exampleProgram, IsModel, GroundRule.Satisfies, GroundRule.BodyHolds]

private theorem example_minimal_one : Minimal exampleProgram.IsModel ({1} : Set ℕ) := by
  refine ⟨(example_model_iff _).2 (by simp), ?_⟩
  intro K hK hK1
  have h2 : 2 ∉ K := fun h => by simpa using hK1 h
  exact Set.singleton_subset_iff.mpr (((example_model_iff K).1 hK).2 h2)

private theorem example_minimal_pair : Minimal exampleProgram.IsModel ({0, 2} : Set ℕ) := by
  refine ⟨(example_model_iff _).2 (by simp), ?_⟩
  intro K hK hK02
  have h1 : 1 ∉ K := fun h => by simpa using hK02 h
  have h0 : 0 ∈ K := ((example_model_iff K).1 hK).1 h1
  have h2 : 2 ∈ K := by
    by_contra h2
    exact h1 (((example_model_iff K).1 hK).2 h2)
  exact Set.insert_subset_iff.mpr ⟨h0, Set.singleton_subset_iff.mpr h2⟩

private theorem example_derive_one (S : Finset ℕ) :
    Cslib.Algorithms.SAT.Horn.derive
      (reduct exampleProgram.toStableModelInstance {1}) S = {1} := by
  ext x
  simp [mem_derive_reduct_iff, exampleProgram, eq_comm]

private theorem example_stable_one :
    IsStableModel exampleProgram.toStableModelInstance ({1} : Finset ℕ) := by
  unfold IsStableModel
  rw [Cslib.Algorithms.SAT.Horn.close.eq_1, example_derive_one, ite_eq_right (by decide)]
  simp only [Finset.empty_union]
  rw [Cslib.Algorithms.SAT.Horn.close.eq_1, example_derive_one, ite_eq_left (by decide)]

private theorem example_derive_pair (S : Finset ℕ) :
    Cslib.Algorithms.SAT.Horn.derive
      (reduct exampleProgram.toStableModelInstance {0, 2}) S = {0} := by
  ext x
  simp [mem_derive_reduct_iff, exampleProgram, eq_comm]

private theorem example_not_stable_pair :
    ¬IsStableModel exampleProgram.toStableModelInstance ({0, 2} : Finset ℕ) := by
  have hc : Cslib.Algorithms.SAT.Horn.close
      (reduct exampleProgram.toStableModelInstance {0, 2}) ∅ = {0} := by
    rw [Cslib.Algorithms.SAT.Horn.close.eq_1, example_derive_pair,
      ite_eq_right (by decide)]
    simp only [Finset.empty_union]
    rw [Cslib.Algorithms.SAT.Horn.close.eq_1, example_derive_pair,
      ite_eq_left (by decide)]
  simpa only [IsStableModel, hc] using (by decide : ({0} : Finset ℕ) ≠ {0, 2})

private theorem example_minimal_models (I : Set ℕ) (hI : Minimal exampleProgram.IsModel I) :
    I = {1} ∨ I = {0, 2} := by
  by_cases h1 : 1 ∈ I
  · have hsub : ({1} : Set ℕ) ⊆ I := Set.singleton_subset_iff.mpr h1
    exact Or.inl ((hI.2 example_minimal_one.1 hsub).antisymm hsub)
  · have h0 : 0 ∈ I := ((example_model_iff I).1 hI.1).1 h1
    have h2 : 2 ∈ I := by
      by_contra h2
      exact h1 (((example_model_iff I).1 hI.1).2 h2)
    have hsub : ({0, 2} : Set ℕ) ⊆ I :=
      Set.insert_subset_iff.mpr ⟨h0, Set.singleton_subset_iff.mpr h2⟩
    exact Or.inr ((hI.2 example_minimal_pair.1 hsub).antisymm hsub)

/-- Every stable model of a finite ground normal logic program is an inclusion-minimal model
of that program, among arbitrary sets of atoms. Atoms are labelled by natural numbers to use
the existing stable-model representation; `toStableModelInstance` lists the same rules and
bodies, and `IsStableModel` computes the least model of their Gelfond–Lifschitz reduct.

The converse fails: with `p = 0`, `q = 1`, and `r = 2`, the program `p ← not q`, `q ← not r`
has exactly the minimal models `{q}` and `{p, r}`, and its only stable model is `{q}`.

Sources: M. Gelfond and V. Lifschitz, "The stable model semantics for logic programming",
ICLP/SLP 1988, pp. 1070–1080, Theorem 1 (https://www.cs.utexas.edu/~vl/papers/stable.ps);
V. Lifschitz, "Foundations of logic programming", 1996, Proposition 3.18 and example (49)
(https://www.cs.utexas.edu/~vl/papers/flp.ps); P. Hitzler, "Operator-based semantics for logic
programs", TU Dresden lecture notes, 2004/05, Theorem 2.22(ii)
(https://people.cs.ksu.edu/~hitzler/topics/teaching/ws04/plecture.pdf). -/
public theorem isMinimalModel_of_isStableModel :
    (∀ (P : NormalProgram ℕ) (M : Finset ℕ),
      IsStableModel P.toStableModelInstance M → Minimal P.IsModel (M : Set ℕ)) ∧
    (let P₀ : NormalProgram ℕ := {⟨0, ∅, {1}⟩, ⟨1, ∅, {2}⟩}
     Minimal P₀.IsModel ({1} : Set ℕ) ∧
     Minimal P₀.IsModel ({0, 2} : Set ℕ) ∧
     IsStableModel P₀.toStableModelInstance ({1} : Finset ℕ) ∧
     ¬IsStableModel P₀.toStableModelInstance ({0, 2} : Finset ℕ) ∧
     (∀ I : Set ℕ, Minimal P₀.IsModel I → I = {1} ∨ I = {0, 2}) ∧
     (∀ M : Finset ℕ, IsStableModel P₀.toStableModelInstance M → M = {1}))
    := by
  refine ⟨minimal_of_stable, example_minimal_one, example_minimal_pair, example_stable_one,
    example_not_stable_pair, example_minimal_models, ?_⟩
  intro M hM
  rcases example_minimal_models (M : Set ℕ) (minimal_of_stable exampleProgram M hM) with h | h
  · exact Finset.coe_injective (by simpa using h)
  · have hpair : M = {0, 2} := Finset.coe_injective (by simpa using h)
    subst M
    exact False.elim (example_not_stable_pair hM)

end Cslib.LogicProgramming.NormalProgram
