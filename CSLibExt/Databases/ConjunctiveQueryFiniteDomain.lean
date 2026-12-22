/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueries
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Containment of conjunctive queries over a finite domain

This file extends `CSLibExt.Databases.ConjunctiveQueries` without changing it.

* `ContainedFin n Q Q'`: containment when values range over `{0, …, n - 1}`. Facts of the
  database with other values never matter, so this is containment over the instances whose values
  lie in an `n`-element domain.
* `containedFin_of_hom`: a homomorphism from `Q'` to `Q` gives containment over every finite
  domain.
* `containedFin_clique_loop` and `not_hom_loop_clique`: over `n` values, the query "the relation
  `R` has a loop-free clique on `n + 1` vertices" is contained in "the relation `R` has a loop",
  but there is no homomorphism from the second query to the first. So, unlike `contained_iff_hom`
  over all of `ℕ`, containment over a finite domain does not give a homomorphism.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Section 6.2 and Exercise 6.12.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries

/-- Containment over the `n`-element domain `{0, …, n - 1}`: on every database, every satisfying
assignment of `Q` with values below `n` is matched by a satisfying assignment of `Q'` with values
below `n` producing the same head tuple. -/
def ContainedFin (n : ℕ) (Q Q' : CQ) : Prop :=
  ∀ (D : DB) (σ : Assign), (∀ v, σ v < n) → Satisfies D Q σ →
    ∃ τ : Assign, (∀ v, τ v < n) ∧ Satisfies D Q' τ ∧ Q'.head.map τ = Q.head.map σ

/-- **A homomorphism gives containment over every finite domain.** If some map `h` is a
homomorphism from `Q'` to `Q`, then `Q` is contained in `Q'` over the domain `{0, …, n - 1}`, for
every `n`. Compare Abiteboul, Hull and Vianu, *Foundations of Databases*, Exercise 6.12(a),
p. 138; the bounded-assignment formulation is derived here. -/
theorem containedFin_of_hom {n : ℕ} {Q Q' : CQ} {h : ℕ → ℕ} (hh : Hom Q' Q h) :
    ContainedFin n Q Q' := by
  rintro D σ hσn hσ
  obtain ⟨hhead, hbody⟩ := hh
  refine ⟨σ ∘ h, fun v => hσn (h v), fun a ha => ?_, ?_⟩
  · have hmem : ((a.2.map h).map σ) ∈ D a.1 := hσ _ (hbody a ha)
    rwa [List.map_map] at hmem
  · rw [← List.map_map, hhead]

/-- The atoms `R(i, j)` (relation `0`) for all distinct `i, j ≤ n`: the edges of a loop-free clique
on the vertices `0, …, n`. -/
def cliqueQueryBody (n : ℕ) : List (ℕ × List ℕ) :=
  (List.range (n + 1)).flatMap fun i =>
    (List.range (n + 1)).filterMap fun j => if i = j then none else some (0, [i, j])

/-- The Boolean query "the relation `R` (relation `0`) has a loop-free clique on `n + 1`
vertices". -/
def cliqueQuery (n : ℕ) : CQ := ⟨[], cliqueQueryBody n⟩

/-- The Boolean query "the relation `R` (relation `0`) has a loop": `Q() :- R(z, z)`. -/
def loopQuery : CQ := ⟨[], [(0, [0, 0])]⟩

/-- The atoms of `cliqueQueryBody n` are the `R(i, j)` with `i, j ≤ n` distinct. -/
theorem mem_cliqueQueryBody {n : ℕ} {a : ℕ × List ℕ} :
    a ∈ cliqueQueryBody n ↔ ∃ i < n + 1, ∃ j < n + 1, i ≠ j ∧ a = (0, [i, j]) := by
  simp only [cliqueQueryBody, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, j, hj, hij⟩
    by_cases h : i = j
    · simp [h] at hij
    · simp only [h, ↓reduceIte, Option.some.injEq] at hij
      exact ⟨i, hi, j, hj, h, hij.symm⟩
  · rintro ⟨i, hi, j, hj, h, rfl⟩
    exact ⟨i, hi, j, hj, by simp [h]⟩

/-- **Over `n` values, a loop-free `(n + 1)`-clique forces a loop.** For every `n`, the query
`cliqueQuery n` is contained in `loopQuery` over the domain `{0, …, n - 1}`. Compare Abiteboul,
Hull and Vianu, *Foundations of Databases*, Exercise 6.12(b), p. 138; the clique-and-loop
counterexample is our own construction, and the one-value case is derived here. -/
theorem containedFin_clique_loop (n : ℕ) : ContainedFin n (cliqueQuery n) loopQuery := by
  intro D σ hσn hσ
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (n + 1) => (⟨σ k, hσn k⟩ : Fin n)) (by simp)
  have hval : σ i = σ j := congrArg Fin.val heq
  have hmem := hσ (0, [i, j])
    (mem_cliqueQueryBody.mpr ⟨i, i.isLt, j, j.isLt, fun h => hij (Fin.ext h), rfl⟩)
  refine ⟨fun _ => σ i, fun _ => hσn i, ?_, rfl⟩
  intro a ha
  simp only [loopQuery, List.mem_singleton] at ha
  subst ha
  change [σ i, σ i] ∈ D 0
  have hmem' : [σ i, σ j] ∈ D 0 := hmem
  rwa [← hval] at hmem'

/-- **No homomorphism from the loop to a loop-free clique.** For every `n`, no map is a
homomorphism from `loopQuery` to `cliqueQuery n`. Compare Abiteboul, Hull and Vianu,
*Foundations of Databases*, Exercise 6.12(b), p. 138; the clique-and-loop counterexample is our
own construction, and the one-value case is derived here. -/
theorem not_hom_loop_clique (n : ℕ) : ¬ ∃ h, Hom loopQuery (cliqueQuery n) h := by
  rintro ⟨h, -, hbody⟩
  obtain ⟨i, -, j, -, hij, heq⟩ :=
    mem_cliqueQueryBody.mp (hbody (0, [0, 0]) (by simp [loopQuery]))
  obtain ⟨-, hh⟩ := Prod.mk.inj heq
  obtain ⟨h₁, hh⟩ := List.cons.inj hh
  obtain ⟨h₂, -⟩ := List.cons.inj hh
  exact hij (h₁.symm.trans h₂)

end Cslib.Databases.ConjunctiveQueries
