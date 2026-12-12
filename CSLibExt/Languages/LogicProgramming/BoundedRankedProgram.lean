/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.TwoStageLeastModel

/-!
# Boundedness of ranked ground definite programs

This file is about ground definite programs: sets `P` of ground definite clauses over a type `α`
of ground atoms, as in `CSLibExt.Languages.LogicProgramming.LeastHerbrandModel`. A rank below `d`
for `P` is a map `ρ : α → ℕ` with values below `d` such that every body atom of a clause of `P`
has smaller rank than its head; such a program has no recursion through its clauses. For every
input set `I` of atoms, given as the facts `a ←` for `a ∈ I`, naive evaluation of `P` then reaches
the least Herbrand model after `d` rounds: the program is bounded, with a bound that depends only
on `P`.

## Main results

- `iterate_immediateConsequence_eq_leastModel_of_rank`: with a rank below `d` for `P`,
  `T_Qᵈ(∅)` is the least Herbrand model of `Q = P ∪ {a ← : a ∈ I}` for every input `I`.

## References

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Section 12.3, p. 285, and Exercise 12.29.
-/

@[expose] public section

namespace Cslib.LogicProgramming

variable {α : Type*}

/-- **Ranked ground definite programs are bounded.** Let $P$ be a set of ground definite clauses
over a type $\alpha$ of ground atoms, and let $\rho : \alpha \to \mathbb{N}$ satisfy
$\rho(a) < d$ for every atom $a$ and $\rho(A_j) < \rho(A_0)$ for every clause
$A_0 \leftarrow A_1, \dots, A_n$ of $P$ and every $j$. Then for every set $I$ of ground atoms, with
$Q = P \cup \{a \leftarrow \;:\; a \in I\}$, the $d$-th iterate of the immediate consequence
operator from the empty interpretation is the least Herbrand model: $T_Q^d(\emptyset) = M_Q$.

Compare Abiteboul, Hull and Vianu, *Foundations of Databases*, Section 12.3, p. 285, and
Exercise 12.29, p. 309, stated there for nonrecursive datalog programs; the formulation for
ground definite programs with a bounded rank is derived here. -/
theorem iterate_immediateConsequence_eq_leastModel_of_rank {P : Set (DefiniteClause α)}
    (ρ : α → ℕ) {d : ℕ} (hρ : ∀ a, ρ a < d) (hP : ∀ c ∈ P, ∀ b ∈ c.body, ρ b < ρ c.head)
    (I : Set α) :
    (immediateConsequence (P ∪ factClauses I))^[d] ∅ = leastModel (P ∪ factClauses I) := by
  set T := immediateConsequence (P ∪ factClauses I)
  have hmono : Monotone fun n ↦ T^[n] ∅ :=
    T.monotone.monotone_iterate_of_le_map (Set.empty_subset _)
  -- An atom derived at all is derived by the round after its rank.
  have key : ∀ n a, a ∈ T^[n] ∅ → a ∈ T^[ρ a + 1] ∅ := by
    intro n
    induction n with
    | zero => intro a ha; simp at ha
    | succ n ih =>
      intro a ha
      rw [Function.iterate_succ_apply'] at ha
      obtain ⟨c, hc, rfl, hb⟩ := ha
      rcases hc with hc | hc
      · rw [Function.iterate_succ_apply']
        exact ⟨c, Or.inl hc, rfl, fun b hb' ↦ hmono (hP c hc b hb') (ih b (hb b hb'))⟩
      · refine hmono (Nat.le_add_left 1 (ρ c.head)) (show c.head ∈ T^[1] ∅ from ?_)
        exact ⟨c, Or.inr hc, rfl, by simp [(mem_factClauses.mp hc).2]⟩
  rw [(leastModel_characterization _).2.2.2]
  exact subset_antisymm (Set.subset_iUnion (fun n ↦ T^[n] ∅) d)
    (Set.iUnion_subset fun n a ha ↦ hmono (hρ a) (key n a ha))

end Cslib.LogicProgramming
