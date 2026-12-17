/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel

/-!
# Semi-naive evaluation of ground definite programs

This file is about ground definite programs: sets `P` of ground definite clauses over a type `α`
of ground atoms, as in `CSLibExt.Languages.LogicProgramming.LeastHerbrandModel`. Naive evaluation
computes the iterates `T_Pⁱ(∅)` of the immediate consequence operator. Semi-naive evaluation keeps
the current set `Sᵢ` and the atoms `Δᵢ₊₁` new at the last round, and in each round fires only the
clauses whose body lies in the current set and meets the last new atoms:

- `S₀ = ∅` and `Δ₁ = T_P(∅)`, the heads of the facts of `P`;
- `Sᵢ₊₁ = Sᵢ ∪ Δᵢ₊₁`;
- `Δᵢ₊₂` is the set of heads of the clauses of `P` whose body lies in `Sᵢ₊₁` and contains an atom
  of `Δᵢ₊₁`, minus `Sᵢ₊₁`.

Semi-naive evaluation agrees with naive evaluation round by round, and it computes the least
Herbrand model.

## Main definitions

- `seminaiveDelta P S Δ`: the atoms new in one semi-naive round from the current set `S` and the
  last new atoms `Δ`.
- `seminaive P i`: the pair `(Sᵢ, Δᵢ₊₁)`.

## Main results

- `seminaiveDelta_diff_eq`: one semi-naive round from `S` and `S \ S'` with `T_P(S') ⊆ S` yields
  exactly `T_P(S) \ S`.
- `seminaive_eq`: `Sᵢ = T_Pⁱ(∅)` and `Δᵢ₊₁ = T_Pⁱ⁺¹(∅) \ T_Pⁱ(∅)` for every `i`.
- `iUnion_seminaive_fst_eq_leastModel`, `seminaive_fst_eq_leastModel_of_snd_eq_empty`: the union
  of the `Sᵢ` is the least Herbrand model, and so is `Sᵢ` once `Δᵢ₊₁` is empty.

## References

* [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
  (Algorithm 13.1.1 and Exercise 13.3)][abiteboul1995foundations].
-/

@[expose] public section

namespace Cslib.LogicProgramming

variable {α : Type*}

/-- **One semi-naive round.** For a set $P$ of ground definite clauses over a type $\alpha$ of
ground atoms, a current set $S$ and a set $\Delta$ of last new atoms, the heads $A_0$ of the
clauses $A_0 \leftarrow A_1, \dots, A_n$ of $P$ with $A_1, \dots, A_n \in S$ and some
$A_j \in \Delta$, minus $S$.

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
(Algorithm 13.1.1, p. 315)][abiteboul1995foundations]; the definition for ground definite programs
is derived here. -/
def seminaiveDelta (P : Set (DefiniteClause α)) (S Δ : Set α) : Set α :=
  {a | ∃ c ∈ P, c.head = a ∧ (∀ b ∈ c.body, b ∈ S) ∧ ∃ b ∈ c.body, b ∈ Δ} \ S

/-- **Semi-naive iteration.** For a set $P$ of ground definite clauses, the pair
$(S_i, \Delta_{i+1})$ of the current set and the new atoms after $i$ rounds: $S_0 = \emptyset$,
$\Delta_1 = T_P(\emptyset)$, $S_{i+1} = S_i \cup \Delta_{i+1}$ and $\Delta_{i+2}$ is the semi-naive
round from $S_{i+1}$ and $\Delta_{i+1}$, where $T_P$ is the immediate consequence operator of $P$:
$T_P(I)$ is the set of heads of the clauses of $P$ whose bodies lie in $I$.

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
(Algorithm 13.1.1, p. 315)][abiteboul1995foundations]; the definition for ground definite programs
is derived here. -/
def seminaive (P : Set (DefiniteClause α)) : ℕ → Set α × Set α
  | 0 => (∅, immediateConsequence P ∅)
  | i + 1 =>
    let S := (seminaive P i).1 ∪ (seminaive P i).2
    (S, seminaiveDelta P S (seminaive P i).2)

/-- **One semi-naive round finds exactly the new immediate consequences.** For a set $P$ of ground
definite clauses over a type $\alpha$ of ground atoms and Herbrand interpretations
$S', S \subseteq \alpha$ with $T_P(S') \subseteq S$, the semi-naive round from $S$ and the atoms
$S \setminus S'$ is $T_P(S) \setminus S$, where $T_P$ is the immediate consequence operator of $P$:
$T_P(I)$ is the set of heads of the clauses of $P$ whose bodies lie in $I$.

Source: derived here. -/
theorem seminaiveDelta_diff_eq {P : Set (DefiniteClause α)} {S S' : Set α}
    (h : immediateConsequence P S' ⊆ S) :
    seminaiveDelta P S (S \ S') = immediateConsequence P S \ S := by
  ext a
  constructor
  · rintro ⟨⟨c, hc, rfl, hb, -⟩, ha⟩
    exact ⟨⟨c, hc, rfl, hb⟩, ha⟩
  · rintro ⟨⟨c, hc, rfl, hb⟩, ha⟩
    refine ⟨⟨c, hc, rfl, hb, ?_⟩, ha⟩
    by_contra hnew
    refine ha (h ⟨c, hc, rfl, fun b hb' ↦ ?_⟩)
    by_contra hb''
    exact hnew ⟨b, hb', hb b hb', hb''⟩

/-- **The naive iterates increase.** For a set $P$ of ground definite clauses over a type $\alpha$
of ground atoms, the iterates $T_P^i(\emptyset)$ increase with $i$, where $T_P$ is the immediate
consequence operator of $P$: $T_P(I)$ is the set of heads of the clauses of $P$ whose bodies lie in
$I$.

Source: derived here. -/
theorem monotone_iterate_immediateConsequence (P : Set (DefiniteClause α)) :
    Monotone fun i ↦ (immediateConsequence P)^[i] ∅ :=
  (immediateConsequence P).monotone.monotone_iterate_of_le_map (Set.empty_subset _)

/-- **Semi-naive evaluation agrees with naive evaluation.** For a set $P$ of ground definite clauses
over a type $\alpha$ of ground atoms and every $i \ge 0$, after $i$ rounds of semi-naive evaluation
the current set is $S_i = T_P^i(\emptyset)$ and the new atoms are
$\Delta_{i+1} = T_P^{i+1}(\emptyset) \setminus T_P^i(\emptyset)$, where $T_P$ is the immediate
consequence operator of $P$: $T_P(I)$ is the set of heads of the clauses of $P$ whose bodies lie in
$I$.

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
(Algorithm 13.1.1, p. 315, and Exercise 13.3(b), p. 338)][abiteboul1995foundations], for
datalog programs and an input instance; the formulation for ground definite programs and its proof
are derived here. -/
theorem seminaive_eq (P : Set (DefiniteClause α)) (i : ℕ) :
    seminaive P i = ((immediateConsequence P)^[i] ∅,
      (immediateConsequence P)^[i + 1] ∅ \ (immediateConsequence P)^[i] ∅) := by
  induction i with
  | zero => simp [seminaive]
  | succ i ih =>
    have hS : (seminaive P i).1 ∪ (seminaive P i).2 = (immediateConsequence P)^[i + 1] ∅ := by
      rw [ih, Set.union_sdiff_cancel (monotone_iterate_immediateConsequence P i.le_succ)]
    have hT : immediateConsequence P ((immediateConsequence P)^[i] ∅) ⊆
        (immediateConsequence P)^[i + 1] ∅ := by
      rw [Function.iterate_succ_apply']
    simp only [seminaive, hS, Prod.mk.injEq, true_and]
    rw [ih, seminaiveDelta_diff_eq hT, ← Function.iterate_succ_apply' (immediateConsequence P)]

/-- **Semi-naive evaluation computes the least Herbrand model.** For a set $P$ of ground definite
clauses over a type $\alpha$ of ground atoms, the union of the current sets $S_i$ of semi-naive
evaluation is the least Herbrand model $M_P$.

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
(Algorithm 13.1.1, p. 315, and Exercise 13.3(c), p. 338)][abiteboul1995foundations], for
datalog programs and an input instance; the formulation for ground definite programs and its proof
are derived here. -/
theorem iUnion_seminaive_fst_eq_leastModel (P : Set (DefiniteClause α)) :
    ⋃ i, (seminaive P i).1 = leastModel P := by
  simp only [seminaive_eq]
  exact ((leastModel_characterization P).2.2.2).symm

/-- **Semi-naive evaluation stops at the least Herbrand model.** For a set $P$ of ground definite
clauses over a type $\alpha$ of ground atoms, if semi-naive evaluation finds no new atoms after
$i$ rounds ($\Delta_{i+1} = \emptyset$), then its current set $S_i$ is the least Herbrand model
$M_P$.

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
(Algorithm 13.1.1, p. 315, and Exercise 13.3(c), p. 338)][abiteboul1995foundations], for
datalog programs and an input instance; the formulation for ground definite programs and its proof
are derived here. -/
theorem seminaive_fst_eq_leastModel_of_snd_eq_empty {P : Set (DefiniteClause α)} {i : ℕ}
    (h : (seminaive P i).2 = ∅) : (seminaive P i).1 = leastModel P := by
  have hchar := leastModel_characterization P
  rw [seminaive_eq] at h ⊢
  have hfix : immediateConsequence P ((immediateConsequence P)^[i] ∅) ⊆
      (immediateConsequence P)^[i] ∅ := by
    rw [← Function.iterate_succ_apply' (immediateConsequence P)]
    exact Set.sdiff_eq_empty.mp h
  refine subset_antisymm ?_ (hchar.2.1.2 (isModel_iff_immediateConsequence_subset.mpr hfix))
  rw [hchar.2.2.2]
  exact Set.subset_iUnion (fun n ↦ (immediateConsequence P)^[n] ∅) i

end Cslib.LogicProgramming
