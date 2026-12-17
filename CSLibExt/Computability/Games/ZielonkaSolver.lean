/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Games.Encoded

/-!
# Zielonka's recursive solver for finite parity games

`Cslib.ZielonkaSolverWanted.zielonkaSolve G U` runs Zielonka's recursion on the live arena `U` of
an encoded parity game `G` and returns a pair of sets of positions `(even, odd)`. For an empty
`U` it returns `(∅, ∅)`. For a nonempty `U`, let `d` be the maximal priority on `U`, `p` the
player whose parity is that of `d` (`false` for even, `true` for odd), `M` the positions of `U`
of priority `d` and `A` the attractor of `M` for `p` inside `U`; solve `U \ A`, and let `Opp` be
the opponent's part of the result. If `Opp` is empty, `p` gets all of `U`. Otherwise, let `B` be
the attractor of `Opp` for the opponent inside `U`, solve `U \ B`, and add `B` to the opponent's
part.

## Main definitions

* `Cslib.ZielonkaSolverWanted.zielonkaSolve`: the solver.

## Implementation notes

* The solver is computed by structural recursion on a bound for the depth of the recursion
  (`zielonkaSolveAux`), started at the number of positions of `U`, so that the kernel can
  evaluate it. The bound is always large enough: for a nonempty `U` both recursive calls are on
  strict subsets of `U`, because `M` is a nonempty subset of `U` contained in `A`, and a nonempty
  `Opp` is a subset of `U \ A` contained in `B`. Hence the solver satisfies the recurrence above
  exactly (`zielonkaSolve_recurrence`), its two outputs lie in `U` (`zielonkaSolve_subset`), and
  they partition `U` (`zielonkaSolve_partition`): the first three clauses of the specification
  `Cslib.ZielonkaSolverWanted.zielonka_solver_wanted`. Its last clause, that on the full arena of a
  game in which every position has a move the outputs are the two winning regions, is not proved
  here.
* The step uses the opponent's part of the solution of `U \ A` intersected with `U \ A`; the
  intersection changes nothing, since that solution lies in `U \ A`, and it makes the strict
  decrease of the second recursive call evident from the definition.

## References

* W. Zielonka, "Infinite games on finitely coloured graphs with applications to automata on
  infinite trees", *Theoretical Computer Science* 200 (1998), 135-183 (the recursive solver).
* J. Fearnley and N. Fijalkow, "Parity games", Chapter 2 of N. Fijalkow (ed.), *Games on Graphs:
  From Logic and Automata to Algorithms*, Cambridge University Press, 2026, numbering of
  arXiv:2305.10546v2 (the version read): Section 2.1, Lemmas 2.1 and 2.2 (the recurrence of the
  winning regions) and Algorithm 2.1, pp. 61-63, for games with priorities in `{1, …, d}`.
-/

@[expose] public section

namespace Cslib.Games.EncodedParityGame

variable {n : ℕ} (G : EncodedParityGame n)

-- The attractor inside `U` lies in `U`.
theorem attractorIn_subset (p : Bool) (T U : Finset (Fin n)) : G.attractorIn p T U ⊆ U := by
  suffices h : ∀ k : ℕ, (fun X => (T ∩ U) ∪ G.cpreIn p U X)^[k] ∅ ⊆ U from h n
  intro k
  induction k with
  | zero => exact Finset.empty_subset _
  | succ k _ =>
    rw [Function.iterate_succ_apply']
    exact Finset.union_subset Finset.inter_subset_right (Finset.filter_subset _ _)

-- On a game with at least one position, the attractor inside `U` contains the target in `U`.
theorem inter_subset_attractorIn (hn : 0 < n) (p : Bool) (T U : Finset (Fin n)) :
    T ∩ U ⊆ G.attractorIn p T U := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold attractorIn
  rw [Function.iterate_succ_apply']
  exact Finset.subset_union_left

-- Removing the attractor of a target meeting `U` from `U` leaves a strict subset of `U`.
theorem sdiff_attractorIn_ssubset {p : Bool} {T U : Finset (Fin n)} (h : (T ∩ U).Nonempty) :
    U \ G.attractorIn p T U ⊂ U := by
  obtain ⟨v, hv⟩ := h
  exact Finset.sdiff_ssubset (G.attractorIn_subset p T U)
    ⟨v, G.inter_subset_attractorIn v.pos p T U hv⟩

-- The positions of maximal priority form a subset of `U`.
theorem maxPositionsIn_subset (U : Finset (Fin n)) : G.maxPositionsIn U ⊆ U :=
  Finset.filter_subset _ _

-- On a nonempty `U` some position attains the maximal priority.
theorem maxPositionsIn_nonempty {U : Finset (Fin n)} (hU : U.Nonempty) :
    (G.maxPositionsIn U).Nonempty := by
  obtain ⟨v, hv, hsup⟩ := Finset.exists_mem_eq_sup U hU G.priority
  exact ⟨v, Finset.mem_filter.mpr ⟨hv, hsup.symm⟩⟩

end Cslib.Games.EncodedParityGame

namespace Cslib.ZielonkaSolverWanted

open Cslib.Games

variable {n : ℕ}

/-! ### The recursion -/

-- One step of Zielonka's recursion on the live arena `U`, given a solver `S` for the smaller
-- arenas: with `p` the player of the maximal priority's parity and `A` the attractor for `p` of
-- the maximal-priority positions, solve `U \ A`; if the opponent's part `Opp` of that solution is
-- empty, `p` gets `U`; otherwise, with `B` the opponent's attractor of `Opp`, solve `U \ B` and add
-- `B` to the opponent's part.
def zielonkaStep (G : EncodedParityGame n)
    (S : Finset (Fin n) → Finset (Fin n) × Finset (Fin n)) (U : Finset (Fin n)) :
    Finset (Fin n) × Finset (Fin n) :=
  let p := decide (G.maxPriorityIn U % 2 = 1)
  let A := G.attractorIn p (G.maxPositionsIn U) U
  let W' := S (U \ A)
  let Opp := (if p then W'.1 else W'.2) ∩ (U \ A)
  if Opp = ∅ then (if p then (∅, U) else (U, ∅)) else
    let B := G.attractorIn (!p) Opp U
    let W'' := S (U \ B)
    (W''.1 ∪ (if p then B else ∅), W''.2 ∪ (if p then ∅ else B))

-- Zielonka's recursion with a bound `k` on its depth: `(∅, ∅)` when the bound is `0` or the
-- arena is empty, and otherwise one step with the recursion at bound `k - 1` for the smaller
-- arenas.
def zielonkaSolveAux (G : EncodedParityGame n) :
    ℕ → Finset (Fin n) → Finset (Fin n) × Finset (Fin n)
  | 0, _ => (∅, ∅)
  | k + 1, U => if U = ∅ then (∅, ∅) else zielonkaStep G (zielonkaSolveAux G k) U

/-- **Zielonka's recursive parity game solver.** Given an encoded finite parity game and a set of
live positions, Zielonka's recursion partitions the live set into two finite sets, returning the
even component first and the odd component second.

For an encoded parity game $G$ on positions $\{0, \dots, n-1\}$ (an owner in
$\{\text{even}, \text{odd}\}$ for each position, a Boolean move matrix and a priority in
$\mathbb{N}$ for each position) and a finite set $U$ of positions, the live arena, the Zielonka
solver returns a pair $(W_{\mathrm{even}}, W_{\mathrm{odd}})$ of finite sets of positions, intended
as the winning regions of the even and the odd player in the subgame on $U$.

The solver is characterized by the requirement that $W_{\mathrm{even}}$ and $W_{\mathrm{odd}}$ are
disjoint subsets of $U$ with union $U$, together with the recurrence of Zielonka's algorithm for
nonempty $U$: with $d$ the maximal priority on $U$, $p$ the player whose parity is that of $d$, $A$
the attractor for $p$ inside $U$ of the positions of priority $d$, and $W'$ the solution on
$U \setminus A$, if the opponent's part of $W'$ is empty then $p$ wins all of $U$; otherwise, with
$B$ the opponent's attractor inside $U$ of that part and $W''$ the solution on $U \setminus B$, the
result is $W''$ with $B$ added to the opponent's region.

Source: W. Zielonka, "Infinite games on finitely coloured graphs with applications to automata on
infinite trees", Theoretical Computer Science 200 (1998), 135-183 (the recursive solver). -/
def zielonkaSolve {n : ℕ} (G : EncodedParityGame n)
    (U : Finset (Fin n)) : Finset (Fin n) × Finset (Fin n) :=
  zielonkaSolveAux G U.card U

/-! ### The recurrence -/

section Properties

variable (G : EncodedParityGame n)

theorem zielonkaSolveAux_zero (U : Finset (Fin n)) : zielonkaSolveAux G 0 U = (∅, ∅) := by
  rw [zielonkaSolveAux]

theorem zielonkaSolveAux_succ (k : ℕ) (U : Finset (Fin n)) :
    zielonkaSolveAux G (k + 1) U =
      if U = ∅ then (∅, ∅) else zielonkaStep G (zielonkaSolveAux G k) U := by
  rw [zielonkaSolveAux]

theorem zielonkaSolveAux_empty (k : ℕ) : zielonkaSolveAux G k ∅ = (∅, ∅) := by
  cases k with
  | zero => rw [zielonkaSolveAux_zero]
  | succ k => simp [zielonkaSolveAux_succ]

-- If `S` keeps its outputs inside its argument, so does a step.
theorem zielonkaStep_subset {S : Finset (Fin n) → Finset (Fin n) × Finset (Fin n)}
    (hS : ∀ V, (S V).1 ⊆ V ∧ (S V).2 ⊆ V) (U : Finset (Fin n)) :
    (zielonkaStep G S U).1 ⊆ U ∧ (zielonkaStep G S U).2 ⊆ U := by
  unfold zielonkaStep
  dsimp only
  split_ifs with hOpp hp hp <;> simp only [Finset.empty_subset, subset_refl, and_self,
    Finset.union_empty, Finset.union_subset_iff] <;>
    first
    | exact ⟨(hS _).1.trans Finset.sdiff_subset,
        (hS _).2.trans Finset.sdiff_subset, G.attractorIn_subset _ _ _⟩
    | exact ⟨⟨(hS _).1.trans Finset.sdiff_subset, G.attractorIn_subset _ _ _⟩,
        (hS _).2.trans Finset.sdiff_subset⟩

theorem zielonkaSolveAux_subset : ∀ (k : ℕ) (U : Finset (Fin n)),
    (zielonkaSolveAux G k U).1 ⊆ U ∧ (zielonkaSolveAux G k U).2 ⊆ U
  | 0, U => by simp [zielonkaSolveAux_zero]
  | k + 1, U => by
    rw [zielonkaSolveAux_succ]
    split_ifs
    · simp
    · exact zielonkaStep_subset G (zielonkaSolveAux_subset k) U

-- A step on a nonempty arena `U` depends only on the values of the solver on strict subsets of
-- `U`.
theorem zielonkaStep_congr {S S' : Finset (Fin n) → Finset (Fin n) × Finset (Fin n)}
    {U : Finset (Fin n)} (hU : U.Nonempty) (h : ∀ V, V ⊂ U → S V = S' V) :
    zielonkaStep G S U = zielonkaStep G S' U := by
  have hMU : (G.maxPositionsIn U ∩ U).Nonempty := by
    rw [Finset.inter_eq_left.mpr (G.maxPositionsIn_subset U)]
    exact G.maxPositionsIn_nonempty hU
  unfold zielonkaStep
  dsimp only
  rw [h _ (G.sdiff_attractorIn_ssubset hMU)]
  split_ifs
  all_goals first
    | rfl
    | (rw [h _ (G.sdiff_attractorIn_ssubset ?_)]
       rw [Finset.inter_eq_left.mpr (Finset.inter_subset_right.trans Finset.sdiff_subset)]
       exact Finset.nonempty_iff_ne_empty.mpr ‹_›)

-- The depth bound does not matter once it is at least the number of positions of the arena.
theorem zielonkaSolveAux_eq_of_card_le : ∀ (k k' : ℕ) (U : Finset (Fin n)), U.card ≤ k →
    U.card ≤ k' → zielonkaSolveAux G k U = zielonkaSolveAux G k' U
  | 0, k', U, hk, _ => by
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hk), zielonkaSolveAux_empty,
      zielonkaSolveAux_empty]
  | k + 1, k', U, hk, hk' => by
    by_cases hU : U = ∅
    · rw [hU, zielonkaSolveAux_empty, zielonkaSolveAux_empty]
    have hpos : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k' ≠ 0)
    rw [zielonkaSolveAux_succ, zielonkaSolveAux_succ, ite_eq_right hU, ite_eq_right hU]
    refine zielonkaStep_congr G (Finset.nonempty_iff_ne_empty.mpr hU) fun V hV => ?_
    have := Finset.card_lt_card hV
    exact zielonkaSolveAux_eq_of_card_le k k' V (by omega) (by omega)

-- On a nonempty arena the solver is one step of the recursion with the solver itself.
theorem zielonkaSolve_eq_zielonkaStep {U : Finset (Fin n)} (hU : U.Nonempty) :
    zielonkaSolve G U = zielonkaStep G (zielonkaSolve G) U := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hU).ne'
  rw [zielonkaSolve, hm, zielonkaSolveAux_succ,
    ite_eq_right (Finset.nonempty_iff_ne_empty.mp hU)]
  refine zielonkaStep_congr G hU fun V hV => ?_
  have := Finset.card_lt_card hV
  exact zielonkaSolveAux_eq_of_card_le G m V.card V (by omega) le_rfl

-- Splitting `U` into `B ⊆ U` and a partition of `U \ B`, and giving `B` to one side, partitions
-- `U`.
private theorem union_inter_of_partition {α : Type*} [DecidableEq α] {U B X Y : Finset α}
    (hB : B ⊆ U) (hXY : X ∪ Y = U \ B ∧ X ∩ Y = ∅) (q : Bool) :
    (X ∪ (if q then B else ∅)) ∪ (Y ∪ (if q then ∅ else B)) = U ∧
      (X ∪ (if q then B else ∅)) ∩ (Y ∪ (if q then ∅ else B)) = ∅ := by
  obtain ⟨h₁, h₂⟩ := hXY
  constructor <;> ext v <;>
  · have e₁ := Finset.ext_iff.mp h₁ v
    have e₂ := Finset.ext_iff.mp h₂ v
    have e₃ := @hB v
    cases q <;> simp at e₁ e₂ ⊢ <;> tauto

-- The solver on the empty arena.
theorem zielonkaSolve_empty : zielonkaSolve G ∅ = (∅, ∅) := by
  rw [zielonkaSolve, Finset.card_empty, zielonkaSolveAux_zero]

-- The two outputs lie in the arena.
theorem zielonkaSolve_subset (U : Finset (Fin n)) :
    (zielonkaSolve G U).1 ⊆ U ∧ (zielonkaSolve G U).2 ⊆ U :=
  zielonkaSolveAux_subset G U.card U

-- If `S` keeps its outputs inside its argument, intersecting the opponent's part with `U \ A` in a
-- step changes nothing.
theorem zielonkaStep_eq {S : Finset (Fin n) → Finset (Fin n) × Finset (Fin n)}
    (hS : ∀ V, (S V).1 ⊆ V ∧ (S V).2 ⊆ V) (U : Finset (Fin n)) :
    zielonkaStep G S U =
      let p := decide (G.maxPriorityIn U % 2 = 1)
      let A := G.attractorIn p (G.maxPositionsIn U) U
      let W' := S (U \ A)
      let Opp := if p then W'.1 else W'.2
      if Opp = ∅ then (if p then (∅, U) else (U, ∅)) else
        let B := G.attractorIn (!p) Opp U
        let W'' := S (U \ B)
        (W''.1 ∪ (if p then B else ∅), W''.2 ∪ (if p then ∅ else B)) := by
  unfold zielonkaStep
  dsimp only
  rw [Finset.inter_eq_left.mpr]
  split_ifs
  · exact (hS _).1
  · exact (hS _).2

-- Zielonka's recurrence, in the form of the third clause of `zielonka_solver_wanted`: on a nonempty
-- arena both recursive calls are on strict subsets, and the solver is given by the two cases of the
-- recursion.
theorem zielonkaSolve_recurrence (U : Finset (Fin n)) (hU : U.Nonempty) :
      let d := G.maxPriorityIn U
      let p := decide (d % 2 = 1)
      let M := G.maxPositionsIn U
      let A := G.attractorIn p M U
      let U' := U \ A
      let W' := zielonkaSolve G U'
      let Opp := if p then W'.1 else W'.2
      let B := G.attractorIn (!p) Opp U
      let U'' := U \ B
      let W'' := zielonkaSolve G U''
      (U' ⊂ U) ∧ (Opp ≠ ∅ → U'' ⊂ U) ∧
      (Opp = ∅ → zielonkaSolve G U = (if p then (∅, U) else (U, ∅))) ∧
      (Opp ≠ ∅ → zielonkaSolve G U =
        (W''.1 ∪ (if p then B else ∅), W''.2 ∪ (if p then ∅ else B))) := by
  intro d p M A U' W' Opp B U'' W''
  have hMU : (M ∩ U).Nonempty := by
    rw [Finset.inter_eq_left.mpr (G.maxPositionsIn_subset U)]
    exact G.maxPositionsIn_nonempty hU
  have hOppU : Opp ⊆ U := by
    have hW' := zielonkaSolve_subset G U'
    refine (?_ : Opp ⊆ U').trans Finset.sdiff_subset
    by_cases hp : p
    · simpa [Opp, hp] using hW'.1
    · simpa [Opp, hp] using hW'.2
  have key : zielonkaSolve G U = if Opp = ∅ then (if p then (∅, U) else (U, ∅)) else
      (W''.1 ∪ (if p then B else ∅), W''.2 ∪ (if p then ∅ else B)) := by
    rw [zielonkaSolve_eq_zielonkaStep G hU, zielonkaStep_eq G (zielonkaSolve_subset G)]
  refine ⟨G.sdiff_attractorIn_ssubset hMU, fun hOpp => G.sdiff_attractorIn_ssubset ?_,
    fun hOpp => by rw [key, ite_eq_left hOpp], fun hOpp => by rw [key, ite_eq_right hOpp]⟩
  rw [Finset.inter_eq_left.mpr hOppU]
  exact Finset.nonempty_iff_ne_empty.mpr hOpp

-- The two outputs partition the arena.
theorem zielonkaSolve_partition (U : Finset (Fin n)) :
    (zielonkaSolve G U).1 ∪ (zielonkaSolve G U).2 = U ∧
      (zielonkaSolve G U).1 ∩ (zielonkaSolve G U).2 = ∅ := by
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · simp [zielonkaSolve_empty]
    obtain ⟨-, hU'', hOpp₁, hOpp₂⟩ := zielonkaSolve_recurrence G U hU
    by_cases hOpp : (if decide (G.maxPriorityIn U % 2 = 1) then
        (zielonkaSolve G (U \ G.attractorIn (decide (G.maxPriorityIn U % 2 = 1))
          (G.maxPositionsIn U) U)).1 else
        (zielonkaSolve G (U \ G.attractorIn (decide (G.maxPriorityIn U % 2 = 1))
          (G.maxPositionsIn U) U)).2) = ∅
    · rw [hOpp₁ hOpp]
      split_ifs <;> simp
    · rw [hOpp₂ hOpp]
      exact union_inter_of_partition (G.attractorIn_subset _ _ _) (ih _ (hU'' hOpp)) _

end Properties

end Cslib.ZielonkaSolverWanted
