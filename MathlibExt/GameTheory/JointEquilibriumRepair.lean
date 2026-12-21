/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Uniform payoff repairs enforcing simultaneous deviation inequalities -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.JointEquilibriumRepair

/-- **Payoff correction enforcing designated deviations.** Vertices index entries of a player's
payoff table. Draw $x\to y$ when the corrected payoff at $x$ must be at least that at $y$.
For instance select several profiles to be pure equilibria, then include their unilateral
deviations for the player. A repair in radius $r$ changes every payoff by at most $r$ in
absolute value and satisfies all required comparisons. Other comparisons are unrestricted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the unilateral inequalities, which
motivate the model. A repair is an isotonic function within uniform distance $r$; Q. F. Stout,
*Weighted L∞ isotonic regression*, J. Comput. System Sci. 91 (2018) 69–81, §3, p. 72, studies such
functions for weighted data on a directed acyclic graph, and the definition here is the unit-weight
case for an arbitrary relation $E$. -/
def Repair {X : Type*} (E : X → X → Prop) (u v : X → ℝ) (r : ℝ) :=
  (∀ i, |v i - u i| ≤ r) ∧ ∀ i j, E i j → v j ≤ v i

/-- **Reachable gaps exactly characterize simultaneous repairs.** For a finite payoff table
and $r≥0$, a repair exists exactly when every reachable pair $x\leadsto y$ satisfies
$u_y-u_x≤2r$. Length-zero paths are included. If this holds there is a pointwise least
feasible table: set each entry to the largest original payoff reachable from it minus $r$.
This includes entries on directed cycles; checking only the original edges does not suffice.
The construction applies independently to each player's payoff table.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares equilibrium and deviation
payoffs, which motivates the model. Q. F. Stout, *Weighted L∞ isotonic regression*, J. Comput.
System Sci. 91 (2018) 69–81, §3, p. 72, gives this feasibility test and least isotonic function for
weighted data on a directed acyclic graph; the statement here is the unit-weight case for an
arbitrary relation $E$ on a finite type. -/
theorem feasible_iff {X : Type*} [Finite X] (E : X → X → Prop) (u : X → ℝ) (r : ℝ)
    : (∃ v, Repair E u v r) ↔ ∀ i j, Relation.ReflTransGen E i j → u j - u i ≤ 2 * r := by
  classical
  let := Fintype.ofFinite X
  have reach {v : X → ℝ} (hv : ∀ i j, E i j → v j ≤ v i) {i j : X}
      (h : Relation.ReflTransGen E i j) : v j ≤ v i := by
    induction h with | refl => exact le_rfl | tail _ e ih => exact (hv _ _ e).trans ih
  constructor
  · rintro ⟨v, band, edge⟩ i j path
    linarith [(abs_le.mp (band i)).2, (abs_le.mp (band j)).1, reach edge path]
  · intro gaps
    let S := fun i => Finset.univ.filter (Relation.ReflTransGen E i)
    have self (i : X) : i ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl⟩
    have pick i := Finset.exists_max_image (S i) u ⟨i, self i⟩
    choose k hit top using pick
    let v := fun i => u (k i) - r
    refine ⟨v, ?_, ?_⟩
    · intro i; apply abs_le.mpr; dsimp [v]; constructor
      · linarith [top i i (self i)]
      · linarith [gaps i (k i) (Finset.mem_filter.mp (hit i)).2]
    · intro i j e; apply sub_le_sub_right
      apply top i; apply Finset.mem_filter.mpr; exact ⟨Finset.mem_univ _,
        (Relation.ReflTransGen.single e).trans (Finset.mem_filter.mp (hit j)).2⟩

/-- **Least repaired table is a reachable maximum.** Suppose the reachable-gap bound holds,
and for each vertex $i$, $k_i$ is a reachable maximizer of the original payoff. The corrected
value $u_{k_i}-r$ is a repair and no other feasible repair is lower at any vertex. In
particular two maximizer choices give the same corrected value.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, tests single deviations, which motivates
the model. Q. F. Stout, *Weighted L∞ isotonic regression*, J. Comput. System Sci. 91 (2018) 69–81,
§3, p. 72, gives this feasibility test and least isotonic function for weighted data on a directed
acyclic graph; the statement here is the unit-weight case for an arbitrary relation $E$; no
finiteness is needed. -/
theorem least_table {X : Type*} (E : X → X → Prop) (u : X → ℝ) (r : ℝ) (k : X → X)
    (hit : ∀ i, Relation.ReflTransGen E i (k i))
    (top : ∀ i j, Relation.ReflTransGen E i j → u j ≤ u (k i))
    (gaps : ∀ i j, Relation.ReflTransGen E i j → u j - u i ≤ 2 * r) :
    IsLeast {v | Repair E u v r} (fun i => u (k i) - r) := by
  constructor
  · refine ⟨?_, ?_⟩
    · intro i; apply abs_le.mpr
      constructor <;> dsimp <;> linarith [top i i .refl, gaps i _ (hit i)]
    · intro i j e
      exact sub_le_sub_right (top i _ ((Relation.ReflTransGen.single e).trans (hit j))) _
  · intro v hv i
    have path {a b : X} (s : Relation.ReflTransGen E a b) : v b ≤ v a := by
      induction s with | refl => exact le_rfl | tail _ e ih => exact (hv.2 _ _ e).trans ih
    have bound := (abs_le.mp (hv.1 (k i))).1; dsimp; linarith [path (hit i)]

end MathlibExt.GameTheory.JointEquilibriumRepair
