/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Combinatorics.MinimumDegree.Compression
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Minimum-degree selection compression and its optimality bound

`WantedExt.Biology.MinimumDegreeSelectionWanted.roundSteps` records residual graphs and
selected endpoints. The private helper
`WantedExt.Biology.MinimumDegreeSelectionWanted.roundSteps_pick` recovers the edge and
minimum-positive-arc-degree condition of each recorded pick.

## Main results

`WantedExt.Biology.MinimumDegreeSelectionWanted.minimumDegreeSelection_optimalityBound`
proves the step, component and history bounds for minimum-degree selection on finite directed
reaction networks, using the matching numbers of the level inputs visited by the history.

Source: F. Ay, M. Dang and T. Kahveci, "Metabolic network alignment in large scale by
network compression", BMC Bioinformatics 13, Suppl. 3 (2012), S2, Methods,
"Minimum degree selection (MDS) method", Lemmas 1–2 and Theorem 1,
"Optimality analysis for MDS", https://doi.org/10.1186/1471-2105-13-s3-s2,
PMCID PMC3402922.
-/

@[expose] public section

namespace WantedExt.Biology.MinimumDegreeSelectionWanted

open Cslib.Combinatorics.MinimumDegree MathlibExt.Combinatorics.Matching

universe u

/-- Each actual pick of a round, in order, with its residual graph and selected endpoints.
The residual graph retains previously selected vertices as isolated vertices. -/
def roundSteps {W : Type u} [Finite W] {D : SimpleGraph W} :
    {G : SimpleGraph W} → Round D G → List (SimpleGraph W × W × W)
  | _, .done _ => []
  | G, .pick (a := a) (b := b) _ _ rest => (G, a, b) :: roundSteps rest

private theorem roundSteps_pick {W : Type u} [Finite W] {D G : SimpleGraph W}
    (r : Round D G) {H : SimpleGraph W} {a b : W} (mem : (H, a, b) ∈ roundSteps r) :
    H.Adj a b ∧
      (∀ x, (H.neighborSet x).Nonempty → arcDegree D H a ≤ arcDegree D H x) := by
  induction r with
  | done _ => simp [roundSteps] at mem
  | pick edge least rest ih =>
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
      exact ⟨edge, least⟩
    · exact ih mem

/-- Minimum-degree selection on a finite directed reaction network, for `c ≥ 1` compression
levels. `History` starts with singleton reactions, merges disjoint adjacent pairs at each
level until its matching is maximal, and carries unmatched nodes forward. `Round` chooses
a vertex of minimum positive residual arc degree and any available neighbor; arc degree
counts incoming plus outgoing edges, so a bidirected edge contributes twice.

At every actual pick within a component round, if some residual vertex has arc degree one,
the matching number before the pick equals one plus the matching number afterward. If the
selected minimum positive arc degree exceeds one, the matching number before the pick is
at most two plus the matching number afterward. `roundSteps` records these residual states;
`afterPair` isolates the selected endpoints, which does not affect the remaining matching
number.

These step claims and the component factor-of-two bound hold uniformly over all histories
of length `x.val < c` and all legal component rounds, with the round representing level
`x.val + 1`. Across the supplied history, the optimum is at most the number of merges plus
`s = h.noLeaf`, and at most the minimum of this and twice the merge count. Here `h.levelOpt`
sums maximum matching sizes on the level inputs visited by this history, as in the source's
level-by-level argument; it does not maximize total merges over alternative compression
histories. `h.noLeaf` counts steps at which no remaining vertex has arc degree one.

Source: F. Ay, M. Dang and T. Kahveci, "Metabolic network alignment in large scale by
network compression", BMC Bioinformatics 13, Suppl. 3 (2012), S2, Methods,
"Minimum degree selection (MDS) method", Lemmas 1–2 and Theorem 1,
"Optimality analysis for MDS", https://doi.org/10.1186/1471-2105-13-s3-s2,
PMCID PMC3402922. -/
public theorem minimumDegreeSelection_optimalityBound
    {A V : Type u} [Finite A] (E : A → A → Prop) (c : ℕ) (hc : 1 ≤ c)
    (f : A → V) (h : History E c f) :
    (∀ (x : Fin c) (U : Type u) (g : A → U) (p : History E x.val g),
      letI : Finite U := Finite.of_surjective g p.onto
      ∀ (C : (neighbors E g).ConnectedComponent)
        (r : Round ((bidirected E g).induce C.supp) C.toSimpleGraph),
        (∀ (H : SimpleGraph C.supp) (a b : C.supp),
          (H, a, b) ∈ roundSteps r →
          (∃ v, arcDegree ((bidirected E g).induce C.supp) H v = 1) →
          matchingNum H = 1 + matchingNum (afterPair H a b)) ∧
        (∀ (H : SimpleGraph C.supp) (a b : C.supp),
          (H, a, b) ∈ roundSteps r →
          1 < arcDegree ((bidirected E g).induce C.supp) H a →
          matchingNum H ≤ 2 + matchingNum (afterPair H a b)) ∧
        matchingNum C.toSimpleGraph ≤ 2 * r.merges) ∧
    h.levelOpt ≤ h.noLeaf + h.merges ∧
    h.levelOpt ≤ min (2 * h.merges) (h.noLeaf + h.merges)
    := by
  have _hc := hc
  refine ⟨?_, ?_, ?_⟩
  · intro x U g p
    let : Finite U := Finite.of_surjective g p.onto
    intro C r
    refine ⟨?_, ?_, r.opt_le.trans (min_le_left _ _)⟩
    · intro H a b mem leaf
      obtain ⟨edge, least⟩ := roundSteps_pick r mem
      have degree := (Round.least_eq_one_iff edge least).mpr leaf
      have unique : (H.neighborSet a).Subsingleton :=
        Set.ncard_le_one_iff_subsingleton.mp (by
          unfold arcDegree at degree
          omega)
      simpa [Nat.add_comm] using
        matchingNum_eq_afterPair_add_one edge (fun _ adj => unique adj edge)
    · intro H a b _ _
      simpa [Nat.add_comm] using matchingNum_le_afterPair_add_two H a b
  · simpa [Nat.add_comm] using h.levelOpt_le.trans (min_le_right _ _)
  · simpa [Nat.add_comm] using h.levelOpt_le

end WantedExt.Biology.MinimumDegreeSelectionWanted
