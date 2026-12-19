/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Monotone.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

/-!
# Average-rank consensus of ranked network predictions

Inference methods `j` each rank the candidate regulatory edges `e` of a finite set `E` by their
confidence and submit their `K` most confident edges. The rank `P j e` of an edge is its position
in method `j`'s list, or `K + 1`, one past the list length, when the list leaves it out. The
community score of an edge is its average rank `(1 / M) * ∑ j, P j e` over the `M` methods, and
the community network lists the edges in increasing order of it, a Borda count. The score depends
on each method's confidences only through their order, so a separate strictly increasing
transformation of each method's confidences leaves it unchanged.

## Main definitions and results

* `communityScore`: the average over the methods of the ranks of an edge, ranks past the list
  length `K` truncated to `K + 1`.
* `communityScore_comp_of_strictMonoOn`: the community score is unchanged when each method's
  confidences are transformed by a map of its own into any linear order, strictly increasing on
  the confidences that method takes.
* `communityScore_spec`: ordering edges by increasing community score is ordering them by
  decreasing Borda points `∑ j, (K + 1 - P j e)`.

## References

* D. Marbach, J. C. Costello, R. Küffner et al., "Wisdom of crowds for robust gene network
  inference", *Nature Methods* 9 (2012), 796–804, Results, the subsection comparing community
  networks with the individual inference methods, and Supplementary Notes 6.1 and 6.2.
  https://doi.org/10.1038/nmeth.2016
-/

namespace Domains.Biology.ComputationalBiology.AverageRankConsensus

open Finset

variable {ι E α : Type*} [Fintype ι] [Fintype E] [LinearOrder α]

/-- **Average-rank consensus of ranked network predictions** (Marbach et al. 2012, Supplementary
Notes 6.1 and 6.2). Let `E` be the finite set of candidate regulatory edges (transcription factor,
target gene), and let the methods `j` of a finite type `ι`, `M = Fintype.card ι` of them, rank the
edges by their internal confidence scores `s j : E → α`, valued in a linear order. Method `j`
submits its `K` most confident edges (`K = 100000` in the source), in decreasing order of
confidence. The rank that method `j` assigns to edge `e` is

`P j e = min (#{e' | s j e < s j e'} + 1) (K + 1)`,

one more than the number of edges that method `j` holds more confident than `e`, truncated to the
common rank `K + 1`, one past the list length, for the edges its list leaves out. When the
confidences of method `j` are distinct, `#{e' | s j e < s j e'} + 1` is the position of `e` in
method `j`'s ranking, so `P j e` is the position of `e` in its submitted list, or `K + 1`; edges
of equal confidence share the best of their positions. A method that submits only a list of `K`
edges is given by any confidences that order its edges as the list does and put the edges it
leaves out below them, such as `K + 1 - i` for the edge at position `i` and `0` for the others.
Like the page, the definition takes every submitted list to have the full length `K`: for a
method that lists only `L < K` edges, confidences that tie its left-out edges below its listed
ones give them the rank `L + 1`, not the common rank `K + 1`, so shorter lists are outside it.

The community score of edge `e` is its average rank

`communityScore K s e = (1 / M) * ∑ j, P j e`,

and the community network lists the edges in increasing order of it (a Borda count). With no
methods, `M = 0`, Lean's convention `0⁻¹ = 0` makes every score `0`.
`communityScore_comp_of_strictMonoOn` proves that the score uses only the ranks, so that a strictly
increasing transformation of each method's confidences, chosen for each method separately, leaves
it unchanged, and `communityScore_spec` that ordering by it is a Borda count. -/
@[expose] public noncomputable def communityScore (K : ℕ) (s : ι → E → α) (e : E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ j, ((min (#{e' | s j e < s j e'} + 1) (K + 1) : ℕ) : ℝ)

/-- **Rank invariance of the average-rank consensus** (the rule of Marbach et al. 2012,
Supplementary Notes 6.1 and 6.2). Let the methods `j : ι` rank the finitely many candidate edges
`E` by confidences `s j : E → α`, valued in a linear order, and let `K` be the length of the
submitted lists. The rule uses only ranks: for maps `φ j : α → β` into any linear order `β`, each
strictly increasing on the confidences `s j` takes, transforming the confidences of each method `j`
by its own `φ j` leaves the community score of every edge unchanged,
`communityScore K (fun j ↦ φ j ∘ s j) = communityScore K s`, so the community network does not
change and the methods need no common calibration. -/
public theorem communityScore_comp_of_strictMonoOn {β : Type*} [LinearOrder β] (K : ℕ)
    (s : ι → E → α) (φ : ι → α → β) (hφ : ∀ j, StrictMonoOn (φ j) (Set.range (s j))) :
    communityScore K (fun j ↦ φ j ∘ s j) = communityScore K s := by
  -- A transformation strictly increasing on the confidences keeps the edges each method holds
  -- more confident than `e`, hence every rank.
  funext e
  simp only [communityScore, Function.comp_apply]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  congr 4
  exact filter_congr fun e' _ ↦ (hφ j).lt_iff_lt ⟨e, rfl⟩ ⟨e', rfl⟩

/-- **Borda order of the average-rank consensus** (the rule of Marbach et al. 2012, Supplementary
Notes 6.1 and 6.2). Let the methods `j : ι` rank the finitely many candidate edges `E` by
confidences `s j : E → α`, valued in a linear order, let `K` be the length of the submitted lists,
and let `P j e = min (#{e' | s j e < s j e'} + 1) (K + 1)` be the rank that method `j` assigns to
edge `e`, so that `communityScore K s e` is the average of the `P j e` over the methods. The
community network is a Borda count: let method `j` award edge `e` the `K + 1 - P j e` points (`K`
to the first edge of its list, `1` to the `K`-th and `0` to the edges it leaves out); then
`communityScore K s e ≤ communityScore K s e'` exactly when
`∑ j, (K + 1 - P j e') ≤ ∑ j, (K + 1 - P j e)`, that is, listing the edges in increasing order of
community score lists them in decreasing order of their total points. -/
public theorem communityScore_spec (K : ℕ) (s : ι → E → α) (P : ι → E → ℕ)
    (hP : ∀ j e, P j e = min (#{e' | s j e < s j e'} + 1) (K + 1)) (e e' : E) :
    communityScore K s e ≤ communityScore K s e' ↔
      ∑ j, (K + 1 - P j e') ≤ ∑ j, (K + 1 - P j e) := by
  have hS : ∀ x, communityScore K s x = (Fintype.card ι : ℝ)⁻¹ * ((∑ j, P j x : ℕ) : ℝ) := by
    intro x
    simp only [communityScore, hP, Nat.cast_sum]
  have hle : ∀ x, ∑ j, P j x ≤ ∑ _j : ι, (K + 1) := fun x ↦
    sum_le_sum fun j _ ↦ (hP j x).trans_le (min_le_right _ _)
  -- The points of an edge are `M * (K + 1)` less its rank sum.
  have hpts : ∀ x, ∑ j, (K + 1 - P j x) = ∑ _j : ι, (K + 1) - ∑ j, P j x := fun x ↦
    sum_tsub_distrib _ fun j _ ↦ (hP j x).trans_le (min_le_right _ _)
  rw [hS, hS, hpts, hpts, tsub_le_tsub_iff_left (hle e)]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · rw [mul_le_mul_iff_right₀ (inv_pos.2 (by exact_mod_cast Fintype.card_pos)), Nat.cast_le]

end Domains.Biology.ComputationalBiology.AverageRankConsensus
