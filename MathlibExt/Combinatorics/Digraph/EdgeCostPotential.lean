/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Abel

/-!
# Cancellation of vertex potentials in a rooted edge sum

Index the vertices by `Option V`, with root `none`. Each non-root vertex has one distinguished
incoming edge. Further edges may be charged at their tails without carrying a potential.
-/

@[expose] public section

namespace Digraph

/-- On finite types `V` of non-root vertices and `E` of additional edges, let `p` and `q` give
respectively the tails of the distinguished incoming edges and the additional edges. For costs
`a, b` and a vertex potential `f` in an additive commutative group, sum at each vertex the
outgoing costs plus the potentials of its distinguished children, minus its own potential.
The result is the total edge cost minus the root potential. Acyclicity is not needed.

Sources: Derived here by finite-sum cancellation, motivated by Kannan and Wheeler,
*Maximum Parsimony on Phylogenetic networks* (2012), equations (1) and (3). -/
theorem sum_outgoing_sub_potential {V E A : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup A] (p : V → Option V) (q : E → Option V) (a : V → A) (b : E → A)
    (f : Option V → A) :
    (∑ v, ((∑ w : {w // p w = v}, (a w + f (some w.val))) +
      (∑ e : {e // q e = v}, b e) - f v)) = (∑ w, a w) + (∑ e, b e) - f none := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Fintype.sum_fiberwise]
  rw [Fintype.sum_fiberwise p (fun w => f (some w))]
  rw [show ∑ v, f v = f none + ∑ w, f (some w) from Finset.sum_insertNone f Finset.univ]
  abel

private lemma sum_on_set {V A : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid A]
    (R : Finset V) (f : R → A) : (∑ w, if h : w ∈ R then f ⟨w, h⟩ else 0) = ∑ r, f r :=
  calc
    _ = _ := Finset.sum_congr_set (R : Set V) (fun w => if h : w ∈ R then f ⟨w, h⟩ else 0) f
      (fun _ hw => dite_eq_left hw) (fun _ hw => dite_eq_right hw)
    _ = _ := congrArg (fun F : Fintype R => ∑ r ∈ @Finset.univ _ F, f r) (Subsingleton.elim _ _)

/-- Suppose each vertex in a finite set `V` indexes an edge of cost `a w`, and vertices in
`R` also index a second edge of cost `b r`. Select either incident edge at each `r` by a bit.
The sum over the selected edges plus the sum over their complements is the original total,
for costs in any additive commutative monoid.

Sources: Derived here from the switching construction in Kannan and Wheeler (2012),
“Definition of phylogenetic networks”. -/
theorem sum_selected_add_unselected {V A : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid A]
    (R : Finset V) (s : R → Bool) (a : V → A) (b : R → A) :
    (∑ w, if h : w ∈ R then if s ⟨w, h⟩ then b ⟨w, h⟩ else a w else a w) +
      (∑ r : R, if s r then a r else b r) = (∑ w, a w) + ∑ r, b r := by
  rw [← sum_on_set R (fun r => if s r then a r else b r), ← sum_on_set R b,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : w ∈ R
  · cases hs : s ⟨w, h⟩ <;> simp [h, hs, add_comm]
  · simp [h]

end Digraph
