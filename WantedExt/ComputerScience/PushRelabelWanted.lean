/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Graph.PushRelabel

namespace Cslib.Algorithms.Lean.PushRelabel

open EdmondsKarp (Flow)
open scoped BigOperators

/-- Operations returning an applicable local move, or `none` when its guard fails. -/
public structure LocalOperations (n : ℕ) where
  /-- A proposed push between the specified endpoints. -/
  push : Fin n → Fin n → Option (Move n)
  /-- A proposed relabel of the specified vertex. -/
  relabel : Fin n → Option (Move n)

/-- **Preflows, valid labelings, push and relabel.** For a finite network on `Fin n`
with natural capacities, integer arc entries, and natural heights, specify functions returning
the applicable push and relabel moves using the existing preflow, labeling, activity,
and move predicates.
Excess is inflow minus outflow and residual capacity is unused forward capacity plus
reverse flow. A push sends the smaller of the origin's excess and residual capacity,
canceling reverse flow first; it is saturating exactly when it exhausts residual capacity.
A relabel changes only the active origin's height to one plus the minimum old height
among its outgoing residual neighbors, when no outgoing arc is admissible.

The finite network and integral capacities are the setting of the cited sources.
The minimum is expressed by an attaining neighbor; an active vertex of a preflow has
an outgoing residual neighbor. Push moves leave heights unchanged, and relabel moves
leave arc entries unchanged, as encoded by `Move`. Each function returns `none`
exactly when no move of the specified kind and endpoints satisfies its guard and update.

Sources: A. V. Goldberg and R. E. Tarjan, "A New Approach to the Maximum-Flow Problem",
Journal of the ACM 35(4) (1988), 921–940, §2, equation (4) and Figure 1 (pp. 924–925);
T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, "Introduction to Algorithms",
3rd ed., MIT Press, 2009, §§26.1 and 26.4. -/
public def_wanted localOperations {n : ℕ} (c : Fin n → Fin n → ℕ) (s t : Fin n)
    (f : Flow n) (h : Fin n → ℕ) :
    {operations : LocalOperations n //
      (IsPreflow c s f ↔
        (∀ u v, 0 ≤ f u v ∧ f u v ≤ (c u v : ℤ)) ∧
          ∀ u, u ≠ s → 0 ≤ (∑ v, f v u) - ∑ v, f u v) ∧
      (IsValidLabeling c s t f h ↔
        h s = n ∧ h t = 0 ∧
          ∀ u v, 0 < (c u v : ℤ) - f u v + f v u → h u ≤ h v + 1) ∧
      (∀ u, IsActive s t f u ↔
        u ≠ s ∧ u ≠ t ∧ 0 < (∑ v, f v u) - ∑ v, f u v) ∧
      (∀ (u v : Fin n) (move : Move n),
        operations.push u v = some move ↔
          ∃ (d : ℤ) (saturating : Bool) (g : Flow n),
            let r := (c u v : ℤ) - f u v + f v u
            let cancel := min d (f v u)
            move = Move.push u v d saturating g ∧
              IsPreflow c s f ∧ IsValidLabeling c s t f h ∧ IsActive s t f u ∧
              0 < r ∧ h u = h v + 1 ∧
              d = min ((∑ w, f w u) - ∑ w, f u w) r ∧
              (saturating = true ↔ d = r) ∧
              ∀ i j, g i j = if (i, j) = (v, u) then f i j - cancel
                else if (i, j) = (u, v) then f i j + (d - cancel) else f i j) ∧
      (∀ (u : Fin n) (move : Move n),
        operations.relabel u = some move ↔
          ∃ k : Fin n → ℕ,
            let edge := fun i j => 0 < (c i j : ℤ) - f i j + f j i
            move = Move.relabel u k ∧
              IsPreflow c s f ∧ IsValidLabeling c s t f h ∧ IsActive s t f u ∧
              (∀ v, edge u v → h u ≠ h v + 1) ∧
              (∀ v, v ≠ u → k v = h v) ∧
              ∃ v, edge u v ∧ k u = h v + 1 ∧ ∀ w, edge u w → h v ≤ h w)}

end Cslib.Algorithms.Lean.PushRelabel
