/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueries

/-!
# An infinite strictly decreasing chain of conjunctive queries

This file extends `CSLibExt.Databases.ConjunctiveQueries` without changing it.

* `pathQuery n`: the query `Q(x) :- R(x, y₁), R(y₁, y₂), …, R(yₙ₋₁, yₙ)` over a binary relation
  `R`, the starts of paths of length `n`.
* `contained_pathQuery_succ` and `not_contained_pathQuery_succ`: each `pathQuery (n + 1)` is
  contained in `pathQuery n`, but not conversely. So the path queries form an infinite strictly
  decreasing chain.

Assignments range over all of `ℕ`, as in `Contained`.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Exercise 6.10.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries

/-- The query `Q(x) :- R(x, y₁), R(y₁, y₂), …, R(yₙ₋₁, yₙ)` over the binary relation `R`
(relation `0`), with variables `0, …, n` and head `x = 0`: the starts of paths of length `n`.
This witness is our own construction. -/
def pathQuery (n : ℕ) : CQ := ⟨[0], (List.range n).map fun i => (0, [i, i + 1])⟩

/-- The body atoms of `pathQuery n` are the `R(i, i + 1)` with `i < n`. -/
theorem mem_pathQuery_body {n : ℕ} {a : ℕ × List ℕ} :
    a ∈ (pathQuery n).body ↔ ∃ i < n, a = (0, [i, i + 1]) := by
  simp only [pathQuery, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩

/-- **Longer paths are contained in shorter ones.** For every `n`, the query `pathQuery (n + 1)`
is contained in `pathQuery n`. Compare Abiteboul, Hull and Vianu, *Foundations of Databases*,
Exercise 6.10(c), p. 138; this path witness is our own construction, and this containment
direction for it is derived here. -/
theorem contained_pathQuery_succ (n : ℕ) : Contained (pathQuery (n + 1)) (pathQuery n) := by
  refine (contained_iff_hom _ _).mpr ⟨id, rfl, fun a ha => ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_pathQuery_body.mp ha
  exact mem_pathQuery_body.mpr ⟨i, by omega, rfl⟩

/-- **Shorter paths are not contained in longer ones.** For every `n`, the query `pathQuery n` is
not contained in `pathQuery (n + 1)`. Compare Abiteboul, Hull and Vianu, *Foundations of
Databases*, Exercise 6.10(c), p. 138; this path witness is our own construction,
and this noncontainment is derived here. -/
theorem not_contained_pathQuery_succ (n : ℕ) :
    ¬ Contained (pathQuery n) (pathQuery (n + 1)) := by
  rw [contained_iff_hom]
  rintro ⟨h, hhead, hbody⟩
  -- Each edge `R(i, i + 1)` of the longer path is sent to an edge `R(j, j + 1)` with `j < n`.
  have step : ∀ i < n + 1, h i < n ∧ h (i + 1) = h i + 1 := by
    intro i hi
    obtain ⟨j, hj, heq⟩ :=
      mem_pathQuery_body.mp (hbody (0, [i, i + 1]) (mem_pathQuery_body.mpr ⟨i, hi, rfl⟩))
    have e : [h i, h (i + 1)] = [j, j + 1] := congrArg Prod.snd heq
    obtain ⟨e₁, e'⟩ := List.cons.inj e
    obtain ⟨e₂, -⟩ := List.cons.inj e'
    omega
  have h0 : h 0 = 0 := (List.cons.inj (hhead : [h 0] = [0])).1
  -- So `h` fixes `0, …, n`, and the edge leaving `n` has nowhere to go.
  have hid : ∀ i ≤ n, h i = i := by
    intro i hi
    induction i with
    | zero => exact h0
    | succ k ih =>
      have hk := step k (by omega)
      have hk' := ih (by omega)
      omega
  have hn := step n (by omega)
  have hn' := hid n le_rfl
  omega

end Cslib.Databases.ConjunctiveQueries
