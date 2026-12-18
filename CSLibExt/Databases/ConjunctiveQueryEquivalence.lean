/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueries
public import Mathlib.Data.Set.Function

/-!
# Equivalent conjunctive queries

This file extends `CSLibExt.Databases.ConjunctiveQueries` without changing it.

* `exists_injOn_head_of_contained_of_contained`: if two conjunctive queries are contained in each
  other, then the head of one is the image of the head of the other under a map that is one-to-one
  on the variables of that head.

Assignments range over all of `ℕ`, as in `Contained`.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Section 6.2 (Corollary 6.2.5).
* A. K. Chandra and P. M. Merlin, *Optimal implementation of conjunctive queries in relational
  data bases*, Proceedings of the 9th Annual ACM Symposium on Theory of Computing (STOC), 1977.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries

/-- If mapping `f` over the list `l` gives back `l`, then `f` fixes every entry of `l`. -/
private theorem apply_eq_of_map_eq_self {f : ℕ → ℕ} :
    ∀ l : List ℕ, l.map f = l → ∀ v ∈ l, f v = v
  | [], _, v, hv => by simp at hv
  | x :: xs, h, v, hv => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h.1
    · exact apply_eq_of_map_eq_self xs h.2 v hv

/-- **Heads of equivalent queries agree up to renaming.** If conjunctive queries `Q` and `Q'` are
each contained in the other, then some map `h` sends the head of `Q` to the head of `Q'` and is
one-to-one on the variables occurring in the head of `Q`. Compare Abiteboul, Hull and Vianu,
*Foundations of Databases*, Section 6.2, p. 118, the remark following Corollary 6.2.5. -/
theorem exists_injOn_head_of_contained_of_contained {Q Q' : CQ}
    (h₁ : Contained Q Q') (h₂ : Contained Q' Q) :
    ∃ h : ℕ → ℕ, Q.head.map h = Q'.head ∧ Set.InjOn h {v | v ∈ Q.head} := by
  obtain ⟨θ, hθhead, -⟩ := (contained_iff_hom Q Q').mp h₁
  obtain ⟨lam, hlamhead, -⟩ := (contained_iff_hom Q' Q).mp h₂
  refine ⟨lam, hlamhead, ?_⟩
  have hmap : Q.head.map (θ ∘ lam) = Q.head := by
    rw [← List.map_map, hlamhead, hθhead]
  have hfix : ∀ v ∈ Q.head, (θ ∘ lam) v = v := apply_eq_of_map_eq_self _ hmap
  intro v hv w hw hvw
  calc v = θ (lam v) := (hfix v hv).symm
    _ = θ (lam w) := by rw [hvw]
    _ = w := hfix w hw

end Cslib.Databases.ConjunctiveQueries
