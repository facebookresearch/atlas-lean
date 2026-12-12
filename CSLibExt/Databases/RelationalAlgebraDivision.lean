/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.RelationalAlgebra

/-!
# Relational division

This file extends `CSLibExt.Databases.RelationalAlgebra` without changing it.

* `divide S T r s`: the division of a relation `r` over `S` by a relation `s` over `T`, the
  tuples `t` of the projection of `r` onto `S \ T` such that the join of `{t}` with `s` is
  contained in `r`.
* `divide_eq_sdiff`: division is expressed by projection, natural join and difference:
  `r ÷ s = π_X(r) \ π_X((π_X(r) ⋈ s) \ r)` with `X = S \ T`.
* `divide_mono_left` and `divide_anti_right`: division is monotone in the dividend and antitone
  in the divisor.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Exercise 5.8.
-/

@[expose] public section

namespace Cslib.Databases

variable {A D : Type*}

/-- **Relational division.** For finite sets of attributes `S` and `T` and finite sets of tuples
`r` and `s`, the division of `r` by `s` is the set of tuples `t` of the projection of `r` onto
`S \ T` such that the natural join of `{t}` with `s` is contained in `r`. This is the division
of Abiteboul, Hull and Vianu, *Foundations of Databases*, Exercise 5.8, p. 99, which is defined
there for `r` over `S` and `s` over `T` with `T ⊆ S`; here `S`, `T`, `r` and `s` are arbitrary. -/
def divide [DecidableEq A] [DecidableEq D] [Fintype A] (S T : Finset A)
    (r s : Finset (Tuple A D)) : Finset (Tuple A D) :=
  (project (S \ T) r).filter fun t => join {t} s ⊆ r

/-- A tuple `t` is in the division of `r` by `s` exactly when `t` is in the projection of `r`
onto `S \ T` and the natural join of `{t}` with `s` is contained in `r`. -/
theorem mem_divide [DecidableEq A] [DecidableEq D] [Fintype A] {S T : Finset A}
    {r s : Finset (Tuple A D)} {t : Tuple A D} :
    t ∈ divide S T r s ↔ t ∈ project (S \ T) r ∧ join {t} s ⊆ r := by
  unfold divide
  exact Finset.mem_filter

/-- Membership in the join of a single tuple with a relation. -/
private theorem mem_join_singleton [DecidableEq D] [Fintype A] {t w : Tuple A D}
    {s : Finset (Tuple A D)} :
    w ∈ join {t} s ↔ ∃ v ∈ s, Tuple.Compatible t v ∧ Tuple.merge t v = w := by
  rw [mem_join]
  constructor
  · rintro ⟨u, hu, v, hv, hc, rfl⟩
    obtain rfl := Finset.mem_singleton.mp hu
    exact ⟨v, hv, hc, rfl⟩
  · rintro ⟨v, hv, hc, rfl⟩
    exact ⟨t, Finset.mem_singleton_self t, v, hv, hc, rfl⟩

/-- **Division in the named algebra.** Let `r` be a relation over `S`, that is, every tuple of
`r` is defined exactly on `S`, and write `X = S \ T`. Then for every finite set of tuples `s`,
the division of `r` by `s` is `π_X(r) \ π_X((π_X(r) ⋈ s) \ r)`, an expression in projection,
natural join and difference; no hypothesis on `s` or `T` is needed. Abiteboul, Hull and Vianu,
*Foundations of Databases*, Exercise 5.8, p. 99, asks how the named algebra can simulate
division; this expression is derived here. -/
theorem divide_eq_sdiff [DecidableEq A] [DecidableEq D] [Fintype A] {S T : Finset A}
    {r : Finset (Tuple A D)} (s : Finset (Tuple A D)) (hr : IsOver S r) :
    divide S T r s =
      project (S \ T) r \ project (S \ T) (join (project (S \ T) r) s \ r) := by
  have hP : IsOver (S \ T) (project (S \ T) r) :=
    isOver_project hr fun _ ha => (Finset.mem_sdiff.mp ha).1
  ext t
  rw [mem_divide, Finset.mem_sdiff]
  refine and_congr_right fun ht => ?_
  constructor
  · intro hsub hmem
    obtain ⟨w, hw, hwt⟩ := Finset.mem_image.mp hmem
    obtain ⟨hwj, hwr⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_join.mp hwj
    have hut : u = t := (Tuple.restrict_merge_left (hP u hu)).symm.trans hwt
    subst hut
    exact hwr (hsub (mem_join_singleton.mpr ⟨v, hv, huv, rfl⟩))
  · intro hnot w hw
    by_contra hwr
    obtain ⟨v, hv, htv, rfl⟩ := mem_join_singleton.mp hw
    exact hnot (Finset.mem_image.mpr ⟨Tuple.merge t v,
      Finset.mem_sdiff.mpr ⟨mem_join.mpr ⟨t, ht, v, hv, htv, rfl⟩, hwr⟩,
      Tuple.restrict_merge_left (hP t ht)⟩)

/-- **Division is monotone in the dividend.** For all `S`, `T` and `s`, if `r ⊆ r'`, then the
division of `r` by `s` is contained in the division of `r'` by `s`. Abiteboul, Hull and Vianu,
*Foundations of Databases*, Exercise 5.8, p. 99, asks whether division is monotonic; this answer
is derived here. -/
theorem divide_mono_left [DecidableEq A] [DecidableEq D] [Fintype A] {S T : Finset A}
    {r r' s : Finset (Tuple A D)} (h : r ⊆ r') : divide S T r s ⊆ divide S T r' s := by
  intro t ht
  rw [mem_divide] at ht ⊢
  obtain ⟨htr, hsub⟩ := ht
  exact ⟨Finset.image_subset_image h htr, hsub.trans h⟩

/-- **Division is antitone in the divisor.** For all `S`, `T` and `r`, if `s ⊆ s'`, then the
division of `r` by `s'` is contained in the division of `r` by `s`. Abiteboul, Hull and Vianu,
*Foundations of Databases*, Exercise 5.8, p. 99, asks whether division is monotonic; this answer
is derived here. -/
theorem divide_anti_right [DecidableEq A] [DecidableEq D] [Fintype A] {S T : Finset A}
    {r s s' : Finset (Tuple A D)} (h : s ⊆ s') : divide S T r s' ⊆ divide S T r s := by
  intro t ht
  rw [mem_divide] at ht ⊢
  obtain ⟨htr, hsub⟩ := ht
  refine ⟨htr, fun w hw => hsub ?_⟩
  obtain ⟨v, hv, htv, rfl⟩ := mem_join_singleton.mp hw
  exact mem_join_singleton.mpr ⟨v, h hv, htv, rfl⟩

end Cslib.Databases
