/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Prod
public import MathlibExt.Geometry.Metric

/-!
# Ordered and unordered unit-distance counts

`ordered_unit_distance_count` proves that the number of ordered unit-distance pairs in a
finite set of points in the Euclidean plane is twice its number of unordered unit-distance
pairs. Every ordered pair at distance `1` has distinct components, so the filtered product
is the filtered `offDiag`; each unordered pair then contributes exactly its two orientations,
which are the two-element fibers of `Sym2.mk` over the `offDiag`.

Sources: the mathlib Community, [mathlib4](https://github.com/leanprover-community/mathlib4),
`SimpleGraph.dart_card_eq_twice_card_edges` and `SimpleGraph.two_mul_card_edgeFinset`, for the
two orientations of each edge; [Atlas](https://github.com/facebookresearch/atlas-lean),
`distanceMultiplicity` and `unitDistNum`, for the unordered count.
-/

@[expose] public section

open scoped Finset

namespace MathlibExt.Geometry.OrderedUnorderedUnitDistances

open Classical in
/-- The number of ordered unit-distance pairs in a finite set of points in the Euclidean
plane is twice its number of unordered unit-distance pairs, including for empty sets and
singletons.

Sources: the mathlib Community, [mathlib4](https://github.com/leanprover-community/mathlib4),
`SimpleGraph.dart_card_eq_twice_card_edges` and `SimpleGraph.two_mul_card_edgeFinset`, for the
two orientations of each edge; [Atlas](https://github.com/facebookresearch/atlas-lean),
`distanceMultiplicity` and `unitDistNum`, for the unordered count. -/
public theorem ordered_unit_distance_count (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ((P.product P).filter fun pair => dist pair.1 pair.2 = 1).card = 2 * unitDistNum P := by
  have hST : (P.product P).filter (fun pair => dist pair.1 pair.2 = 1)
      = P.offDiag.filter (fun pair => dist pair.1 pair.2 = 1) := by
    ext ⟨a, b⟩
    simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product,
      Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨ha, hb⟩, hd⟩
      refine ⟨⟨ha, hb, ?_⟩, hd⟩
      rintro rfl
      simp at hd
    · rintro ⟨⟨ha, hb, -⟩, hd⟩
      exact ⟨⟨ha, hb⟩, hd⟩
  have hfib : ∀ u ∈ (P.offDiag.filter fun pair => dist pair.1 pair.2 = 1).image
      Sym2.mk.uncurry,
      #{x ∈ P.offDiag.filter fun pair => dist pair.1 pair.2 = 1
        | Sym2.mk.uncurry x = u} = 2 := by
    intro u hu
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hu
    simp only [Finset.mem_filter, Finset.mem_offDiag] at hab
    obtain ⟨⟨ha, hb, hne⟩, hd⟩ := hab
    have hfibset : {x ∈ P.offDiag.filter fun pair => dist pair.1 pair.2 = 1
        | Sym2.mk.uncurry x = Sym2.mk.uncurry (a, b)} = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨-, -, -⟩, -⟩, hxy⟩
        have hxy' : Sym2.mk x y = Sym2.mk a b := hxy
        have h2 := (Sym2.mk_eq_mk_iff (p := (x, y)) (q := (a, b))).mp hxy'
        simpa only [Prod.swap_prod_mk, Prod.mk.injEq] using h2
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨ha, hb, hne⟩, hd⟩, rfl⟩
        · refine ⟨⟨⟨hb, ha, Ne.symm hne⟩, ?_⟩, ?_⟩
          · rw [dist_comm]; exact hd
          · exact Sym2.eq_swap
    have hnotmem : (a, b) ∉ ({(b, a)} : Finset _) := by
      simp only [Finset.mem_singleton, Prod.mk.injEq]
      exact fun h => hne h.1
    rw [hfibset, Finset.card_insert_of_notMem hnotmem, Finset.card_singleton]
  have hEven : Even #(P.offDiag.filter fun pair => dist pair.1 pair.2 = 1) := by
    rw [Finset.card_eq_sum_card_image Sym2.mk.uncurry, Finset.sum_const_nat hfib]
    exact ⟨_, by ring⟩
  rw [hST]
  unfold unitDistNum distanceMultiplicity
  obtain ⟨k, hk⟩ := hEven
  omega

end MathlibExt.Geometry.OrderedUnorderedUnitDistances
