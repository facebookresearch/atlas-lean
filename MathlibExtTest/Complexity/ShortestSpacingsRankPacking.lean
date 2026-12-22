/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ShortestSpacingsRankPacking
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Two adjacent missing ranks can both land in the two shortest gaps, even
-- with adversarial tie breaking. The same count of separated missing ranks
-- cannot both be covered, even with favorable ties.
example :
    let covered := fun (S : Finset (Fin 4)) (tie : Bool) => ∃ g : Fin 5 → ℝ,
      (∀ j,0<g j) ∧ ∀ i∈S,(((univ.erase i.castSucc).erase i.succ).filter fun j =>
        if tie then g j≤g i.castSucc+g i.succ else g j<g i.castSucc+g i.succ).card<2
    covered {0,1} true ∧ ¬covered {0,3} false := by
  intro covered; constructor
  · exact (shortest_spacings_rank_packing 4 2 {0,1}).2.mpr (by decide)
  · intro h; have impossible := (shortest_spacings_rank_packing 4 2 {0,3}).1.mp h
    exact (by decide : ¬((({0,3} : Finset (Fin 4)).image Fin.castSucc ∪
      ({0,3} : Finset (Fin 4)).image Fin.succ).card≤2+1)) impossible

-- Even selecting ties in favor of the held-out observation, at most k of the
-- n+2 original sample ranks are covered. The two endpoints never fall in an
-- interior gap. This controls marginal coverage under a uniform held-out rank.
example (n k : ℕ) (g : Fin (n+1) → ℝ) (pg : ∀ i,0<g i) :
    let S := univ.filter fun i : Fin n =>
      (((univ.erase i.castSucc).erase i.succ).filter fun j => g j<g i.castSucc+g i.succ).card<k
    S.card≤k := by
  intro S; rcases S.eq_empty_or_nonempty with e|ne
  · simp [e]
  let x := S.max' ne; have hx : x∈S := max'_mem _ ne
  have budget := (shortest_spacings_rank_packing n k S).1.mp
    ⟨g,pg,fun i hi => by simpa only [Bool.false_eq_true,ite_false] using (mem_filter.mp hi).2⟩
  have out : x.succ∉S.image Fin.castSucc := by
    rintro h; obtain ⟨i,hi,e⟩ := mem_image.mp h
    have le : i.val≤x.val := S.le_max' i hi
    have eq : i.val=x.val+1 := congrArg Fin.val e; omega
  have sub : insert x.succ (S.image Fin.castSucc) ⊆ S.image Fin.castSucc ∪ S.image Fin.succ :=
    insert_subset (mem_union_right _ (mem_image_of_mem _ hx)) subset_union_left
  have l := card_le_card sub; rw [card_insert_of_notMem out,card_image_of_injective] at l
  · omega
  · exact Fin.castSucc_injective _
