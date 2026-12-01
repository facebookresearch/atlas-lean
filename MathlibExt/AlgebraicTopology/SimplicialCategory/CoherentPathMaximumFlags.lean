/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentPathLastMaximum

/-!
# Flag sections of front maxima

For k in the front ordinal [n], the path consisting of all front vertices at most k and the
final vertex has maximum k. These flags define a section of the front-maximum functor. Every
zero-to-last path lies in the flag of its maximum, including paths with gaps.
-/

noncomputable section
universe u
open CategoryTheory

namespace CategoryTheory.CoherentRealization.PathMaximumFlags
open PathLastMaximum
variable {n : ℕ}

/-- The zero-to-last path containing every front vertex at most k and the final vertex. -/
def flag (k : Fin (n + 1)) : LastPath.{u} (0 : Fin (n + 1)) where
  I := Set.Iic (ULift.up.{u} k.castSucc) ∪ {ULift.up.{u} (Fin.last (n + 1))}
  left := Or.inl (Fin.zero_le _)
  right := Or.inr rfl
  left_le x _ := Fin.zero_le x.down
  le_right x _ := Fin.le_last x.down

/-- A front vertex j belongs to the flag at k iff j ≤ k. -/
theorem mem_front_flag (k j : Fin (n + 1)) : j ∈ frontSet 0 (flag.{u} k) ↔ j ≤ k := by
  rw [mem_frontSet]
  change (ULift.up.{u} j.castSucc ≤ ULift.up.{u} k.castSucc ∨ ULift.up.{u} j.castSucc = ULift.up.{u}
    (Fin.last (n + 1))) ↔ j ≤ k
  constructor
  · rintro (h | h)
    · change j.val ≤ k.val at h
      exact h
    · exact False.elim ((ne_of_lt (Fin.castSucc_lt_last j)) (congrArg ULift.down h))
  · intro h
    left
    exact h

/-- The front maximum of the flag at k is k. -/
theorem maximum_flag (k : Fin (n + 1)) : maximum 0 (flag.{u} k) = k := by
  apply le_antisymm
  · apply Finset.max'_le
    intro j hj
    exact (mem_front_flag k j).mp hj
  · exact le_maximum 0 (flag.{u} k) k ((mem_front_flag k k).mpr le_rfl)

/-- An inequality k ≤ l induces inclusion of their flag paths. -/
theorem flag_mono {k l : Fin (n + 1)} (h : k ≤ l) : (flag.{u} k).I ⊆ (flag.{u} l).I := by
  rintro x (hx | hx)
  · left
    exact hx.trans (show ULift.up.{u} k.castSucc ≤ ULift.up.{u} l.castSucc from h)
  · exact Or.inr hx

/-- The functor sending each front ordinal vertex to its initial flag path. -/
def flagFunctor : ULift.{u} (Fin (n + 1)) ⥤ LastPath.{u} (0 : Fin (n + 1)) where
  obj k := flag k.down
  map f := ⟨homOfLE (flag_mono f.down.down)⟩

/-- The flag functor followed by the maximum functor is the identity on the front ordinal. -/
theorem flag_section : flagFunctor.{u} ⋙ maximumFunctor (0 : Fin (n + 1)) =
  𝟭 (ULift.{u} (Fin (n + 1))) := by
  refine Functor.ext (fun k => ULift.ext (maximum_flag k.down)) ?_
  intro k l f
  exact Subsingleton.elim _ _

/-- A nonfinal vertex of a zero-to-last path is at most its maximum front vertex. -/
theorem front_vertex {p : LastPath.{u} (0 : Fin (n + 1))} {x : ULift.{u} (Fin (n + 2))}
    (hx : x ∈ p.I) (hLast : x ≠ ULift.up (Fin.last (n + 1))) :
    x ≤ ULift.up (maximum 0 p).castSucc := by
  have h₀ : x.down ≠ Fin.last (n + 1) := fun h => hLast (ULift.ext h)
  let j := x.down.castPred h₀
  have hj : j ∈ frontSet 0 p := by
    apply (mem_frontSet 0 p j).mpr
    have hJ : ULift.up.{u} j.castSucc = x := ULift.ext (Fin.castSucc_castPred x.down h₀)
    exact hJ.symm ▸ hx
  have h := le_maximum 0 p j hj
  have hJ : x.down = j.castSucc := (Fin.castSucc_castPred x.down h₀).symm
  have hV : x.down.val = j.val := congrArg Fin.val hJ
  change j.val ≤ (maximum 0 p).val at h
  change x.down.val ≤ (maximum 0 p).val
  exact hV.symm ▸ h

/-- Every zero-to-last path is contained in the flag determined by its front maximum. -/
theorem path_le_flag (p : LastPath.{u} (0 : Fin (n + 1))) : p.I ⊆ (flag (maximum 0 p)).I := by
  classical
  intro x hx
  by_cases hLast : x = ULift.up (Fin.last (n + 1))
  · exact Or.inr hLast
  · exact Or.inl (front_vertex hx hLast)

end CategoryTheory.CoherentRealization.PathMaximumFlags
