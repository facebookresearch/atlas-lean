/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentSimplex
import Mathlib.Data.Finset.Max
import Mathlib.CategoryTheory.Products.Basic

/-!
# Maximum front vertices of last-interval paths

A path from a front vertex i to the final vertex of [n+1] has a nonempty finite set of front
vertices. Its maximum is monotone under path inclusion and therefore defines a functor to [n].
Union with a preceding front-interval path preserves the maximum of the last-interval factor.
-/

noncomputable section
universe u
open CategoryTheory Opposite

namespace CategoryTheory.CoherentRealization.PathLastMaximum
variable {n : ℕ}

/-- The poset of paths from front vertex i to the final vertex of [n+1]. -/
abbrev LastPath (i : Fin (n + 1)) :=
  SimplicialThickening.Path (ULift.up.{u} i.castSucc) (ULift.up.{u} (Fin.last (n + 1)))

/-- The finite set of front vertices occurring in a last-interval path. -/
def frontSet (i : Fin (n + 1)) (p : LastPath.{u} i) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun j => ULift.up.{u} j.castSucc ∈ p.I)

/-- Membership in frontSet is membership of the corresponding lifted front vertex in the path. -/
theorem mem_frontSet (i : Fin (n + 1)) (p : LastPath.{u} i) (j : Fin (n + 1)) :
    j ∈ frontSet i p ↔ ULift.up.{u} j.castSucc ∈ p.I := by
  classical
  simp only [frontSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The starting front vertex i belongs to the path’s frontSet. -/
theorem source_mem (i : Fin (n + 1)) (p : LastPath.{u} i) : i ∈ frontSet i p :=
  (mem_frontSet i p i).mpr p.left

/-- The frontSet of a last-interval path is nonempty. -/
theorem frontSet_nonempty (i : Fin (n + 1)) (p : LastPath.{u} i) : (frontSet i p).Nonempty
  := ⟨i, source_mem i p⟩

/-- The largest front vertex occurring in the path. -/
def maximum (i : Fin (n + 1)) (p : LastPath.{u} i) : Fin (n + 1) :=
  (frontSet i p).max' (frontSet_nonempty i p)

/-- The front maximum belongs to the path’s frontSet. -/
theorem maximum_mem (i : Fin (n + 1)) (p : LastPath.{u} i) : maximum i p ∈ frontSet i p :=
  Finset.max'_mem _ _

/-- Every vertex of the frontSet is at most its maximum. -/
theorem le_maximum (i : Fin (n + 1)) (p : LastPath.{u} i) (j : Fin (n + 1)) (hj : j ∈
  frontSet i p) :
    j ≤ maximum i p := Finset.le_max' _ j hj

/-- The starting front vertex is at most the path’s front maximum. -/
theorem source_le_maximum (i : Fin (n + 1)) (p : LastPath.{u} i) : i ≤ maximum i p :=
  le_maximum i p i (source_mem i p)

/-- An inclusion of last-interval paths induces inclusion of their frontSets. -/
theorem frontSet_mono (i : Fin (n + 1)) {p q : LastPath.{u} i} (f : p ⟶ q) : frontSet i p
  ⊆ frontSet i q := by
  intro j hj
  exact (mem_frontSet i q j).mpr (f.hom.down.down ((mem_frontSet i p j).mp hj))

/-- The front maximum is monotone under inclusion of last-interval paths. -/
theorem maximum_mono (i : Fin (n + 1)) {p q : LastPath.{u} i} (f : p ⟶ q) : maximum i p
  ≤ maximum i q :=
  le_maximum i q _ (frontSet_mono i f (maximum_mem i p))

/-- The front-maximum functor from last-interval paths to the lifted front ordinal. -/
def maximumFunctor (i : Fin (n + 1)) : LastPath.{u} i ⥤ ULift.{u} (Fin (n + 1)) where
  obj p := ULift.up (maximum i p)
  map f := homOfLE (maximum_mono i f)

/-- Union a front-interval path with a composable last-interval path. -/
def compose (i j : Fin (n + 1))
    (p : SimplicialThickening.Path (ULift.up.{u} i.castSucc) (ULift.up.{u} j.castSucc)) (q :
      LastPath.{u} j)
      : LastPath.{u} i :=
  (SimplicialThickening.compFunctor (SimplicialThickening.mk (ULift.up.{u} i.castSucc))
    (SimplicialThickening.mk (ULift.up.{u} j.castSucc)) (SimplicialThickening.mk
      (ULift.up.{u} (Fin.last (n
      + 1))))).obj (p, q)

/-- Union with a front-interval path preserves the maximum of the last-interval factor. -/
theorem maximum_compose (i j : Fin (n + 1))
    (p : SimplicialThickening.Path (ULift.up.{u} i.castSucc) (ULift.up.{u} j.castSucc)) (q :
      LastPath.{u} j) :
    maximum i (compose i j p q) = maximum j q := by
  apply le_antisymm
  · apply Finset.max'_le
    intro k hk
    have hmem := (mem_frontSet i (compose i j p q) k).mp hk
    change ULift.up.{u} k.castSucc ∈ p.I ∨ ULift.up.{u} k.castSucc ∈ q.I at hmem
    rcases hmem with hp | hq
    · have hkj := p.le_right (ULift.up.{u} k.castSucc) hp
      have h : k ≤ j := by
        change k.val ≤ j.val at hkj
        exact hkj
      exact h.trans (source_le_maximum j q)
    · exact le_maximum j q k ((mem_frontSet j q k).mpr hq)
  · apply le_maximum i (compose i j p q) (maximum j q)
    apply (mem_frontSet i (compose i j p q) _).mpr
    change ULift.up.{u} (maximum j q).castSucc ∈ p.I ∨ ULift.up.{u} (maximum j q).castSucc ∈ q.I
    exact Or.inr ((mem_frontSet j q _).mp (maximum_mem j q))

/-- The maximum functor after path union equals projection to the last factor followed by its
maximum functor.
-/
theorem maximumFunctor_compose (i j : Fin (n + 1)) :
    SimplicialThickening.compFunctor (SimplicialThickening.mk (ULift.up.{u} i.castSucc))
        (SimplicialThickening.mk (ULift.up.{u} j.castSucc)) (SimplicialThickening.mk
          (ULift.up.{u} (Fin.last
          (n + 1)))) ⋙ maximumFunctor i =
      CategoryTheory.Prod.snd (SimplicialThickening.Path (ULift.up.{u} i.castSucc) (ULift.up.{u}
        j.castSucc)) (LastPath.{u} j) ⋙ maximumFunctor j := by
  refine Functor.ext (fun p => ULift.ext (maximum_compose i j p.1 p.2)) ?_
  intro p q f
  exact Subsingleton.elim _ _

/-- In the one-element front ordinal, every path’s front maximum is 0. -/
theorem maximum_zero (i : Fin 1) (p : LastPath.{u} i) : maximum i p = 0 :=
  @Subsingleton.elim (Fin 1) inferInstance _ _

end CategoryTheory.CoherentRealization.PathLastMaximum
