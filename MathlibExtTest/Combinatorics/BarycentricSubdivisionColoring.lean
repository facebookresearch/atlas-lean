/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BarycentricSubdivisionColoring

namespace MathlibExtTest.Combinatorics.BarycentricSubdivisionColoring

open AbstractSimplicialComplex Finset

private abbrev triangle : AbstractSimplicialComplex (Fin 3) := ⊤
private def corner (i : Fin 3) : triangle.faces := ⟨{i}, triangle.singleton_mem i⟩
private def side : triangle.faces := ⟨{0, 1}, insert_nonempty ..⟩
private def center : triangle.faces := ⟨univ, univ_nonempty⟩

-- The three types of barycenter in a triangle receive three different colors.
example : ∃ c : triangle.faces → Fin 3, c (corner 0) = 0 ∧ c side = 1 ∧ c center = 2 := by
  obtain ⟨c, hc, _⟩ := triangle.exists_dimension_coloring (k := 3)
    (fun s _ => by simpa using s.card_le_univ)
  refine ⟨c, Fin.ext ((hc (corner 0)).trans ?_), Fin.ext ((hc side).trans ?_),
    Fin.ext ((hc center).trans ?_)⟩ <;> decide

-- The old corners no longer form an edge of the subdivided triangle: they are incomparable.
example : ({corner 0, corner 1} : Finset triangle.faces) ∉ triangle.barycentricSubdivision := by
  intro hs
  let s : Finset triangle.faces := {corner 0, corner 1}
  have hc : IsChain (· ≤ ·) (s : Set triangle.faces) := hs.2
  rcases hc.total (x := corner 0) (y := corner 1) (by simp [s]) (by simp [s]) with h | h
  · exact (show ¬ ({0} : Finset (Fin 3)) ⊆ {1} by decide) h
  · exact (show ¬ ({1} : Finset (Fin 3)) ⊆ {0} by decide) h

-- The chain [{0}, {0,1}] is a first-stage edge. In the second stage its barycenter is
-- adjacent to the vertex representing the singleton chain [{0}]. The coloring separates them.
private def flag : triangle.barycentricSubdivision.faces :=
  ⟨{corner 0, side}, insert_nonempty .., by
    simpa using IsChain.pair (r := (· ≤ ·)) (show corner 0 ≤ side by decide)⟩

private def singleFlag : triangle.barycentricSubdivision.faces :=
  ⟨{corner 0}, triangle.barycentricSubdivision.singleton_mem _⟩

example : ∃ c : triangle.barycentricSubdivision.faces → Fin 3, c singleFlag ≠ c flag ∧
    ∀ s ∈ triangle.barycentricSubdivision.barycentricSubdivision,
      Set.InjOn c (s : Set triangle.barycentricSubdivision.faces) := by
  let s : Finset triangle.barycentricSubdivision.faces := {singleFlag, flag}
  have hs : s ∈ triangle.barycentricSubdivision.barycentricSubdivision := by
    refine ⟨insert_nonempty .., ?_⟩
    simpa [s] using IsChain.pair (r := (· ≤ ·)) (show singleFlag ≤ flag by
      change ({corner 0} : Finset triangle.faces) ⊆ {corner 0, side}; simp)
  obtain ⟨c, hc⟩ := exists_coloring_iteratedBarycentricSubdivision_simplex 3 2
  refine ⟨c, fun he => ?_, hc⟩
  have hinj : Set.InjOn (fun v : triangle.barycentricSubdivision.faces => c v)
      (s : Set triangle.barycentricSubdivision.faces) := hc s hs
  exact (show singleFlag ≠ flag by decide) (hinj (by simp [s]) (by simp [s]) he)

end MathlibExtTest.Combinatorics.BarycentricSubdivisionColoring
