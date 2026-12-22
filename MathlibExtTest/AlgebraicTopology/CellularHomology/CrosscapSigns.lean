/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.CellularHomology.CrosscapSigns.Groups
import MathlibExt.AlgebraicTopology.CellularHomology.CrosscapSigns.Sheets
import Mathlib.Tactic

/-!
# Signed crosscap words, orientation classes and mixed characters
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits CellularHomology.CrosscapSigns
namespace CrosscapSignsTest

-- Two reversing crosscaps (0, 2), two preserving crosscaps (1, 3).
private abbrev e (i : Fin 4) : Bool := decide (i = 0 ∨ i = 2)
private abbrev vector : (Fin 4 → ℤ) := ![-3, 5, 3, 7]
private lemma closed : vector ∈ Cycles e := (cycle_total e _).mpr (by decide)
private abbrev cycle : Cycles e := ⟨vector, closed⟩
private abbrev b := other e 0 1 (by decide) (by decide)
private abbrev j₂ : {i // i ≠ b} := ⟨⟨2, by decide⟩, by decide⟩
private abbrev j₃ : {i // i ≠ b} := ⟨⟨3, by decide⟩, by decide⟩

example : character e (PresentedGroup.of 2) = -1 := character_generator ..
example : character e (PresentedGroup.of 1) = 1 := character_generator ..
example : finish e [0, 1, 0] false = false ∧ traversals e [0, 1, 0] false 1 true = 1 ∧
    walk e [0, 1, 0] 1 = -1 := by decide
example : finish e (polygon 4) true = true := squares_close ..
example : walk e (polygon 4) 2 = 0 := (polygon_read e 2).trans (by decide)
example : walk e (polygon 4) 3 = 2 := (polygon_read e 3).trans (by decide)
example : lower e (edge 0) = -2 := (lower_edge e 0).trans (by decide)
example : upper e (-3) 3 = -6 := (upper_apply e (-3) 3).trans (by decide)
example : IsZero ((complex e).homology 2) := no_top e 1 (by decide)
example : vertexParity e 0 (by decide) (vertexClass e 5) = 1 :=
  (vertexParity_read e 0 (by decide) 5).trans (by decide)
example : (mixedMiddle e 0 1 (by decide) (by decide) (middleClass e cycle)).1 j₂ = 3 := by
  rw [mixed_read]; decide
example : (mixedMiddle e 0 1 (by decide) (by decide) (middleClass e cycle)).1 j₃ = 2 := by
  rw [mixed_read]; decide
example : (mixedMiddle e 0 1 (by decide) (by decide) (middleClass e cycle)).2 = 1 := by
  rw [mixed_read]; decide
example : mixedMiddle e 0 1 (by decide) (by decide)
    (middleClass e ⟨preserved e, preservingSum_closed e⟩) = (0, 1) := mixed_torsion ..

-- The orientation line on RP², the Klein bottle and the nonorientable genus-three surface.
example : Nonempty ((complex (orientation 1)).homology 1 ≃+ (Fin 0 → ℤ)) :=
  (orientation_groups 0).2.1
example : ℤ ≃+ (complex (orientation 2)).homology 2 := fundamental _ (fun _ => rfl)
example : orientedMiddle (orientation 2) 0 (fun _ => rfl) (differenceClass 0 1)
    (⟨1, by decide⟩ : {i : Fin 2 // i ≠ 0}) = 1 := by
  rw [difference_read (0 : Fin 2) ⟨1, by decide⟩]; simp
example : Nonempty ((complex (orientation 3)).homology 1 ≃+ (Fin 2 → ℤ)) :=
  (orientation_groups 2).2.1
example : IsZero ((complex (orientation 3)).homology 8) := higher _ 5

-- Trivial transport on the Klein bottle has a different middle and top group.
example : Nonempty ((complex (fun _ : Fin 2 => false)).homology 1 ≃+ (Fin 1 → ℤ) × ZMod 2) :=
  (trivial_groups _ (fun _ => rfl)).2.1
example : IsZero ((complex (fun _ : Fin 2 => false)).homology 2) := no_top _ 0 rfl

end CrosscapSignsTest
