/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularCohomology.PathValues
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic

/-! Tests for path values, noncontinuous primitives, and empty components. -/

open SingularPathValue
noncomputable section
namespace SingularPathValueTest

private abbrev L := TopCat.of ℝ
private abbrev Z := AddCommGrpCat.of ℤ
private def height (x : ℝ) : ℤ := if x = 0 then 3 else -2

-- A cocycle with period zero need not have value zero on paths. The primitive is
-- an ordinary point function: on the real line it jumps at zero.
example : ∃ c : ((Cochains L Z).d 1 2).hom.ker,
    c.val ∈ ((Cochains L Z).d 0 1).hom.range ∧
    ∀ p : Path (0 : ℝ) 1, value c.val p = -5 ∧ value c.val p.symm = 5 := by
  let F {x y : L} (_ : Path x y) : ℤ := height y - height x
  obtain ⟨c, h, _⟩ := existsUnique_cocycle (X := L) (G := Z) F
    (fun {x y z} p q ↦ by dsimp [F]; abel) (fun _ ↦ rfl)
  refine ⟨c, (coboundary_iff c.property).mpr (fun p q ↦ (h p).trans (h q).symm), ?_⟩
  intro p; rw [h p, h p.symm]; norm_num [F, height]

-- With no points at all there are no normalization constraints to choose and
-- the primitive of the zero singular cochain is still unique.
example : ∃! u : PEmpty.{1} → ℤ,
    IsPrimitive (X := TopCat.of PEmpty.{1}) (G := Z) 0 u := by
  refine ⟨PEmpty.elim, ?_, fun u _ ↦ funext (fun x ↦ x.elim)⟩
  intro x; exact x.elim

-- Distinct constants are independently prescribed on the components of a
-- discrete two-point space, not only up to one constant for the whole space.
example (a b : ℤ) : ∃! u : Bool → ℤ,
    IsPrimitive (X := TopCat.of Bool) (G := Z) 0 u ∧ u false = a ∧ u true = b := by
  let X := TopCat.of Bool
  let mark (k : ZerothHomotopy X) := k.out
  have marks (k : ZerothHomotopy X) : ZerothHomotopy.mk (mark k) = k := Quotient.out_eq k
  have fixed (x : X) : mark (.mk x) = x := by
    obtain ⟨p⟩ := (Quotient.exact (marks (.mk x)) : Joined (mark (.mk x)) x)
    exact (isPreconnected_range p.continuous).subsingleton p.source_mem_range p.target_mem_range
  let v (k : ZerothHomotopy X) := if mark k then b else a
  obtain ⟨u, ⟨hu, hv⟩, _⟩ := normalized_primitive (X := X) (G := Z) (c := 0)
    (show (0 : (Cochains X Z).X 1) ∈ ((Cochains X Z).d 0 1).hom.range from ⟨0, map_zero _⟩)
    mark marks v
  have at_mark (x : X) := hv (.mk x)
  simp only [v, fixed] at at_mark
  refine ⟨u, ⟨hu, at_mark false, at_mark true⟩, ?_⟩
  rintro w ⟨_, hf, ht⟩; funext x; cases x
  · exact hf.trans (at_mark false).symm
  · exact ht.trans (at_mark true).symm

end SingularPathValueTest
