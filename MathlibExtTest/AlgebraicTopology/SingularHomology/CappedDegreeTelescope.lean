/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.CappedTelescope.Exhaustion
import MathlibExt.AlgebraicTopology.SingularHomology.CappedTelescope.Filtration

/-!
# Tests of caps, residues, prefix maps and the Prüfer coordinate
-/

noncomputable section
open CategoryTheory Limits Opposite CappedTelescope
namespace CappedDegreeTests

variable {S : TopCat.{0}} (f : S ⟶ S)

example : (finite f 0).hom = 𝟙 S := rfl

example : (extend f 0).right ≫ collapse f 1 = f := by
  exact (extend_collapse f 0).trans (Category.id_comp f)

example (i : ℕ) : (finite f i).hom ≫ prefixLeg f i = anchor f := first_leg f i

example (i : ℕ) : leg f i ≫ comparison f = toCap f i ≫ TopCat.toSSet.map (capLeg f i) :=
  comparison_leg f i

example (c : Cocone (caps f)) (i : ℕ) : capLeg f i ≫ (capColimit f).desc c = c.ι.app i :=
  (capColimit f).fac c i

example (j : SimplexCategoryᵒᵖ) (i : ℕ) (a b : (sc f i).obj j)
    (h : (leg f i).app j a = (leg f i).app j b) : a = b :=
  (simplex_exhaustion f j).1 i h

example (j : SimplexCategoryᵒᵖ) (x : (model f).obj j) : ∃ i a, (leg f i).app j a = x :=
  (simplex_exhaustion f j).2 x

-- Signed residue coordinates and a composite positive multiplier.
example : angle 2 3 ((-1 : ℤ) : ZMod 8) ≠ angle 2 3 1 := fun e =>
  (by decide : ((-1 : ℤ) : ZMod 8) ≠ 1) (angle_injective 2 3 e)

example : angle 6 2 ((-6 : ℤ) : ZMod 36) = angle 6 1 ((-1 : ℤ) : ZMod 6) := by
  have h := angle_next 6 1 (-1)
  rw [show ((6 : ℕ) : ℤ) * (-1) = -6 by decide] at h; exact h

-- A degree-one endomorphism is an actual input even without a degree-map constructor.
example (x : ↥((model (𝟙 (TopCat.sphere.{0} 1))).homology Z 1)) : x = 0 := by
  let g := 𝟙 (TopCat.sphere.{0} 1)
  have d : (H 1).map g = 1 • 𝟙 _ := by simp [g]
  let e := (phaseIso g (by decide) d).addCommGroupIsoToAddEquiv
  apply e.injective; rw [map_zero]; apply Subtype.ext
  obtain ⟨m, h⟩ := (e x).property; simpa using h

section DegreeTwo

variable (g : TopCat.sphere.{0} 1 ⟶ TopCat.sphere 1) (d : (H 1).map g = 2 • 𝟙 _)

include d in
example : mark g (by decide) 3 (-16) = 0 ∧ mark g (by decide) 3 (-4) ≠ 0 := by
  exact ⟨(mark_zero g (by decide) d 3 (-16)).mpr (by decide),
    fun h => (by decide : ¬ (2 : ℤ) ^ 3 ∣ -4) ((mark_zero g (by decide) d 3 (-4)).mp h)⟩

example (z : ℤ) : (hom 1).map (next g 2) (atStage g (by decide) (by decide) d 2 z) =
    atStage g (by decide) (by decide) d 3 (2 * z : ℤ) := atStage_next ..

example : ((phaseIso g (by decide) d).hom ((hom 1).map (leg g 3)
    (atStage g (by decide) (by decide) d 3 ((-1 : ℤ) : ZMod 8)))).val =
    (↑((-1 : ℝ) / 8) : UnitAddCircle) := by
  refine (phaseIso_read g (by decide) d 3 (-1)).trans ?_
  apply congrArg (fun x : ℝ => (x : UnitAddCircle)); norm_num

include d in
example (x : ↥((model g).homology Z 1)) : x ∈ ((hom 1).map (leg g 3)).hom.range ↔ 8 • x = 0 :=
  (stage_image g (by decide) d 3).2 x

include d in
example (x : ↥((model g).homology Z 1)) : x ∈ ((hom 1).map (leg g 0)).hom.range ↔ x = 0 := by
  simpa using (stage_image g (by decide) d 0).2 x

include d in
example : IsZero ((model g).homology Z 2) := other g (by decide) (by decide) d 2 (by decide)
  (by decide)

include d in
example : Nonempty ((model g).homology Z 0 ≅ Z) ∧
    Nonempty ((model g).homology Z 1 ≅ AddCommGrpCat.of (Phase 2)) := by
  obtain ⟨h₀, h₁, -⟩ := prime_groups g (by decide : Nat.Prime 2) d (by decide); exact ⟨h₀, h₁⟩

end DegreeTwo
end CappedDegreeTests
