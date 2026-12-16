/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.SmashProduct

/-!
# Tests of the based smash product
-/

universe u

open CategoryTheory Topology MathlibExt.Topology.SmashProductWanted
noncomputable section
namespace MathlibExtTest.SmashProduct

-- On two pointed two-element sets the axes collapse to a single point but (true,true) survives.
private def two : BasedSpace :=
  ⟨Under.mk (TopCat.const (X := TopCat.of PUnit) (Y := TopCat.of Bool) false),
    (inferInstance : CompactlyGeneratedSpace Bool), (inferInstance : WeakHausdorffSpace Bool)⟩

example : let q := smashProduct.quotient two two
    q (false, true) = q (true, false) ∧
      q (true, true) ≠ (smashProduct.obj two two).hom PUnit.unit ∧
      ∀ z, z = q (true, true) ∨ z = q (false, false) := by
  intro q
  refine ⟨(smashProduct.eq_iff ..).mpr (.inr ⟨.inr rfl, .inl rfl⟩), ?_, ?_⟩
  · intro h
    rcases (smashProduct.basepoint_iff ..).mp h with h | h <;> exact Bool.noConfusion h
  · intro z
    obtain ⟨⟨x, y⟩, rfl⟩ := smashProduct.surjective two two z
    change Bool at x y
    cases x <;> cases y
    · exact Or.inr rfl
    · exact Or.inr ((smashProduct.eq_iff ..).mpr (.inr ⟨.inr rfl, .inl rfl⟩))
    · exact Or.inr ((smashProduct.eq_iff ..).mpr (.inr ⟨.inl rfl, .inl rfl⟩))
    · exact Or.inl rfl

-- Induced maps compose as maps on the actual quotient, not just as a formal law on inputs.
example {X Y Z A B C : BasedSpace.{u}} (f : X.val ⟶ Y.val) (g : Y.val ⟶ Z.val)
    (h : A.val ⟶ B.val) (k : B.val ⟶ C.val) :
    smashProduct.map (f ≫ g) (h ≫ k) = smashProduct.map f h ≫ smashProduct.map g k := by
  apply Under.UnderMorphism.ext
  apply TopCat.ext; intro z
  obtain ⟨p, rfl⟩ := smashProduct.surjective X A z
  change (smashProduct.map (f ≫ g) (h ≫ k)).right _ =
    (smashProduct.map g k).right ((smashProduct.map f h).right _)
  rw [smashProduct.map_quotient, smashProduct.map_quotient, smashProduct.map_quotient]
  rfl

end MathlibExtTest.SmashProduct
