/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AbelianSchemeCat

/-!
# Tests for abelian schemes as group schemes

The trivial group scheme over any base scheme, with structure morphism the identity, is an abelian
scheme, and its identity homomorphism is an isogeny. Over a field this gives an abelian variety.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExtTest.AlgebraicGeometry.AbelianSchemeCat

open CategoryTheory
open _root_.AlgebraicGeometry
open MathlibExt

/-- The trivial abelian scheme over `S`: the unit group object, whose structure morphism is the
identity of `S`. -/
def trivial (S : Scheme) : AbelianSchemeCat S where
  obj := Grp.trivial (Over S)
  property := by
    refine ⟨?_, ?_, ?_⟩
    · change Smooth (𝟙 S)
      infer_instance
    · change IsProper (𝟙 S)
      infer_instance
    · change GeometricallyConnected (𝟙 S)
      constructor
      intro K _ y Z fst snd h
      have : IsIso snd := h.isIso_snd_of_isIso
      exact snd.homeomorph.connectedSpace_iff.mpr inferInstance

/-- The identity homomorphism of the trivial abelian scheme is an isogeny. -/
example (S : Scheme) : AbelianSchemeCat.IsIsogeny (𝟙 (trivial S)) := by
  change IsFinite (𝟙 S) ∧ Surjective (𝟙 S)
  exact ⟨inferInstance, inferInstance⟩

/-- The trivial abelian variety over a field. -/
example (k : Type) [Field k] : AbelianVarietyCat k := trivial _

-- Membership gives the instances on the structure morphism.
example {S : Scheme} (A : AbelianSchemeCat S) : IsProper A.obj.X.hom := inferInstance

end MathlibExtTest.AlgebraicGeometry.AbelianSchemeCat
