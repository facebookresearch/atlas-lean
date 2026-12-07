/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified.Mate

/-!
# Both actual adjoint-equivalence bend and unbend cancellations

The existing specified bend operations retain their original unit/counit
Isos. For a genuine adjoint equivalence their forward homs agree with the
existing native homEquiv maps. The native inverse laws then give both whole
Iso cancellations, retaining the SAME chosen inverse and BOTH triangle laws.
No adjointification, replacement cap, or compatibility law is an input.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.Equivalence

open Category Bicategory

universe w v u

noncomputable section

variable {B : Type u} [Bicategory.{w, v} B]

/-- Unbend the original left bend using its SAME counit, unit and inverse.
The whole source Iso is recovered by the native homEquiv1 right inverse. -/
theorem unbendL_bendL {a b c : B} (e : a ≌ b)
    {q : b ⟶ c} {r : a ⟶ c} (n : e.hom ≫ q ≅ r) :
    whiskerLeftIso e.hom (e.toSpecified.bendL n) ≪≫
        (α_ e.hom e.inv r).symm ≪≫
        whiskerRightIso e.unit.symm r ≪≫ λ_ r = n := by
  let adj : e.inv ⊣ e.hom := e.symm.toAdjunction
  have hBend : (e.toSpecified.bendL n).hom =
      adj.homEquiv₁.symm n.hom := by
    dsimp only [SpecifiedEquivalence.bendL, toSpecified,
      SpecifiedEquivalence.ofEquivalence, Adjunction.homEquiv₁,
      Equivalence.symm, Equivalence.toAdjunction, Equivalence.adj,
      bicategoricalIsoComp, bicategoricalComp,
      Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso,
      BicategoricalCoherence.iso, Equiv.symm]
    dsimp
    bicategory
  apply Iso.ext
  change
    e.hom ◁ (e.toSpecified.bendL n).hom ≫ (α_ e.hom e.inv r).inv ≫
        e.unit.inv ▷ r ≫ (λ_ r).hom = n.hom
  rw [hBend]
  exact adj.homEquiv₁.apply_symm_apply n.hom

/-- Unbend the original right bend using its SAME chosen counit. Native
homEquiv2 left-inverse retains both original adjunction triangle proofs. -/
theorem unbendR_bendR {a b c : B} (e : b ≌ c)
    {p : a ⟶ b} {r : a ⟶ c} (n : p ≫ e.hom ≅ r) :
    whiskerRightIso (e.toSpecified.bendR n) e.hom ≪≫
        α_ r e.inv e.hom ≪≫ whiskerLeftIso r e.counit ≪≫ ρ_ r = n := by
  let adj : e.hom ⊣ e.inv := e.toAdjunction
  have hBend : (e.toSpecified.bendR n).hom = adj.homEquiv₂ n.hom := by
    dsimp only [SpecifiedEquivalence.bendR, toSpecified,
      SpecifiedEquivalence.ofEquivalence, Adjunction.homEquiv₂,
      Equivalence.toAdjunction, Equivalence.adj,
      bicategoricalIsoComp, bicategoricalComp,
      Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso,
      BicategoricalCoherence.iso, Equiv.symm]
    dsimp
    bicategory
  apply Iso.ext
  change
    (e.toSpecified.bendR n).hom ▷ e.hom ≫ (α_ r e.inv e.hom).hom ≫
        r ◁ e.counit.hom ≫ (ρ_ r).hom = n.hom
  rw [hBend]
  exact adj.homEquiv₂.symm_apply_apply n.hom

/-- Bending a literal already-bent left square and cancelling back recovers
its SAME original Iso. The inverse unbend law retains both chosen cap cells. -/
theorem bendL_unbendL {a b c : B} (e : a ≌ b)
    {q : b ⟶ c} {r : a ⟶ c} (n : q ≅ e.inv ≫ r) :
    e.toSpecified.bendL
      (whiskerLeftIso e.hom n ≪≫ (α_ e.hom e.inv r).symm ≪≫
        whiskerRightIso e.unit.symm r ≪≫ λ_ r) = n := by
  let adj : e.inv ⊣ e.hom := e.symm.toAdjunction
  have hUnbend :
      (whiskerLeftIso e.hom n ≪≫ (α_ e.hom e.inv r).symm ≪≫
        whiskerRightIso e.unit.symm r ≪≫ λ_ r).hom = adj.homEquiv₁ n.hom := rfl
  apply Iso.ext
  have hBend :
      (e.toSpecified.bendL
        (whiskerLeftIso e.hom n ≪≫ (α_ e.hom e.inv r).symm ≪≫
          whiskerRightIso e.unit.symm r ≪≫ λ_ r)).hom =
        adj.homEquiv₁.symm
          (whiskerLeftIso e.hom n ≪≫ (α_ e.hom e.inv r).symm ≪≫
            whiskerRightIso e.unit.symm r ≪≫ λ_ r).hom := by
    dsimp only [SpecifiedEquivalence.bendL, toSpecified,
      SpecifiedEquivalence.ofEquivalence, Adjunction.homEquiv₁,
      Equivalence.symm, Equivalence.toAdjunction, Equivalence.adj,
      bicategoricalIsoComp, bicategoricalComp,
      Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso,
      BicategoricalCoherence.iso, Equiv.symm]
    dsimp
    bicategory
  exact hBend.trans ((congrArg adj.homEquiv₁.symm hUnbend).trans
    (adj.homEquiv₁.symm_apply_apply n.hom))

/-- The reverse chosen right-bend cancellation is the exact native
homEquiv2 right-inverse, retaining the original inverse/counit record. -/
theorem bendR_unbendR {a b c : B} (e : b ≌ c)
    {p : a ⟶ b} {r : a ⟶ c} (n : p ≅ r ≫ e.inv) :
    e.toSpecified.bendR
      (whiskerRightIso n e.hom ≪≫ α_ r e.inv e.hom ≪≫
        whiskerLeftIso r e.counit ≪≫ ρ_ r) = n := by
  let adj : e.hom ⊣ e.inv := e.toAdjunction
  have hUnbend :
      (whiskerRightIso n e.hom ≪≫ α_ r e.inv e.hom ≪≫
        whiskerLeftIso r e.counit ≪≫ ρ_ r).hom =
      adj.homEquiv₂.symm n.hom := rfl
  apply Iso.ext
  have hBend :
      (e.toSpecified.bendR
        (whiskerRightIso n e.hom ≪≫ α_ r e.inv e.hom ≪≫
          whiskerLeftIso r e.counit ≪≫ ρ_ r)).hom =
      adj.homEquiv₂
        (whiskerRightIso n e.hom ≪≫ α_ r e.inv e.hom ≪≫
          whiskerLeftIso r e.counit ≪≫ ρ_ r).hom := by
    dsimp only [SpecifiedEquivalence.bendR, toSpecified,
      SpecifiedEquivalence.ofEquivalence, Adjunction.homEquiv₂,
      Equivalence.toAdjunction, Equivalence.adj,
      bicategoricalIsoComp, bicategoricalComp,
      Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso,
      BicategoricalCoherence.iso, Equiv.symm]
    dsimp
    bicategory
  exact hBend.trans ((congrArg adj.homEquiv₂ hUnbend).trans
    (adj.homEquiv₂.apply_symm_apply n.hom))

end
end CategoryTheory.Bicategory.Equivalence

#print axioms CategoryTheory.Bicategory.Equivalence.unbendL_bendL
#print axioms CategoryTheory.Bicategory.Equivalence.unbendR_bendR

#print axioms CategoryTheory.Bicategory.Equivalence.bendL_unbendL
#print axioms CategoryTheory.Bicategory.Equivalence.bendR_unbendR
