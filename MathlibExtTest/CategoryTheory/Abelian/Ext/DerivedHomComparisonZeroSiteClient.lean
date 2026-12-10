/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.Ext.DerivedHomComparisonZero
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.GlobalSections
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
universe u v w

namespace DerivedHomComparisonZeroSiteClient

variable {B : Type u} [Category.{v} B] (J : GrothendieckTopology B)
  [HasSheafify J AddCommGrpCat.{w}]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{w})]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{w})]

/-- The normalized family satisfies the literal terminal-section equation on any site.
The terminal-object instance is earned from the supplied terminal object. -/
theorem normalizedGamma_zero_sections {T : B} (hT : IsTerminal T)
    (Q : Sheaf J AddCommGrpCat.{w}) (x : Sheaf.H.{w, w, v, u} Q 0) :
    letI : HasTerminal B := hT.hasTerminal
    let Γ := Sheaf.Γ J AddCommGrpCat.{w}
    let adj := constantSheafΓAdj J AddCommGrpCat.{w}
    letI : Γ.Additive := adj.right_adjoint_additive
    letI : Γ.IsRightAdjoint := adj.isRightAdjoint
    (Sheaf.ΓNatIsoSheafSections J AddCommGrpCat.{w} hT).hom.app Q
      (Γ.rightDerivedZeroIsoSelf.hom.app Q
        ((adj.normalizedExtRightDerivedIso 0).hom.app Q x)) =
      Sheaf.H.equiv₀.{w, w, v, u} Q hT x := by
  letI : HasTerminal B := hT.hasTerminal
  let Γ := Sheaf.Γ J AddCommGrpCat.{w}
  let adj := constantSheafΓAdj J AddCommGrpCat.{w}
  letI : Γ.Additive := adj.right_adjoint_additive
  letI : Γ.IsRightAdjoint := adj.isRightAdjoint
  have hzero := adj.normalizedExtRightDerivedIso_zero_apply Q x
  calc
    _ = (Sheaf.ΓNatIsoSheafSections J AddCommGrpCat.{w} hT).hom.app Q
        (adj.integerHomAddEquiv Q (Abelian.Ext.addEquiv₀ x)) :=
      congrArg ((Sheaf.ΓNatIsoSheafSections J AddCommGrpCat.{w} hT).hom.app Q) hzero
    _ = (constantSheafAdj J AddCommGrpCat.{w} hT).integerHomAddEquiv Q
        (Abelian.Ext.addEquiv₀ x) :=
      adj.integerHomAddEquiv_rightAdjointUniq (constantSheafAdj J AddCommGrpCat.{w} hT)
        Q (Abelian.Ext.addEquiv₀ x)
    _ = _ := rfl

end DerivedHomComparisonZeroSiteClient
