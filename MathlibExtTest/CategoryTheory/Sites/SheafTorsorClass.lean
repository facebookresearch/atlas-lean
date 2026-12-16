/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.SheafTorsorClass
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale

/-!
# Tests for the class of a torsor
-/

@[expose] public section

namespace MathlibExtTest.CategoryTheory.Sites.SheafTorsorClass

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe t v u

section General

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type (max u v)} [Ring R]
  {M : Sheaf J (ModuleCat.{max u v} R)} [HasSheafify J (ModuleCat.{max u v} R)]
  [J.HasSheafCompose (forget (ModuleCat.{max u v} R))]
  [J.PreservesSheafification (forget (ModuleCat.{max u v} R))]
  [HasExt.{t} (Sheaf J (ModuleCat.{max u v} R))]

/-- The class of a torsor is the extension class of its extension sequence. -/
example (T : SheafTorsor M) :
    T.torsorClass = T.extensionSequence_shortExact.extClass :=
  rfl

/-- Isomorphic torsors have the same class. -/
example {T T' : SheafTorsor M} (e : T ≅ T') : T.torsorClass = T'.torsorClass :=
  SheafTorsor.torsorClass_eq_of_hom e.hom

/-- The twist by `s` changes the class by `(s⁻¹)_*`. -/
example (T : SheafTorsor M) (s : M ≅ M) :
    (T.twist s).torsorClass = T.torsorClass.comp (Abelian.Ext.mk₀ s.inv) (zero_add 1) :=
  SheafTorsor.torsorClass_twist T s

/-- The twist by the identity does not change the class. -/
example (T : SheafTorsor M) : (T.twist (Iso.refl M)).torsorClass = T.torsorClass := by
  rw [SheafTorsor.torsorClass_twist, Iso.refl_inv, Abelian.Ext.comp_mk₀_id]

/-- A map of torsors under two coefficient sheaves, equivariant along `α : M ⟶ M'`, pushes the
class forward along `α`. -/
example {M' : Sheaf J (ModuleCat.{max u v} R)} (T : SheafTorsor M) (T' : SheafTorsor M')
    (α : M ⟶ M') (φ : T.P ⟶ T'.P)
    (hφ : ∀ (U : Cᵒᵖ) (p : T.P.obj.obj U) (m : M.obj.obj U),
      φ.hom.app U (T.act U p m) = T'.act U (φ.hom.app U p) ((α.hom.app U).hom m)) :
    T.torsorClass.comp (Abelian.Ext.mk₀ α) (zero_add 1) = T'.torsorClass :=
  SheafTorsor.torsorClass_comp_mk₀ α φ hφ

/-- The map of presheaf extensions sends the class of `(m, [p])` to the class of
`(α(m), [φ(p)])`. -/
example {M' : Sheaf J (ModuleCat.{max u v} R)} (T : SheafTorsor M) (T' : SheafTorsor M')
    (α : M ⟶ M') (φ : T.P ⟶ T'.P)
    (hφ : ∀ (U : Cᵒᵖ) (p : T.P.obj.obj U) (m : M.obj.obj U),
      φ.hom.app U (T.act U p m) = T'.act U (φ.hom.app U p) ((α.hom.app U).hom m))
    (U : Cᵒᵖ) (m : M.obj.obj U) (p : T.P.obj.obj U) :
    ((SheafTorsor.extensionPresheafMap α φ hφ).app U).hom
        (Submodule.Quotient.mk (m, Finsupp.single p 1) : T.Sections U) =
      Submodule.Quotient.mk ((α.hom.app U).hom m, Finsupp.single (φ.hom.app U p) 1) := by
  change (Submodule.Quotient.mk
    (SheafTorsor.extensionMapAux α φ U (m, Finsupp.single p 1)) : T'.Sections U) = _
  simp [SheafTorsor.extensionMapAux]

/-- The middle component of the map of extension sequences is the sheafification of the map of
presheaf extensions. -/
example {M' : Sheaf J (ModuleCat.{max u v} R)} (T : SheafTorsor M) (T' : SheafTorsor M')
    (α : M ⟶ M') (φ : T.P ⟶ T'.P)
    (hφ : ∀ (U : Cᵒᵖ) (p : T.P.obj.obj U) (m : M.obj.obj U),
      φ.hom.app U (T.act U p m) = T'.act U (φ.hom.app U p) ((α.hom.app U).hom m)) :
    (SheafTorsor.extensionSequenceMap α φ hφ).τ₂ =
      (presheafToSheaf J _).map (SheafTorsor.extensionPresheafMap α φ hφ) :=
  rfl

end General

/-- On the small étale site of a scheme, with the integer coefficients of the étale torsion
cohomology, the class of a torsor lies in `Ext¹` from the constant sheaf. -/
noncomputable example (X : Scheme.{0})
    (M : Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} ℤ)))
    [HasExt.{2} (Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} ℤ)))]
    (T : SheafTorsor M) :
    Abelian.Ext.{2} ((constantSheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} ℤ))).obj
      (ModuleCat.of (ULift.{1} ℤ) (ULift.{1} ℤ))) M 1 :=
  T.torsorClass

end MathlibExtTest.CategoryTheory.Sites.SheafTorsorClass
