/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.SheafTorsorOfExtensionClass

/-!
# Tests for the torsor of an extension

The class of the torsor of an extension is checked against the conventions of
`SheafTorsor.torsorClass`: a torsor and the torsor of its own extension have the same class, both by
the isomorphism `isoOfShortExactExtension` (through `torsorClass_comp_mk₀`) and by
`torsorClass_ofShortExact`, and for a twisted torsor `torsorClass_ofShortExact` agrees with
`torsorClass_twist`.
-/

@[expose] public section

namespace MathlibExtTest.CategoryTheory.Sites.SheafTorsorOfExtension

open _root_.CategoryTheory

universe t v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type (max u v)} [Ring R]
  [HasSheafify J (ModuleCat.{max u v} R)] [J.HasSheafCompose (forget (ModuleCat.{max u v} R))]
  [J.PreservesSheafification (forget (ModuleCat.{max u v} R))]
  [HasExt.{t} (Sheaf J (ModuleCat.{max u v} R))]
  {M : Sheaf J (ModuleCat.{max u v} R)}

/-- A section of the torsor of an extension is a section of the middle term over the given
section, and sections of the kernel act by addition. -/
example {S : ShortComplex (Sheaf J (ModuleCat.{max u v} R))} (hS : S.ShortExact)
    (q : (S.X₃.obj ⋙ forget (ModuleCat.{max u v} R)).sections) (U : Cᵒᵖ)
    (e : (SheafTorsor.ofShortExact hS q).P.obj.obj U) (m : S.X₁.obj.obj U) :
    (S.g.hom.app U).hom (@Subtype.val (S.X₂.obj.obj U) _ ((SheafTorsor.ofShortExact hS q).act U e m))
      = q.1 U :=
  ((SheafTorsor.ofShortExact hS q).act U e m).2

/-- The torsor of the extension of `P` has the class of `P`, by the isomorphism. -/
example (T : SheafTorsor M) :
    T.torsorClass.{t} = (SheafTorsor.ofShortExact T.extensionSequence_shortExact
      (SheafTorsor.oneSection (Iso.refl _))).torsorClass :=
  SheafTorsor.torsorClass_eq_of_hom (SheafTorsor.isoOfShortExactExtension T).hom

/-- The torsor of the extension of `P` has the class of `P`, by the extension class formula: the
two computations agree, so the sign of `torsorClass_ofShortExact` is that of `torsorClass`. -/
example (T : SheafTorsor M) :
    (SheafTorsor.ofShortExact T.extensionSequence_shortExact
      (SheafTorsor.oneSection (Iso.refl _))).torsorClass.{t} = T.torsorClass := by
  have h := SheafTorsor.torsorClass_ofShortExact.{t} T.extensionSequence_shortExact
    (Iso.refl ((constantSheaf J (ModuleCat.{max u v} R)).obj (ModuleCat.of R R)))
  have h₂ : (Abelian.Ext.mk₀ (𝟙 ((constantSheaf J (ModuleCat.{max u v} R)).obj
      (ModuleCat.of R R)))).comp T.extensionSequence_shortExact.extClass.{t} (zero_add 1) =
      T.torsorClass := Abelian.Ext.mk₀_id_comp _
  exact h.trans h₂

/-- For a twisted torsor `P^s`, `torsorClass_ofShortExact` on the extension of `P^s` agrees with
`torsorClass_twist`: both give `(s⁻¹)_* [P]`. -/
example (T : SheafTorsor M) (s : M ≅ M) :
    (SheafTorsor.ofShortExact (T.twist s).extensionSequence_shortExact
      (SheafTorsor.oneSection (Iso.refl _))).torsorClass.{t} =
      T.torsorClass.comp (Abelian.Ext.mk₀ s.inv) (zero_add 1) := by
  have h := SheafTorsor.torsorClass_ofShortExact.{t} (T.twist s).extensionSequence_shortExact
    (Iso.refl ((constantSheaf J (ModuleCat.{max u v} R)).obj (ModuleCat.of R R)))
  have h₂ : (Abelian.Ext.mk₀ (𝟙 ((constantSheaf J (ModuleCat.{max u v} R)).obj
      (ModuleCat.of R R)))).comp (T.twist s).extensionSequence_shortExact.extClass.{t}
        (zero_add 1) = (T.twist s).torsorClass := Abelian.Ext.mk₀_id_comp _
  exact h.trans (h₂.trans (SheafTorsor.torsorClass_twist T s))

/-- Every extension class with quotient the constant sheaf `R` is a torsor class. -/
example {S : ShortComplex (Sheaf J (ModuleCat.{max u v} R))} (hS : S.ShortExact)
    (e : S.X₃ ≅ (constantSheaf J (ModuleCat.{max u v} R)).obj (ModuleCat.of R R)) :
    ∃ T : SheafTorsor S.X₁,
      T.torsorClass.{t} = (Abelian.Ext.mk₀ e.inv).comp hS.extClass (zero_add 1) :=
  ⟨_, SheafTorsor.torsorClass_ofShortExact hS e⟩

/-- The map `toX₂` sends the class of `(m, [p])` to `S.f m + p`. -/
example {S : ShortComplex (Sheaf J (ModuleCat.{max u v} R))} (hS : S.ShortExact)
    (q : (S.X₃.obj ⋙ forget (ModuleCat.{max u v} R)).sections) (U : Cᵒᵖ) (m : S.X₁.obj.obj U)
    (p : (SheafTorsor.ofShortExact hS q).P.obj.obj U) :
    ((SheafTorsor.toX₂ hS q).app U).hom (Submodule.Quotient.mk (m, Finsupp.single p 1) :
        (SheafTorsor.ofShortExact hS q).Sections U) =
      (S.f.hom.app U).hom m + @Subtype.val (S.X₂.obj.obj U) _ p := by
  change SheafTorsor.toX₂Aux hS q U (m, Finsupp.single p 1) = _
  simp [SheafTorsor.toX₂Aux]

/-- The isomorphism of a torsor with the torsor of its extension sends `p` to the image of the
class of `(0, [p])` in the sheafification. -/
example (T : SheafTorsor M) (U : Cᵒᵖ) (p : T.P.obj.obj U) :
    @Subtype.val (T.extensionSequence.X₂.obj.obj U) _
        ((SheafTorsor.isoOfShortExactExtension T).hom.hom.hom.app U p) =
      ((toSheafify J T.extensionPresheaf).app U).hom
        (Submodule.Quotient.mk ((0 : M.obj.obj U), Finsupp.single p (1 : R))) :=
  rfl

end MathlibExtTest.CategoryTheory.Sites.SheafTorsorOfExtension
