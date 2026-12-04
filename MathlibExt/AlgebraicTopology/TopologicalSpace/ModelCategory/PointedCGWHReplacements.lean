/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementData
public import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGeneratedFactorization
public import
  MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHModelStructure

/-!
# Functorial replacements of pointed CGWH spaces

A functorial factorization in a category `C` is read on the underlying maps of arrows of
`Under P`; the middle object receives the source structure map followed by the first factor.
Applied to the original fixed-cardinal CGWH small-object factorization of
`CGWH.cofibrantGenerationData`, the original replacement factory gives the cofibrant
replacement of `PointedCGWH = Under CGWH.point`. Since every pointed CGWH space is fibrant,
the identity is a fibrant replacement. No monoidal, enriched or derived structure is used.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open CategoryTheory.MorphismProperty (FunctorialFactorizationData)

namespace CategoryTheory.Under

variable {C : Type u} [Category.{v} C] (P : C) {W₁ W₂ : MorphismProperty C}

/-- The underlying-arrow functor of arrows of `Under P`. -/
abbrev underlyingArrow : Arrow (Under P) ⥤ Arrow C :=
  (Under.forget P).mapArrow

/-- A functorial factorization of `C` read on the underlying maps of arrows of `Under P`. -/
def functorialFactorizationData (F : FunctorialFactorizationData W₁ W₂) :
    FunctorialFactorizationData (W₁.under (X := P)) (W₂.under (X := P)) where
  Z :=
    { obj := fun f ↦ Under.mk (f.left.hom ≫ F.i.app ((underlyingArrow P).obj f))
      map := fun {f g} φ ↦ Under.homMk (F.Z.map ((underlyingArrow P).map φ)) (by
        have h := F.i.naturality ((underlyingArrow P).map φ)
        dsimp at h ⊢
        rw [Category.assoc, ← h, ← Category.assoc, Under.w φ.left])
      map_id := fun f ↦ by
        apply Under.UnderMorphism.ext
        change F.Z.map ((underlyingArrow P).map (𝟙 f)) = 𝟙 _
        rw [(underlyingArrow P).map_id, F.Z.map_id]
      map_comp := fun φ ψ ↦ by
        apply Under.UnderMorphism.ext
        change F.Z.map ((underlyingArrow P).map (φ ≫ ψ)) =
          F.Z.map ((underlyingArrow P).map φ) ≫ F.Z.map ((underlyingArrow P).map ψ)
        rw [(underlyingArrow P).map_comp, F.Z.map_comp] }
  i :=
    { app := fun f ↦ Under.homMk (F.i.app ((underlyingArrow P).obj f)) rfl
      naturality := fun _ _ φ ↦
        Under.UnderMorphism.ext (F.i.naturality ((underlyingArrow P).map φ)) }
  p :=
    { app := fun f ↦ Under.homMk (F.p.app ((underlyingArrow P).obj f)) (by
        have h := congrArg (fun t ↦ t.app ((underlyingArrow P).obj f)) F.fac
        dsimp at h ⊢
        rw [Category.assoc, h]
        exact Under.w f.hom)
      naturality := fun _ _ φ ↦
        Under.UnderMorphism.ext (F.p.naturality ((underlyingArrow P).map φ)) }
  fac := NatTrans.ext (funext fun f ↦
    Under.UnderMorphism.ext (congrArg (fun t ↦ t.app ((underlyingArrow P).obj f)) F.fac))
  hi f := F.hi ((underlyingArrow P).obj f)
  hp f := F.hp ((underlyingArrow P).obj f)

/-- The underlying object of each middle object is the original middle object. -/
theorem functorialFactorizationData_Z_obj_right (F : FunctorialFactorizationData W₁ W₂)
    (f : Arrow (Under P)) :
    ((functorialFactorizationData P F).Z.obj f).right = F.Z.obj ((underlyingArrow P).obj f) :=
  rfl

/-- The underlying first factor is the original first factor. -/
theorem functorialFactorizationData_i_app_right (F : FunctorialFactorizationData W₁ W₂)
    (f : Arrow (Under P)) :
    ((functorialFactorizationData P F).i.app f).right = F.i.app ((underlyingArrow P).obj f) :=
  rfl

/-- The underlying second factor is the original second factor. -/
theorem functorialFactorizationData_p_app_right (F : FunctorialFactorizationData W₁ W₂)
    (f : Arrow (Under P)) :
    ((functorialFactorizationData P F).p.app f).right = F.p.app ((underlyingArrow P).obj f) :=
  rfl

end CategoryTheory.Under

namespace PointedCGWH

open scoped CGWH.modelCategory

/-- The original fixed-cardinal CGWH cofibration–trivial-fibration factorization on pointed
arrows. -/
def cofibrantFactorizationData :
    FunctorialFactorizationData (cofibrations PointedCGWH.{u, v})
      (trivialFibrations PointedCGWH.{u, v}) :=
  Under.functorialFactorizationData CGWH.point.{u, v}
    CGWH.cofibrantGenerationData.{u, v}.cofibrantFactorizationData

/-- The original replacement factory applied to the pointed small-object factorization. -/
def cofibrantReplacement : CofibrantReplacementData (C := PointedCGWH.{u, v}) :=
  CofibrantReplacementData.ofFunctorialFactorization cofibrantFactorizationData

/-- Every pointed CGWH space is fibrant, so the identity is a fibrant replacement. -/
def fibrantReplacement : FibrantReplacementData (C := PointedCGWH.{u, v}) where
  R := 𝟭 _
  r := 𝟙 _
  r_fibrant X := PointedCGWH.modelCategory.allObjectsFibrant X
  r_trivialCofibration X := by
    rw [mem_trivialCofibrations_iff]
    exact ⟨inferInstance, inferInstance⟩

/-- The fibrant replacement is literally the identity functor. -/
theorem fibrantReplacement_R : fibrantReplacement.{u, v}.R = 𝟭 _ :=
  rfl

end PointedCGWH
