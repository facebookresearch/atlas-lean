/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailNaturality
public import MathlibExt.Algebra.Homology.ResolutionProductTailCommonBoundary
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntSecondFamilyCoefficientFunctor

/-!
# Bicomplex maps on the original product-total homology filtration

An actual bicomplex map gives the existing contravariant tail and total
maps. Their inclusion square induces a native image map on each homology
filtration piece. The maps commute with the original monic steps and hence
descend to the original cokernel grades. Identities, composition and the
mixed coefficient square retain these same maps and projections.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v uC vC uD vD

namespace HomologicalComplex₂.ResolutionProductTailCommonBoundary

variable {D : Type u} [Category.{v} D] [Abelian D]
  {K L M : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)}
  [K.HasTotal (.down ℤ)] [L.HasTotal (.down ℤ)] [M.HasTotal (.down ℤ)]

/-- The native image map of the original tail-to-total homology square. -/
def imagePieceHom (w : K ⟶ L) (p n : ℤ) : imagePiece L p n ⟶ imagePiece K p n :=
  image.map (Arrow.homMk' (homologyMap (dualResolutionTailHom w p) n)
    (homologyMap (oppositeTotalMap w) n) (by
      rw [toTotal, toTotal, ← homologyMap_comp, ← homologyMap_comp,
        dualResolutionTailHom_inclusion w p]))

/-- The filtration map retains its original inclusion into total cohomology. -/
@[reassoc]
theorem imagePieceHom_ι (w : K ⟶ L) (p n : ℤ) :
    imagePieceHom w p n ≫ image.ι (toTotal K p n) =
      image.ι (toTotal L p n) ≫ homologyMap (oppositeTotalMap w) n :=
  image.map_ι _

/-- The image map retains the original quotient from tail cohomology. -/
@[reassoc]
theorem imagePieceHom_fromTail (w : K ⟶ L) (p n : ℤ) :
    factorThruImage (toTotal L p n) ≫ imagePieceHom w p n =
      homologyMap (dualResolutionTailHom w p) n ≫ factorThruImage (toTotal K p n) :=
  image.factor_map _

/-- Identity bicomplex maps induce identity maps on each filtration piece. -/
@[simp]
theorem imagePieceHom_id (p n : ℤ) : imagePieceHom (𝟙 K) p n = 𝟙 _ := by
  apply (cancel_mono (image.ι (toTotal K p n))).1
  simp only [imagePieceHom_ι, oppositeTotalMap_id, homologyMap_id,
    Category.comp_id, Category.id_comp]

/-- Filtration maps compose in the same direction as the original product-total maps. -/
@[reassoc]
theorem imagePieceHom_comp (w : K ⟶ L) (v : L ⟶ M) (p n : ℤ) :
    imagePieceHom (w ≫ v) p n = imagePieceHom v p n ≫ imagePieceHom w p n := by
  apply (cancel_mono (image.ι (toTotal K p n))).1
  simp only [Category.assoc, imagePieceHom_ι, imagePieceHom_ι_assoc,
    oppositeTotalMap_comp, homologyMap_comp]

/-- The maps preserve the actual consecutive filtration inclusions. -/
@[reassoc]
theorem imagePieceHom_step (w : K ⟶ L) (p n : ℤ) :
    imageStep L p n ≫ imagePieceHom w p n =
      imagePieceHom w (p + 1) n ≫ imageStep K p n := by
  apply (cancel_mono (image.ι (toTotal K p n))).1
  simp only [Category.assoc, imagePieceHom_ι, imagePieceHom_ι_assoc,
    imageStep_ι, imageStep_ι_assoc]

/-- The same filtration maps descend through the actual cokernel grade. -/
def gradeHom (w : K ⟶ L) (p n : ℤ) : grade L p n ⟶ grade K p n :=
  cokernel.map (imageStep L p n) (imageStep K p n)
    (imagePieceHom w (p + 1) n) (imagePieceHom w p n) (imagePieceHom_step w p n)

/-- The descended map retains the original grade quotient projection. -/
@[reassoc]
theorem gradeHom_π (w : K ⟶ L) (p n : ℤ) :
    cokernel.π (imageStep L p n) ≫ gradeHom w p n =
      imagePieceHom w p n ≫ cokernel.π (imageStep K p n) :=
  cokernel.π_desc _ _ _

/-- The identity lift induces the identity on each original grade. -/
@[simp]
theorem gradeHom_id (p n : ℤ) : gradeHom (𝟙 K) p n = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (imageStep K p n))).1
  simp only [gradeHom_π, imagePieceHom_id, Category.id_comp, Category.comp_id]

/-- The actual grade maps compose with their original bicomplex lifts. -/
@[reassoc]
theorem gradeHom_comp (w : K ⟶ L) (v : L ⟶ M) (p n : ℤ) :
    gradeHom (w ≫ v) p n = gradeHom v p n ≫ gradeHom w p n := by
  apply (cancel_epi (cokernel.π (imageStep M p n))).1
  simp only [Category.assoc, gradeHom_π, gradeHom_π_assoc, imagePieceHom_comp]

section Coefficients

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {E : Type uD} [Category.{vD} E] [Abelian E]
  {P Q : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)}
  {F G : C ⥤ E} [F.Additive] [G.Additive]
  [(F.op.mapBicomplexInt P).HasTotal (.down ℤ)]
  [(G.op.mapBicomplexInt P).HasTotal (.down ℤ)]
  [(F.op.mapBicomplexInt Q).HasTotal (.down ℤ)]
  [(G.op.mapBicomplexInt Q).HasTotal (.down ℤ)]

/-- The native coefficient and complex-lift squares commute on the original filtration. -/
@[reassoc]
theorem imagePieceHom_coefficient (α : F ⟶ G) (w : P ⟶ Q) (p n : ℤ) :
    imagePieceHom (ResolutionProductTailCoefficient.bicomplexMap Q α) p n ≫
        imagePieceHom (G.op.mapBicomplexIntFunctor.map w) p n =
      imagePieceHom (F.op.mapBicomplexIntFunctor.map w) p n ≫
        imagePieceHom (ResolutionProductTailCoefficient.bicomplexMap P α) p n := by
  apply (cancel_mono (image.ι (toTotal (G.op.mapBicomplexInt P) p n))).1
  simp only [Category.assoc, imagePieceHom_ι, imagePieceHom_ι_assoc]
  rw [← homologyMap_comp, ← homologyMap_comp]
  exact congrArg (fun f => image.ι (toTotal (F.op.mapBicomplexInt Q) p n) ≫ homologyMap f n)
    (ResolutionProductTailCoefficient.totalMap_naturality α w)

end Coefficients

end HomologicalComplex₂.ResolutionProductTailCommonBoundary
