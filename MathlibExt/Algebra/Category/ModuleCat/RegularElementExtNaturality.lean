/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExt
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Whiskering

/-!
# Coefficient-natural Ext from principal right quotients

For an arbitrary ring `R` and a left-regular element `a`, the additive cokernel of right
multiplication by `a` on a right module varies functorially with the coefficient. Its
comparison with `Ext¹_right-R(R/aR, -)` is a natural isomorphism. This uses the general
projective-presentation comparison and ordinary Hom evaluation at one.

The two regular modules in the presentation also give projective dimension at most one.
Higher Ext groups therefore vanish by the native projective-dimension API. No centrality,
coefficient flatness or coefficient injectivity is required. The coefficient carrier
height is `max(u,v)` for an arbitrary ring universe `u` and independent lift height `v`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace ModuleCat.RegularElement

universe u v w

variable (R : Type u) [Ring R]

/-- Additive cokernels of the right coefficient action form a coefficient functor.

For a ring `R`, an element `a` and independently sized right coefficient modules, the map
associated to `g : M ⟶ N` is induced by `g` on representatives in `M/(M*a)`.
-/
def coefficientRightCokernelFunctor (a : R) :
    ModuleCat.{w} Rᵐᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj := coefficientRightCokernel R a
  map := coefficientRightCokernelMap R a
  map_id M := by
    apply (cancel_epi (cokernel.π
      (AddCommGrpCat.ofHom (coefficientRightAction R a M)))).mp
    rw [coefficientRightCokernelMap_π, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
  map_comp {X Y Z} g h := by
    apply (cancel_epi (cokernel.π
      (AddCommGrpCat.ofHom (coefficientRightAction R a X)))).mp
    rw [coefficientRightCokernelMap_π, CategoryTheory.Functor.map_comp, Category.assoc,
      ← coefficientRightCokernelMap_π, ← Category.assoc,
      ← coefficientRightCokernelMap_π, Category.assoc]

section CommonCarrier

variable {M N : ModuleCat.{max u v} Rᵐᵒᵖ}

/-- The degree-zero regular Ext comparison commutes with coefficient maps.

For right `R`-modules `M,N` at height `max(u,v)`, evaluation at one intertwines the native
degree-zero Ext map of `g : M ⟶ N` with the underlying additive coefficient map.
-/
theorem regularExtZeroIso_naturality (g : M ⟶ N) :
    (extFunctorObj (rightRegular.{u, v} R) 0).map g ≫ (regularExtZeroIso R N).hom =
      (regularExtZeroIso R M).hom ≫
        (forget₂ (ModuleCat.{max u v} Rᵐᵒᵖ) AddCommGrpCat.{max u v}).map g := by
  apply AddCommGrpCat.ext
  intro e
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective (rightRegular.{u, v} R) M).2 e
  change (regularExtZeroIso R N).hom.hom
      ((Ext.mk₀ f).comp (Ext.mk₀ g) (add_zero 0)) =
    g.hom ((regularExtZeroIso R M).hom.hom (Ext.mk₀ f))
  rw [Ext.mk₀_comp_mk₀]
  have hN := regularExtZeroIso_mk₀ R N (f ≫ g)
  have hM := regularExtZeroIso_mk₀ R M f
  exact hN.trans (congrArg g.hom hM.symm)

/-- The regular quotient Ext comparison is covariantly natural in coefficients.

For a left-regular `a`, any right-linear coefficient map `g : M ⟶ N` intertwines
`Ext¹(R/aR,g)` and the additive cokernel map induced by `g`. Both regular objects in the
presentation are projective; no hypothesis on the coefficient modules is added.
-/
theorem quotientExtOneIso_naturality (a : R) (ha : IsLeftRegular a) (g : M ⟶ N) :
    (extFunctorObj (quotient.{u, v} R a) 1).map g ≫ (quotientExtOneIso R N a ha).hom =
      (quotientExtOneIso R M a ha).hom ≫ coefficientRightCokernelMap R a g := by
  letI : Projective (sequence.{u, v} R a).X₂ :=
    (projectiveResolution.{u, v} R a ha).projective 0
  let S := sequence.{u, v} R a
  let hS := sequence_shortExact.{u, v} R a ha
  let TM := hS.extPresentationSequence M
  let TN := hS.extPresentationSequence N
  let CM := hS.extPresentationCokernelIso M
  let CN := hS.extPresentationCokernelIso N
  let EM := regularExtZeroIso R M
  let EN := regularExtZeroIso R N
  let KM := cokernel.mapIso TM.f
    (AddCommGrpCat.ofHom (coefficientRightAction R a M)) EM EM
    (regularExtZeroIso_leftMultiplication R M a ha)
  let KN := cokernel.mapIso TN.f
    (AddCommGrpCat.ofHom (coefficientRightAction R a N)) EN EN
    (regularExtZeroIso_leftMultiplication R N a ha)
  let P := hS.extPresentationMap hS (𝟙 S) g
  let CB := hS.extPresentationCokernelMap hS (𝟙 S) g
  let G := forget₂ (ModuleCat.{max u v} Rᵐᵒᵖ) AddCommGrpCat.{max u v}
  have hτ₂ : P.τ₂ = (extFunctorObj (rightRegular.{u, v} R) 0).map g := by
    apply AddCommGrpCat.ext
    intro e
    change ((Ext.mk₀ (𝟙 (rightRegular.{u, v} R))).comp e (zero_add 0)).comp
      (Ext.mk₀ g) (add_zero 0) = e.comp (Ext.mk₀ g) (add_zero 0)
    exact congrArg
      (fun α : Ext (rightRegular.{u, v} R) M 0 => α.comp (Ext.mk₀ g) (add_zero 0))
      e.mk₀_id_comp
  have hτ₃ : P.τ₃ = (extFunctorObj (quotient.{u, v} R a) 1).map g := by
    apply AddCommGrpCat.ext
    intro e
    change ((Ext.mk₀ (𝟙 (quotient.{u, v} R a))).comp e (zero_add 1)).comp
      (Ext.mk₀ g) (add_zero 1) = e.comp (Ext.mk₀ g) (add_zero 1)
    exact congrArg
      (fun α : Ext (quotient.{u, v} R a) M 1 => α.comp (Ext.mk₀ g) (add_zero 1))
      e.mk₀_id_comp
  have hC : CB ≫ CN.hom = CM.hom ≫ (extFunctorObj (quotient.{u, v} R a) 1).map g := by
    have h := hS.extPresentationCokernelIso_naturality hS (𝟙 S) g
    change CB ≫ CN.hom = CM.hom ≫ P.τ₃ at h
    rw [hτ₃] at h
    exact h
  have hCB : cokernel.π TM.f ≫ CB = P.τ₂ ≫ cokernel.π TN.f := by
    dsimp only [CB, ShortComplex.ShortExact.extPresentationCokernelMap, cokernel.map]
    exact cokernel.π_desc _ _ _
  have hKM : cokernel.π TM.f ≫ KM.hom =
      EM.hom ≫ cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)) := by
    dsimp only [KM, cokernel.mapIso, cokernel.map]
    exact cokernel.π_desc _ _ _
  have hKN : cokernel.π TN.f ≫ KN.hom =
      EN.hom ≫ cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a N)) := by
    dsimp only [KN, cokernel.mapIso, cokernel.map]
    exact cokernel.π_desc _ _ _
  have hE : P.τ₂ ≫ EN.hom = EM.hom ≫ G.map g := by
    rw [hτ₂]
    exact regularExtZeroIso_naturality R g
  have hK : CB ≫ KN.hom = KM.hom ≫ coefficientRightCokernelMap R a g := by
    apply (cancel_epi (cokernel.π TM.f)).mp
    calc
      cokernel.π TM.f ≫ (CB ≫ KN.hom) = (cokernel.π TM.f ≫ CB) ≫ KN.hom :=
        (Category.assoc _ _ _).symm
      _ = (P.τ₂ ≫ cokernel.π TN.f) ≫ KN.hom := congrArg (fun k => k ≫ KN.hom) hCB
      _ = P.τ₂ ≫ (cokernel.π TN.f ≫ KN.hom) := Category.assoc _ _ _
      _ = P.τ₂ ≫ (EN.hom ≫
          cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a N))) :=
        congrArg (fun k => P.τ₂ ≫ k) hKN
      _ = (P.τ₂ ≫ EN.hom) ≫
          cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a N)) :=
        (Category.assoc _ _ _).symm
      _ = (EM.hom ≫ G.map g) ≫
          cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a N)) :=
        congrArg (fun k : TM.X₂ ⟶ G.obj N => k ≫
          cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a N))) hE
      _ = EM.hom ≫ (G.map g ≫
          cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a N))) :=
        Category.assoc _ _ _
      _ = EM.hom ≫
          (cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)) ≫
            coefficientRightCokernelMap R a g) :=
        congrArg (fun k => EM.hom ≫ k) (coefficientRightCokernelMap_π R a g).symm
      _ = (EM.hom ≫ cokernel.π
          (AddCommGrpCat.ofHom (coefficientRightAction R a M))) ≫
            coefficientRightCokernelMap R a g := (Category.assoc _ _ _).symm
      _ = (cokernel.π TM.f ≫ KM.hom) ≫ coefficientRightCokernelMap R a g :=
        congrArg (fun k => k ≫ coefficientRightCokernelMap R a g) hKM.symm
      _ = cokernel.π TM.f ≫ (KM.hom ≫ coefficientRightCokernelMap R a g) :=
        Category.assoc _ _ _
  change (extFunctorObj (quotient.{u, v} R a) 1).map g ≫ (CN.inv ≫ KN.hom) =
    (CM.inv ≫ KM.hom) ≫ coefficientRightCokernelMap R a g
  apply (cancel_epi CM.hom).mp
  calc
    CM.hom ≫ ((extFunctorObj (quotient.{u, v} R a) 1).map g ≫ (CN.inv ≫ KN.hom)) =
        (CM.hom ≫ (extFunctorObj (quotient.{u, v} R a) 1).map g) ≫ (CN.inv ≫ KN.hom) :=
      (Category.assoc _ _ _).symm
    _ = (CB ≫ CN.hom) ≫ (CN.inv ≫ KN.hom) :=
      congrArg (fun k => k ≫ (CN.inv ≫ KN.hom)) hC.symm
    _ = CB ≫ KN.hom := by simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = KM.hom ≫ coefficientRightCokernelMap R a g := hK
    _ = CM.hom ≫ ((CM.inv ≫ KM.hom) ≫ coefficientRightCokernelMap R a g) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]

end CommonCarrier

/-- The regular quotient comparison is a natural isomorphism of coefficient functors.

For a left-regular `a` in an arbitrary ring, `Ext¹_right-R(R/aR, -)` on right coefficients at
height `max(u,v)` is naturally the additive cokernel functor of right multiplication by `a`.
-/
def quotientExtOneFunctorIso (a : R) (ha : IsLeftRegular a) :
    extFunctorObj (quotient.{u, v} R a) 1 ≅ coefficientRightCokernelFunctor.{u, max u v} R a :=
  NatIso.ofComponents (fun M => quotientExtOneIso R M a ha)
    (fun g => quotientExtOneIso_naturality R a ha g)

/-- A left-regular principal right quotient has projective dimension at most one.

The given presentation has two free lifted regular right modules. Apply the native short
exact projective-dimension comparison; no coefficient assumptions occur in this bound.
-/
theorem quotient_hasProjectiveDimensionLE_one (a : R) (ha : IsLeftRegular a) :
    HasProjectiveDimensionLE (quotient.{u, v} R a) 1 := by
  letI : Projective (sequence.{u, v} R a).X₁ :=
    (projectiveResolution.{u, v} R a ha).projective 1
  letI : Projective (sequence.{u, v} R a).X₂ :=
    (projectiveResolution.{u, v} R a ha).projective 0
  exact ((sequence_shortExact.{u, v} R a ha).hasProjectiveDimensionLT_X₃_iff 0
    inferInstance).mpr inferInstance

/-- Coefficient lifting preserves the natural Ext/cokernel comparison.

For a ring in universe `u` and right coefficient modules in universe `w`, choose any
additional height `v`. Lift coefficients to `max(u,w,v)` and use the principal right
quotient in that same world. The comparison remains natural for all coefficient maps.
-/
def quotientExtOneFunctorIsoAt (a : R) (ha : IsLeftRegular a) :
    ModuleCat.uliftFunctor.{max u w v, w} Rᵐᵒᵖ ⋙
        extFunctorObj (quotient.{u, max w v} R a) 1 ≅
      ModuleCat.uliftFunctor.{max u w v, w} Rᵐᵒᵖ ⋙
        coefficientRightCokernelFunctor.{u, max u w v} R a :=
  CategoryTheory.Functor.isoWhiskerLeft (ModuleCat.uliftFunctor.{max u w v, w} Rᵐᵒᵖ)
    (quotientExtOneFunctorIso.{u, max w v} R a ha)

end ModuleCat.RegularElement
