/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplexHomotopyFunctor

/-!
# Natural transformations on native Hom cochains

The naturality of a transformation between additive functors gives a
mixed source and target cochain square in every integer degree. Applying
the native Hom differential gives the same square on differentials.
Native homotopies and their endpoint differences are actual instances.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v u' v'

open CategoryTheory

namespace CochainComplex.HomComplex.Cochain

variable {V : Type u} [Category.{v} V] [Preadditive V]
  {W : Type u'} [Category.{v'} W] [Preadditive W]
  {C A : CochainComplex V ℤ} {n : ℤ}
  {F G : V ⥤ W} [F.Additive] [G.Additive]

/-- A natural transformation gives the actual mixed cochain square in every degree. -/
theorem map_natTrans (γ : F ⟶ G) (h : Cochain C A n) :
    (h.map F).comp (ofHom ((γ.mapHomologicalComplex (ComplexShape.up ℤ)).app A))
        (add_zero n) =
      (ofHom ((γ.mapHomologicalComplex (ComplexShape.up ℤ)).app C)).comp
        (h.map G) (zero_add n) := by
  apply Cochain.ext
  intro p q hpq
  simp only [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v, Cochain.map_v]
  change F.map (h.v p q hpq) ≫ γ.app (A.X q) =
    γ.app (C.X p) ≫ G.map (h.v p q hpq)
  exact γ.naturality (h.v p q hpq)

/-- The native differential retains the same mixed natural-transformation square. -/
theorem δ_map_natTrans (γ : F ⟶ G) (h : Cochain C A n) (m : ℤ) :
    HomComplex.δ n m
      ((h.map F).comp (ofHom ((γ.mapHomologicalComplex (ComplexShape.up ℤ)).app A))
        (add_zero n)) =
      (ofHom ((γ.mapHomologicalComplex (ComplexShape.up ℤ)).app C)).comp
        (HomComplex.δ n m (h.map G)) (zero_add m) := by
  simp only [HomComplex.δ_comp_ofHom, HomComplex.δ_map]
  exact map_natTrans γ (HomComplex.δ n m h)

/-- Native mapped homotopy cochains form the same actual mixed square. -/
theorem ofHomotopy_map_natTrans (γ : F ⟶ G) {f g : C ⟶ A} (h : Homotopy f g) :
    (ofHomotopy (F.mapHomotopy h)).comp
        (ofHom ((γ.mapHomologicalComplex (ComplexShape.up ℤ)).app A)) (add_zero (-1)) =
      (ofHom ((γ.mapHomologicalComplex (ComplexShape.up ℤ)).app C)).comp
        (ofHomotopy (G.mapHomotopy h)) (zero_add (-1)) := by
  simpa only [ofHomotopy_mapHomotopy] using map_natTrans γ (ofHomotopy h)

/-- The differential of the actual mixed homotopy cochain reads its mapped endpoints. -/
theorem δ_ofHomotopy_map_natTrans (γ : F ⟶ G) {f g : C ⟶ A} (h : Homotopy f g) :
    HomComplex.δ (-1) 0
      ((ofHomotopy (F.mapHomotopy h)).comp
        (ofHom ((γ.mapHomologicalComplex (ComplexShape.up ℤ)).app A)) (add_zero (-1))) =
      (ofHom ((γ.mapHomologicalComplex (ComplexShape.up ℤ)).app C)).comp
        (ofHom ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f) -
          ofHom ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map g)) (zero_add 0) := by
  have hs := congrArg (HomComplex.δ (-1) 0) (ofHomotopy_map_natTrans γ h)
  simpa only [HomComplex.δ_ofHom_comp, HomComplex.δ_ofHomotopy] using hs

/-- A natural isomorphism cancels the mixed source factor on the original mapped cochain. -/
theorem map_natIso (γ : F ≅ G) (h : Cochain C A n) :
    ((ofHom (((γ.mapHomologicalComplex (ComplexShape.up ℤ)).app C).inv)).comp
      (h.map F) (zero_add n)).comp
        (ofHom (((γ.mapHomologicalComplex (ComplexShape.up ℤ)).app A).hom)) (add_zero n) =
      h.map G := by
  apply Cochain.ext
  intro p q hpq
  simp only [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v, Cochain.map_v]
  change (γ.inv.app (C.X p) ≫ F.map (h.v p q hpq)) ≫ γ.hom.app (A.X q) =
    G.map (h.v p q hpq)
  rw [Category.assoc, γ.hom.naturality, ← Category.assoc,
    (γ.app (C.X p)).inv_hom_id, Category.id_comp]

end CochainComplex.HomComplex.Cochain
