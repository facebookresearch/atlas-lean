/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveLinearComparison
public import MathlibExt.CategoryTheory.Abelian.Ext.ResolutionModelNaturality

/-!
# Source naturality of the existing specified-resolution linear Yoneda comparison

An actual compatible projective-resolution map gives the original
degreewise precomposition map on the native linear Yoneda complexes.
Its actual homology map intertwines the existing linear Yoneda homology
Ext isomorphisms with intrinsic Ext pullback in every degree.

The kernel, homology data and Ext comparison are the existing native/Main
objects. Only their missing source-comparison map and laws are supplied;
no Ext, resolution or equivalence factory is recreated.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite

namespace CategoryTheory.ProjectiveResolution

universe r u v

variable (R : Type r) [CommRing R]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear R C] [HasExt.{v} C]
  {X X' : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution X')
  {f : X ⟶ X'} (φ : Hom P Q f) (Y : C)

/-- The actual degreewise source map of the original linear Yoneda complexes. -/
def linearYonedaSourceMap : Q.linearYonedaComplex R Y ⟶ P.linearYonedaComplex R Y where
  f n := ModuleCat.ofHom (R := R)
    (X := (Q.complex.X n ⟶ Y)) (Y := (P.complex.X n ⟶ Y))
    { toFun := fun k => φ.hom.f n ≫ k
      map_add' := by
        intro k k'
        exact Preadditive.comp_add (P.complex.X n) (Q.complex.X n) Y (φ.hom.f n) k k'
      map_smul' := by
        intro c k
        change φ.hom.f n ≫ (c • k) = c • (φ.hom.f n ≫ k)
        exact Linear.comp_smul (P.complex.X n) (Q.complex.X n) Y (φ.hom.f n) c k }
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro k
    let k' : Q.complex.X i ⟶ Y := k
    change P.complex.d j i ≫ (φ.hom.f i ≫ k') =
      φ.hom.f j ≫ (Q.complex.d j i ≫ k')
    exact (φ.hom.comm_assoc j i k').symm

/-- The native source complex map uses exactly the original degree component of the lift. -/
@[simp]
theorem linearYonedaSourceMap_f_apply (n : ℕ) (k : Q.complex.X n ⟶ Y) :
    ((linearYonedaSourceMap R P Q φ Y).f n).hom k = φ.hom.f n ≫ k := rfl

/-- The actual source complex map restricts to the original native kernel of the differential. -/
def linearYonedaSourceCyclesMap (n : ℕ) :
    ModuleCat.of R (((Q.linearYonedaComplex R Y).sc n).g.hom).ker ⟶
      ModuleCat.of R (((P.linearYonedaComplex R Y).sc n).g.hom).ker :=
  ModuleCat.ofHom
    ((((linearYonedaSourceMap R P Q φ Y).f n).hom.comp
      (((Q.linearYonedaComplex R Y).sc n).g.hom).ker.subtype).codRestrict
        (((P.linearYonedaComplex R Y).sc n).g.hom).ker (fun k => by
          let k' : Q.complex.X n ⟶ Y := k.val
          have hk : Q.complex.d ((ComplexShape.up ℕ).next n) n ≫ k' = 0 := k.property
          change P.complex.d ((ComplexShape.up ℕ).next n) n ≫ (φ.hom.f n ≫ k') = 0
          calc
            _ = φ.hom.f ((ComplexShape.up ℕ).next n) ≫
                (Q.complex.d ((ComplexShape.up ℕ).next n) n ≫ k') :=
              (φ.hom.comm_assoc ((ComplexShape.up ℕ).next n) n k').symm
            _ = 0 := by rw [hk, Limits.comp_zero]))

/-- The actual kernel map retains the original lifted coefficient arrow. -/
@[simp]
theorem linearYonedaSourceCyclesMap_apply (n : ℕ)
    (k : (((Q.linearYonedaComplex R Y).sc n).g.hom).ker) :
    ((linearYonedaSourceCyclesMap R P Q φ Y n).hom k).val = φ.hom.f n ≫ k.val := rfl

/-- Source naturality uses the existing native linear Yoneda homology data. -/
def linearYonedaSourceHomologyMapData (n : ℕ) :
    ShortComplex.LeftHomologyMapData
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R) (.up ℕ) n).map
        (linearYonedaSourceMap R P Q φ Y))
      (Q.linearYonedaHomologyDataExt R Y n) (P.linearYonedaHomologyDataExt R Y n) where
  φK := linearYonedaSourceCyclesMap R P Q φ Y n
  φH := ((Abelian.linearExtFunctor R C n).map f.op).app Y
  commi := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro k
    let k' : (((Q.linearYonedaComplex R Y).sc n).g.hom).ker := k
    change φ.hom.f n ≫ (k'.val : Q.complex.X n ⟶ Y) =
      φ.hom.f n ≫ (k'.val : Q.complex.X n ⟶ Y)
    rfl
  commf' := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro k
    let k' : Q.complex.X ((ComplexShape.up ℕ).prev n) ⟶ Y := k
    apply Subtype.ext
    change φ.hom.f n ≫ (Q.complex.d n ((ComplexShape.up ℕ).prev n) ≫ k') =
      P.complex.d n ((ComplexShape.up ℕ).prev n) ≫
        (φ.hom.f ((ComplexShape.up ℕ).prev n) ≫ k')
    exact φ.hom.comm_assoc n ((ComplexShape.up ℕ).prev n) k'
  commπ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro k
    let k' : (((Q.linearYonedaComplex R Y).sc n).g.hom).ker := k
    let c : Q.complex.X n ⟶ Y := k'.val
    have hc : Q.complex.d (n + 1) n ≫ c = 0 :=
      Q.linearYonedaCocycle_closed R Y n k'
    have hp : P.complex.d (n + 1) n ≫ (φ.hom.f n ≫ c) = 0 := by
      calc
        _ = φ.hom.f (n + 1) ≫ (Q.complex.d (n + 1) n ≫ c) :=
          (φ.hom.comm_assoc (n + 1) n c).symm
        _ = 0 := by rw [hc, Limits.comp_zero]
    change (Ext.mk₀ f).comp (Q.extMk c (n + 1) rfl hc) (zero_add n) =
      P.extMk (φ.hom.f n ≫ c) (n + 1) rfl hp
    exact mk₀_comp_extMk c (n + 1) rfl hc φ

/-- The actual specified-source homology map intertwines the original native Ext comparisons. -/
@[reassoc]
theorem linearYonedaHomologyIsoExt_source (n : ℕ) :
    HomologicalComplex.homologyMap (linearYonedaSourceMap R P Q φ Y) n ≫
        (P.linearYonedaHomologyIsoExt R Y n).hom =
      (Q.linearYonedaHomologyIsoExt R Y n).hom ≫
        ((Abelian.linearExtFunctor R C n).map f.op).app Y :=
  (linearYonedaSourceHomologyMapData R P Q φ Y n).homologyMap_comm

end CategoryTheory.ProjectiveResolution
