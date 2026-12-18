/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyPresentation
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Original complex maps on actual cycle/boundary presentations

Native cycle maps give the actual middle-vector map. The original first square
then proves boundary containment before constructing the native quotient map.
Native left-homology map data proves the presentation square with homology.
The resulting concrete presentation functor reuses native homology and quotient
maps; it introduces no second source-kernel or coefficient-action factory.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y : C} (r : Retract X Y)
  {S T U : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (m : ℕ)

/-- **An original complex map induces the actual native cycle-module map.**
For ring `A`, original `b:S→T`, source `r`, and degree `m`, the map
\(Z_r^m(S)\to Z_r^m(T)\) is the native cycle map in the actual module coordinates.

Source: native cycle mapping and the original module cycle charts.
-/
def coefficientCycleMap : ModuleCat.of A (coefficientCycles r S m) ⟶
    ModuleCat.of A (coefficientCycles r T m) :=
  (S.map (coefficientFunctor r m)).moduleCatCyclesIso.inv ≫
    ShortComplex.cyclesMap ((coefficientFunctor r m).mapShortComplex.map b) ≫
    (T.map (coefficientFunctor r m)).moduleCatCyclesIso.hom

/-- **The actual cycle map retains the original middle-component inclusion square.**
For original `b,r,m`, \(\iota_T Z(b)=Q_r^m(b.\tau_2)\iota_S\).

Source: the native cycle-map inclusion and actual module cycle charts.
-/
theorem coefficientCycleMap_inclusion :
    coefficientCycleMap r b m ≫ ModuleCat.ofHom (coefficientCycles r T m).subtype =
      ModuleCat.ofHom (coefficientCycles r S m).subtype ≫ coefficientMap r b.τ₂ m := by
  calc
    _ = (S.map (coefficientFunctor r m)).moduleCatCyclesIso.inv ≫
        (ShortComplex.cyclesMap ((coefficientFunctor r m).mapShortComplex.map b) ≫
          (T.map (coefficientFunctor r m)).iCycles) := by
      simp only [coefficientCycleMap, Category.assoc, ShortComplex.moduleCatCyclesIso_hom_i]
    _ = (S.map (coefficientFunctor r m)).moduleCatCyclesIso.inv ≫
        ((S.map (coefficientFunctor r m)).iCycles ≫ coefficientMap r b.τ₂ m) := by
      rw [ShortComplex.cyclesMap_i]
    _ = _ := by rw [← Category.assoc, ShortComplex.moduleCatCyclesIso_inv_iCycles]

/-- **The actual cycle-module map applies the original middle coefficient map.**
For original `b,r,m` and `z:Z_r^m(S)`, its underlying middle vector is
\(Q_r^m(b.\tau_2)(z)\).

Source: the actual cycle inclusion equation.
-/
theorem coefficientCycleMap_apply_val (z : coefficientCycles r S m) :
    ((coefficientCycleMap r b m).hom z).val = (coefficientMap r b.τ₂ m).hom z.val :=
  congrArg (fun f : ModuleCat.of A (coefficientCycles r S m) ⟶
    coefficientObject r T.X₂ m => f.hom z) (coefficientCycleMap_inclusion r b m)

/-- **The original first square transports the actual boundary corestriction.**
For original `b,r,m`, \(Z(b)Q(S.f)=Q(T.f)Q(b.\tau_1)\), with both first maps
corestricted to their actual native cycle modules.

Source: the original first complex-map square and actual cycle-map inclusion.
-/
theorem coefficientCycleMap_toCycles :
    ModuleCat.ofHom (coefficientToCycles r S m) ≫ coefficientCycleMap r b m =
      coefficientMap r b.τ₁ m ≫ ModuleCat.ofHom (coefficientToCycles r T m) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ((coefficientCycleMap r b m).hom (coefficientToCycles r S m x)).val = _
  rw [coefficientCycleMap_apply_val]
  exact congrArg (fun f : coefficientObject r S.X₁ m ⟶ coefficientObject r T.X₂ m =>
    f.hom x) ((coefficientFunctor r m).mapShortComplex.map b).comm₁₂.symm

/-- **An original complex map preserves the actual boundary submodule.**
For original `b,r,m` and `z∈B_r^m(S)`, the actual vector `Z(b)(z)` belongs to
\(B_r^m(T)\), by the original first-map lift rather than assumed restricted exactness.

Source: the proved actual first-map corestriction square.
-/
theorem coefficientCycleMap_boundaries (z : coefficientCycles r S m)
    (hz : z ∈ coefficientBoundaries r S m) :
    (coefficientCycleMap r b m).hom z ∈ coefficientBoundaries r T m := by
  obtain ⟨x, rfl⟩ := hz
  refine ⟨(coefficientMap r b.τ₁ m).hom x, ?_⟩
  exact (congrArg (fun f : coefficientObject r S.X₁ m ⟶
    ModuleCat.of A (coefficientCycles r T m) => f.hom x)
    (coefficientCycleMap_toCycles r b m)).symm

/-- **The actual original complex map descends to the native cycle/boundary quotient.**
For original `b,r,m`, the map \(Z_r^m(S)/B_r^m(S)\to Z_r^m(T)/B_r^m(T)\)
is native `Submodule.mapQ` on the actual cycle map and proved boundary containment.

Source: original cycle map, actual boundary lifting, and native quotient mapping.
-/
def coefficientPresentationMap :
    coefficientPresentationModule r S m ⟶ coefficientPresentationModule r T m :=
  ModuleCat.ofHom ((coefficientBoundaries r S m).mapQ (coefficientBoundaries r T m)
    (coefficientCycleMap r b m).hom (fun z hz => coefficientCycleMap_boundaries r b m z hz))

/-- **The actual presentation map retains the original quotient representative square.**
For original `b,r,m`, \(P(b)[z]=[Z(b)(z)]\).

Source: the native actual cycle/boundary quotient-map projection equation.
-/
theorem coefficientPresentationMap_projection :
    ModuleCat.ofHom (coefficientBoundaries r S m).mkQ ≫ coefficientPresentationMap r b m =
      coefficientCycleMap r b m ≫ ModuleCat.ofHom (coefficientBoundaries r T m).mkQ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

/-- **The actual presentation maps commute with native coefficient homology.**
For original `b,r,m`, \(e_T H(Q(b))=P(b)e_S\), where `e` is the earned native
cycle/boundary presentation chart. Both sides retain the original two complex squares.

Source: native left-homology map data built from the actual cycle and quotient maps.
-/
theorem coefficientHomologyPresentation_naturality :
    (coefficientHomologyFunctor r m).map b ≫ (coefficientHomologyPresentationIso r T m).hom =
      (coefficientHomologyPresentationIso r S m).hom ≫ coefficientPresentationMap r b m := by
  let γ : ShortComplex.LeftHomologyMapData
      ((coefficientFunctor r m).mapShortComplex.map b)
      (S.map (coefficientFunctor r m)).moduleCatLeftHomologyData
      (T.map (coefficientFunctor r m)).moduleCatLeftHomologyData :=
    { φK := coefficientCycleMap r b m
      φH := coefficientPresentationMap r b m
      commi := coefficientCycleMap_inclusion r b m
      commf' := coefficientCycleMap_toCycles r b m
      commπ := coefficientPresentationMap_projection r b m }
  exact γ.homologyMap_comm

/-- **The actual cycle-class maps are natural for original coefficient complex maps.**
For original `b,r,m`, \(H(Q(b))[z]=[Z(b)(z)]\) in native homology.

Source: the earned presentation square and actual quotient-class projection.
-/
theorem coefficientCycleClass_naturality :
    coefficientCycleClass r S m ≫ (coefficientHomologyFunctor r m).map b =
      coefficientCycleMap r b m ≫ coefficientCycleClass r T m := by
  apply (cancel_mono (coefficientHomologyPresentationIso r T m).hom).1
  calc
    _ = coefficientCycleClass r S m ≫
        ((coefficientHomologyPresentationIso r S m).hom ≫ coefficientPresentationMap r b m) := by
      rw [Category.assoc, coefficientHomologyPresentation_naturality]
    _ = ModuleCat.ofHom (coefficientBoundaries r S m).mkQ ≫
        coefficientPresentationMap r b m := by
      rw [← Category.assoc, coefficientCycleClass_projection]
    _ = coefficientCycleMap r b m ≫
        ModuleCat.ofHom (coefficientBoundaries r T m).mkQ :=
      coefficientPresentationMap_projection r b m
    _ = coefficientCycleMap r b m ≫
        (coefficientCycleClass r T m ≫ (coefficientHomologyPresentationIso r T m).hom) := by
      rw [coefficientCycleClass_projection]
    _ = _ := (Category.assoc _ _ _).symm

/-- **The native actual cycle/boundary presentations form a module-valued functor.**
For ring `A`, source `r`, and degree `m`, objects are the actual presentations
\(Z_r^m(S)/B_r^m(S)\) and maps are the proved native quotient maps of original complexes.

Source: actual presentation maps and their earned comparison with native homology.
-/
def coefficientPresentationFunctor :
    ShortComplex (CoefficientObstructionDiagram C A) ⥤ ModuleCat.{w} A where
  obj S := coefficientPresentationModule r S m
  map b := coefficientPresentationMap r b m
  map_id S := by
    apply (cancel_epi (coefficientHomologyPresentationIso r S m).hom).1
    have h := (coefficientHomologyPresentation_naturality r (𝟙 S) m).symm
    simpa only [Functor.map_id, Category.id_comp, Category.comp_id] using h
  map_comp {S T U} b c := by
    apply (cancel_epi (coefficientHomologyPresentationIso r S m).hom).1
    calc
      _ = (coefficientHomologyFunctor r m).map (b ≫ c) ≫
          (coefficientHomologyPresentationIso r U m).hom :=
        (coefficientHomologyPresentation_naturality r (b ≫ c) m).symm
      _ = (coefficientHomologyFunctor r m).map b ≫
          ((coefficientHomologyFunctor r m).map c ≫
            (coefficientHomologyPresentationIso r U m).hom) := by
        rw [Functor.map_comp, Category.assoc]
      _ = (coefficientHomologyFunctor r m).map b ≫
          ((coefficientHomologyPresentationIso r T m).hom ≫ coefficientPresentationMap r c m) := by
        rw [coefficientHomologyPresentation_naturality]
      _ = ((coefficientHomologyPresentationIso r S m).hom ≫
          coefficientPresentationMap r b m) ≫ coefficientPresentationMap r c m := by
        rw [← Category.assoc, coefficientHomologyPresentation_naturality]
      _ = _ := Category.assoc _ _ _

/-- **The actual cycle/boundary presentation is naturally the native coefficient homology.**
For original `r,m`, \(H(Q_r^m(-))\cong P_r^m(-)\) with the actual native module charts.

Source: the earned original-complex presentation naturality, not an input comparison factory.
-/
def coefficientHomologyPresentationNatIso :
    coefficientHomologyFunctor r m ≅ coefficientPresentationFunctor (A := A) r m :=
  NatIso.ofComponents (fun S => coefficientHomologyPresentationIso r S m)
    (fun b => coefficientHomologyPresentation_naturality r b m)

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
