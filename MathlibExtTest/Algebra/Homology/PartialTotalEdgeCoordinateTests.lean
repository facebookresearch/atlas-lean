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

public import MathlibExt.Algebra.Homology.PartialTotalEdgeMaps
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Tactic

/-!
# A nonzero integer class through the zero-column edge

Every term of the bicomplex is the integers and both differentials are zero. A degree-zero
vertical homology class of value three determines a second-page class. The actual edge map
sends it to total homology, where the sum of the total components still detects three.
The zero-row inclusion has an explicit retraction, and the page-to-stable map at degree zero
is an isomorphism because its incoming higher-page index range is empty.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

namespace MathlibExtTest.PartialTotalEdgeCoordinate

private abbrev E := ModuleCat.{0} ℤ
private abbrev N : E := ModuleCat.of ℤ ℤ
private abbrev row : ChainComplex E ℕ :=
  ChainComplex.of (fun _ => N) (fun _ => 0) (by intro n; simp)
private abbrev B : HomologicalComplex₂ E (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ChainComplex.of (fun _ => row) (fun _ => 0) (by intro n; simp)
private abbrev T := B.total (ComplexShape.down ℕ)

private theorem row_d_zero (i j : ℕ) : row.d i j = 0 := by
  simp [row, ChainComplex.of.d]

private theorem total_d_zero (i j : ℕ) : T.d i j = 0 := by
  apply HomologicalComplex₂.total.hom_ext
  intro a b hab
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add,
    B.ι_D₁ (ComplexShape.down ℕ) i j a b hab,
    B.ι_D₂ (ComplexShape.down ℕ) i j a b hab]
  simp [HomologicalComplex₂.d₁, HomologicalComplex₂.d₂, ChainComplex.of.d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let u : N ⟶ T.X j :=
    B.ιTotalOrZero (ComplexShape.down ℕ) ((ComplexShape.down ℕ).next a) b j
  let v : N ⟶ T.X j :=
    B.ιTotalOrZero (ComplexShape.down ℕ) a ((ComplexShape.down ℕ).next b) j
  have hu : (0 : N ⟶ N) ≫ u = 0 := zero_comp
  have hv : (ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (a, b)) • ((0 : N ⟶ N) ≫ v) = 0 := by
    rw [zero_comp, smul_zero]
  change ((0 : N ⟶ N) ≫ u).hom x +
    ((ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (a, b)) • ((0 : N ⟶ N) ≫ v)).hom x = 0
  rw [hu, hv]
  rfl

private def projection : T ⟶ row where
  f n := B.totalDesc (c₁₂ := ComplexShape.down ℕ) (i₁₂ := n) (fun _ _ _ => 𝟙 N)
  comm' i j h := by
    rw [row_d_zero, total_d_zero, comp_zero, zero_comp]

private theorem inclusion_projection : B.partialTotalZeroRowToTotal ≫ projection = 𝟙 row := by
  apply HomologicalComplex.hom_ext
  intro q
  change B.ιTotal (ComplexShape.down ℕ) 0 q q (Nat.zero_add q) ≫
    B.totalDesc (c₁₂ := ComplexShape.down ℕ) (i₁₂ := q) (fun _ _ _ => 𝟙 N) = 𝟙 N
  exact B.ι_totalDesc (c₁₂ := ComplexShape.down ℕ) (i₁₂ := q)
    (fun _ _ _ => 𝟙 N) 0 q (Nat.zero_add q)

private def coordinate : row.homology 0 ≅ N :=
  row.homologyIsoSc' 1 0 0 (by simp) (by simp) ≪≫
    (ShortComplex.HomologyData.ofZeros (row.sc' 1 0 0)
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl)
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl)).left.homologyIso

private def coefficient : row.homology 0 := coordinate.inv.hom 3

private theorem coefficient_value : coordinate.hom.hom coefficient = 3 :=
  ModuleCat.hom_inv_apply coordinate 3

private abbrev χ := B.partialTotalFirstPageChoice
private abbrev S₂ := χ.pageTwo.X (0, 0)

private def representative : row.homology 0 ⟶ S₂ :=
  (B.verticalHomologyComplex 0).pOpcycles 0 ≫
    (ChainComplex.isoHomologyι₀ (B.verticalHomologyComplex 0)).inv ≫
      (χ.secondPageVerticalHomologyIso 0 0).inv

private def pageClass : S₂ := representative.hom coefficient

private def detector : T.homology 0 ⟶ N :=
  HomologicalComplex.homologyMap projection 0 ≫ coordinate.hom

private theorem edge_value : detector.hom ((B.partialTotalZeroColumnEdge 0).hom pageClass) =
    3 := by
  have hrepr : representative ≫ B.partialTotalZeroColumnEdge 0 =
      HomologicalComplex.homologyMap B.partialTotalZeroRowToTotal 0 :=
    B.partialTotalZeroColumnEdge_representation 0
  have hproj : HomologicalComplex.homologyMap B.partialTotalZeroRowToTotal 0 ≫
      HomologicalComplex.homologyMap projection 0 = 𝟙 (row.homology 0) := by
    rw [← HomologicalComplex.homologyMap_comp, inclusion_projection,
      HomologicalComplex.homologyMap_id]
  have hdet : representative ≫ B.partialTotalZeroColumnEdge 0 ≫ detector = coordinate.hom := by
    change representative ≫ B.partialTotalZeroColumnEdge 0 ≫
      HomologicalComplex.homologyMap projection 0 ≫ coordinate.hom = coordinate.hom
    calc
      _ = (representative ≫ B.partialTotalZeroColumnEdge 0) ≫
          HomologicalComplex.homologyMap projection 0 ≫ coordinate.hom := by
        simp only [Category.assoc]
      _ = HomologicalComplex.homologyMap B.partialTotalZeroRowToTotal 0 ≫
          HomologicalComplex.homologyMap projection 0 ≫ coordinate.hom := by rw [hrepr]
      _ = (HomologicalComplex.homologyMap B.partialTotalZeroRowToTotal 0 ≫
          HomologicalComplex.homologyMap projection 0) ≫ coordinate.hom := by
        simp only [Category.assoc]
      _ = coordinate.hom := by rw [hproj, Category.id_comp]
  have hv := congrArg (fun f : row.homology 0 ⟶ N => f.hom coefficient) hdet
  change detector.hom ((B.partialTotalZeroColumnEdge 0).hom pageClass) =
    coordinate.hom.hom coefficient at hv
  exact hv.trans coefficient_value

example : B.partialTotalZeroRowToTotal ≫ projection = 𝟙 row := inclusion_projection

example : detector.hom ((B.partialTotalZeroColumnEdge 0).hom pageClass) = 3 := edge_value

example : pageClass ≠ 0 := by
  intro hzero
  let f : S₂ →ₗ[ℤ] ℤ := detector.hom.comp (B.partialTotalZeroColumnEdge 0).hom
  have hv : f pageClass = 3 := edge_value
  have hz : f pageClass = 0 := (congrArg f hzero).trans f.map_zero
  have h : (3 : ℤ) = 0 := hv.symm.trans hz
  norm_num at h

example : (B.partialTotalZeroColumnEdge 0).hom pageClass ≠ 0 := by
  intro hzero
  have hz : detector.hom ((B.partialTotalZeroColumnEdge 0).hom pageClass) = 0 :=
    (congrArg detector.hom hzero).trans detector.hom.map_zero
  have h : (3 : ℤ) = 0 := edge_value.symm.trans hz
  norm_num at h

example : IsIso (B.partialTotalZeroColumnPageToStable 0) := by
  apply isIso_partialTotalZeroColumnPageToStable_of_isZero_incoming B 0
  intro r s hr hrs
  have hfalse : False := by omega
  exact hfalse.elim

example : detector.hom ((B.partialTotalZeroColumnEdge 0).hom (0 : S₂)) = 0 := by
  rw [map_zero, map_zero]

end MathlibExtTest.PartialTotalEdgeCoordinate
