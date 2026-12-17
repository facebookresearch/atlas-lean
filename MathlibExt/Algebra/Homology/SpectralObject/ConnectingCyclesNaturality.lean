/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObjectMap
public import Mathlib.Algebra.Homology.SpectralObject.Page

/-!
# Naturality of connecting-map cycles and spectral homology projections

A spectral-object morphism gives the native kernel map on the cycles
of its connecting map. The existing short-complex homology map then
commutes with the original projection to the spectral \(E\) object.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

universe u v w t

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} [Category.{t} I] {Y Z : SpectralObject C I}

/-- **Connecting-cycle coefficient map.** The original connecting-map
square of a spectral-object morphism induces the native kernel map
\(Z_Y^n(f,g)\to Z_Z^n(f,g)\).

Source: derived here. -/
def Hom.connectingCyclesMap (φ : Y ⟶ Z) {i j k : I}
    (f : i ⟶ j) (g : j ⟶ k) (n : ℤ) : Y.cycles f g n ⟶ Z.cycles f g n :=
  kernel.map (Y.δ f g n (n + 1)) (Z.δ f g n (n + 1))
    ((φ.hom n).app (mk₁ g)) ((φ.hom (n + 1)).app (mk₁ f))
    (φ.comm n (n + 1) (by omega) f g)

/-- **Connecting-cycle inclusion square.** The induced cycle map
retains the original kernel inclusion into interval cohomology.

Source: derived here. -/
@[reassoc]
theorem Hom.connectingCyclesMap_iCycles (φ : Y ⟶ Z) {i j k : I}
    (f : i ⟶ j) (g : j ⟶ k) (n : ℤ) :
    φ.connectingCyclesMap f g n ≫ Z.iCycles f g n =
      Y.iCycles f g n ≫ (φ.hom n).app (mk₁ g) := by
  simp only [Hom.connectingCyclesMap, cycles, iCycles, kernel.map, kernel.lift_ι]

/-- **Native cycles chart coefficient square.** The cycle map of
the short complex defining \(E_Y^n(f,g,h)\) agrees with the connecting
cycle map under the existing native cycles charts.

Source: derived here. -/
@[reassoc]
theorem Hom.cyclesIso_inv_coefficient_naturality (φ : Y ⟶ Z)
    {i j k l : I} (f : i ⟶ j) (g : j ⟶ k) (h : k ⟶ l)
    (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) :
    φ.connectingCyclesMap f g n₁ ≫ (Z.cyclesIso f g h n₀ n₁ n₂ hn₁ hn₂).inv =
      (Y.cyclesIso f g h n₀ n₁ n₂ hn₁ hn₂).inv ≫
        ShortComplex.cyclesMap (Hom.shortComplexMap φ f g h n₀ n₁ n₂ hn₁ hn₂) := by
  apply (cancel_mono (Z.shortComplex f g h n₀ n₁ n₂ hn₁ hn₂).iCycles).mp
  calc
    _ = φ.connectingCyclesMap f g n₁ ≫ Z.iCycles f g n₁ := by
      simp only [Category.assoc, cyclesIso_inv_i]
    _ = Y.iCycles f g n₁ ≫ (φ.hom n₁).app (mk₁ g) :=
      φ.connectingCyclesMap_iCycles f g n₁
    _ = _ := by
      simp only [Category.assoc, ShortComplex.cyclesMap_i,
        cyclesIso_inv_i_assoc, Hom.shortComplexMap]

/-- **Spectral homology projection coefficient square.** The original
projection \(Z_Y^n(f,g)\to E_Y^n(f,g,h)\) commutes with the connecting
cycle map and the existing spectral homology map.

Source: derived here. -/
@[reassoc]
theorem Hom.πE_coefficient_naturality (φ : Y ⟶ Z)
    {i j k l : I} (f : i ⟶ j) (g : j ⟶ k) (h : k ⟶ l)
    (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) :
    Y.πE f g h n₀ n₁ n₂ hn₁ hn₂ ≫ Hom.EMap φ f g h n₀ n₁ n₂ hn₁ hn₂ =
      φ.connectingCyclesMap f g n₁ ≫ Z.πE f g h n₀ n₁ n₂ hn₁ hn₂ := by
  unfold πE Hom.EMap
  calc
    _ = (Y.cyclesIso f g h n₀ n₁ n₂ hn₁ hn₂).inv ≫
        ((Y.shortComplex f g h n₀ n₁ n₂ hn₁ hn₂).homologyπ ≫
          ShortComplex.homologyMap (Hom.shortComplexMap φ f g h n₀ n₁ n₂ hn₁ hn₂)) := by
      simp only [Category.assoc]
    _ = (Y.cyclesIso f g h n₀ n₁ n₂ hn₁ hn₂).inv ≫
        (ShortComplex.cyclesMap (Hom.shortComplexMap φ f g h n₀ n₁ n₂ hn₁ hn₂) ≫
          (Z.shortComplex f g h n₀ n₁ n₂ hn₁ hn₂).homologyπ) := by
      rw [ShortComplex.homologyπ_naturality]
    _ = ((Y.cyclesIso f g h n₀ n₁ n₂ hn₁ hn₂).inv ≫
        ShortComplex.cyclesMap (Hom.shortComplexMap φ f g h n₀ n₁ n₂ hn₁ hn₂)) ≫
        (Z.shortComplex f g h n₀ n₁ n₂ hn₁ hn₂).homologyπ := by
      simp only [Category.assoc]
    _ = _ := by
      rw [← Hom.cyclesIso_inv_coefficient_naturality]
      simp only [Category.assoc]

/-- **Original interval-to-cycles coefficient square.** The interval
map for \(fg\) factors through the same connecting-cycle map for
\((f,g)\), by naturality of interval cohomology and the native kernel
inclusion characteristic.

Source: derived here. -/
@[reassoc]
theorem Hom.toCycles_coefficient_naturality (φ : Y ⟶ Z)
    {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (fg : i ⟶ k)
    (hfg : f ≫ g = fg) (n : ℤ) :
    Y.toCycles f g fg hfg n ≫ φ.connectingCyclesMap f g n =
      (φ.hom n).app (mk₁ fg) ≫ Z.toCycles f g fg hfg n := by
  apply (cancel_mono (Z.iCycles f g n)).mp
  simp only [Category.assoc, Hom.connectingCyclesMap_iCycles, toCycles_i_assoc, toCycles_i]
  exact ((φ.hom n).naturality (twoδ₁Toδ₀ f g fg hfg))

/-- **Native spectral cokernel projection square.** The original
map from the composite interval to \(E^n(f,g,h)\) commutes with the
interval component of a spectral-object morphism and its existing
spectral homology map.

Source: derived here. -/
@[reassoc]
theorem Hom.cokernelSequenceE_g_coefficient_naturality (φ : Y ⟶ Z)
    {i j k l : I} (f : i ⟶ j) (g : j ⟶ k) (h : k ⟶ l)
    (fg : i ⟶ k) (hfg : f ≫ g = fg)
    (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) :
    (Y.cokernelSequenceE f g h fg hfg n₀ n₁ n₂ hn₁ hn₂).g ≫
        Hom.EMap φ f g h n₀ n₁ n₂ hn₁ hn₂ =
      (φ.hom n₁).app (mk₁ fg) ≫
        (Z.cokernelSequenceE f g h fg hfg n₀ n₁ n₂ hn₁ hn₂).g := by
  change (Y.toCycles f g fg hfg n₁ ≫ Y.πE f g h n₀ n₁ n₂ hn₁ hn₂) ≫
      Hom.EMap φ f g h n₀ n₁ n₂ hn₁ hn₂ =
    (φ.hom n₁).app (mk₁ fg) ≫
      (Z.toCycles f g fg hfg n₁ ≫ Z.πE f g h n₀ n₁ n₂ hn₁ hn₂)
  calc
    _ = Y.toCycles f g fg hfg n₁ ≫
        (Y.πE f g h n₀ n₁ n₂ hn₁ hn₂ ≫ Hom.EMap φ f g h n₀ n₁ n₂ hn₁ hn₂) := by
      simp only [Category.assoc]
    _ = Y.toCycles f g fg hfg n₁ ≫
        (φ.connectingCyclesMap f g n₁ ≫ Z.πE f g h n₀ n₁ n₂ hn₁ hn₂) := by
      rw [Hom.πE_coefficient_naturality]
    _ = (Y.toCycles f g fg hfg n₁ ≫ φ.connectingCyclesMap f g n₁) ≫
        Z.πE f g h n₀ n₁ n₂ hn₁ hn₂ := by simp only [Category.assoc]
    _ = _ := by rw [Hom.toCycles_coefficient_naturality]; simp only [Category.assoc]

end CategoryTheory.Abelian.SpectralObject
