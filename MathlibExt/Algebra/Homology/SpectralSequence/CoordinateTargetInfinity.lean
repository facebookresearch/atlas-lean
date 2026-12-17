/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTargetSpectralSequence
public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationInfinity
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetInfinityCoefficients

/-!
# **Coordinate translation and exact-target infinity transport**

The two canonical paths from \(F((T_tE)_\infty(p))\) to
\((FE)_\infty(p-t)\) agree. The cycle equation is determined by the original
initial-page arrow, and the quotient equation by the epic cycle-class
projection. The same square retains a noninvertible target transformation.

Source: derived here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CategoryTheory.SpectralSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [LocallySmall.{vC} C] [WellPowered.{vC} C] [HasWidePullbacks.{vC} C]
  [HasCoproducts.{vC} C] [HasColimitsOfShape (Discrete ℕ) C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [LocallySmall.{vD} D] [WellPowered.{vD} D] [HasWidePullbacks.{vD} D]
  [HasCoproducts.{vD} D] [HasColimitsOfShape (Discrete ℕ) D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesLimitsOfSize.{0, 0} F] [PreservesColimitsOfSize.{0, 0} F]
  {w : ℤ → ℤ × ℤ} {r₀ : ℤ}

local instance {X Y : C} (f : X ⟶ Y) [Epi f] : Epi (F.map f) :=
  preserves_epi_of_preservesColimit F f

/-- **Original component chart commutes with the full coordinate-target comparison**

Let \(C,D\) be abelian categories with the intersections and unions defining the infinity
stages. Let \(F:C\to D\) preserve zero morphisms, homology, finite limits and colimits, and
all limits and colimits of diagrams whose object and morphism types lie in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\), and take \(N\in\mathbf
N\). Write \(R_NE=E|_{r_0+N}\), \(\rho_{E,N}:E_\infty^p\cong(R_NE)_\infty^p\), and
\(\alpha_{F,E}:F(E_\infty^p)\cong(F_*E)_\infty^p\). Here \(p,t\in\mathbf Z^2\), the page
shapes are \(\mathrm{up}\prime(w(r))\), and \((T_tE)_r^p=E_r^{p-t}\). Write
\(\xi_{E,t,p}:(T_tE)_\infty^p\cong E_\infty^{p-t}\) and \(\Psi_{F,E,t}:F_*T_tE\cong T_tF_*E\);
their superscripts \(Z\) denote cycle comparisons. The object chart \(\chi_{E;t,p,r}\) is
taken on a page \(r\ge r_0\). Composition \(a;b\) means first \(a\), then \(b\).

\[
(\Psi_{F,E,t})^p_r;\chi_{F_*E;t,p,r}=F(\chi_{E;t,p,r}).
\]

Source: derived here.
-/
theorem nativeTargetCoordinateXIso
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (r : ℤ) (hr : r₀ ≤ r) :
    ((nativeTargetCoordinateIso F E t).hom.hom r hr).f p ≫
        (coordinateTranslateXIso (F.mapSpectralSequence E) t p r hr).hom =
      F.map (coordinateTranslateXIso E t p r hr).hom :=
  nativeTargetCoordinatePageAtIso F (E.page r hr) t p

/-- **Canonical infinity-cycle comparisons commute with coordinate translation**

Let \(C,D\) be abelian categories with the intersections and unions defining the infinity
stages. Let \(F:C\to D\) preserve zero morphisms, homology, finite limits and colimits, and
all limits and colimits of diagrams whose object and morphism types lie in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\), and take \(N\in\mathbf
N\). Write \(R_NE=E|_{r_0+N}\), \(\rho_{E,N}:E_\infty^p\cong(R_NE)_\infty^p\), and
\(\alpha_{F,E}:F(E_\infty^p)\cong(F_*E)_\infty^p\). Here \(p,t\in\mathbf Z^2\), the page
shapes are \(\mathrm{up}\prime(w(r))\), and \((T_tE)_r^p=E_r^{p-t}\). Write
\(\xi_{E,t,p}:(T_tE)_\infty^p\cong E_\infty^{p-t}\) and \(\Psi_{F,E,t}:F_*T_tE\cong T_tF_*E\);
their superscripts \(Z\) denote cycle comparisons. Composition \(a;b\) means first \(a\), then
\(b\).

\[
F(\xi^Z_{E,t,p}); \alpha^{Z_\infty}_{F,E,p-t} = \alpha^{Z_\infty}_{F,T_tE,p};
(\Psi_{F,E,t})^Z_\infty; \xi^Z_{F_*E,t,p}.
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetCoordinateInfinityCyclesIso
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t p : ℤ × ℤ) :
    F.map (coordinateTranslateInfinityCyclesIso E t p).hom ≫
        (nativeTargetInfinityCyclesIso F E (p - t)).hom =
      (nativeTargetInfinityCyclesIso F (coordinateTranslate E t) p).hom ≫
        nativeInfinityCyclesMap (nativeTargetCoordinateIso F E t).hom p ≫
          (coordinateTranslateInfinityCyclesIso (F.mapSpectralSequence E) t p).hom := by
  apply (cancel_mono (nativeInfinityCycles (F.mapSpectralSequence E) (p - t)).arrow).1
  calc
    _ = F.map ((coordinateTranslateInfinityCyclesIso E t p).hom ≫
        (nativeInfinityCycles E (p - t)).arrow) := by
      rw [Category.assoc, nativeTargetInfinityCyclesIso_arrow, ← F.map_comp]
    _ = F.map (nativeInfinityCycles (coordinateTranslate E t) p).arrow ≫
        F.map (coordinateTranslateXIso E t p (r₀ + (0 : ℕ)) (by omega)).hom := by
      rw [coordinateTranslateInfinityCyclesIso_arrow, F.map_comp]
    _ = F.map (nativeInfinityCycles (coordinateTranslate E t) p).arrow ≫
        ((nativeTargetCoordinateIso F E t).hom.hom (r₀ + (0 : ℕ)) (by omega)).f p ≫
          (coordinateTranslateXIso (F.mapSpectralSequence E) t p
            (r₀ + (0 : ℕ)) (by omega)).hom := by
      simpa only [Category.assoc] using congrArg
        (fun f => F.map (nativeInfinityCycles (coordinateTranslate E t) p).arrow ≫ f)
        (nativeTargetCoordinateXIso F E t p (r₀ + (0 : ℕ)) (by omega)).symm
    _ = (nativeTargetInfinityCyclesIso F (coordinateTranslate E t) p).hom ≫
        (nativeInfinityCycles (F.mapSpectralSequence (coordinateTranslate E t)) p).arrow ≫
          ((nativeTargetCoordinateIso F E t).hom.hom (r₀ + (0 : ℕ)) (by omega)).f p ≫
            (coordinateTranslateXIso (F.mapSpectralSequence E) t p
              (r₀ + (0 : ℕ)) (by omega)).hom := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ ((nativeTargetCoordinateIso F E t).hom.hom
          (r₀ + (0 : ℕ)) (by omega)).f p ≫
          (coordinateTranslateXIso (F.mapSpectralSequence E) t p
            (r₀ + (0 : ℕ)) (by omega)).hom)
        (nativeTargetInfinityCyclesIso_arrow F (coordinateTranslate E t) p).symm
    _ = _ := by
      simp only [Category.assoc, coordinateTranslateInfinityCyclesIso_arrow,
        nativeInfinityCyclesMap_arrow, nativeInfinityCyclesMap_arrow_assoc,
        nativeTargetCoordinateIso_hom_f]

/-- **Canonical infinity-page comparison commutes with coordinate translation**

Let \(C,D\) be abelian categories with the intersections and unions defining the infinity
stages. Let \(F:C\to D\) preserve zero morphisms, homology, finite limits and colimits, and
all limits and colimits of diagrams whose object and morphism types lie in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\), and take \(N\in\mathbf
N\). Write \(R_NE=E|_{r_0+N}\), \(\rho_{E,N}:E_\infty^p\cong(R_NE)_\infty^p\), and
\(\alpha_{F,E}:F(E_\infty^p)\cong(F_*E)_\infty^p\). Here \(p,t\in\mathbf Z^2\), the page
shapes are \(\mathrm{up}\prime(w(r))\), and \((T_tE)_r^p=E_r^{p-t}\). Write
\(\xi_{E,t,p}:(T_tE)_\infty^p\cong E_\infty^{p-t}\) and \(\Psi_{F,E,t}:F_*T_tE\cong T_tF_*E\);
their superscripts \(Z\) denote cycle comparisons. Composition \(a;b\) means first \(a\), then
\(b\).

\[
F(\xi_{E,t,p});\alpha_{F,E,p-t}=\alpha_{F,T_tE,p};(\Psi_{F,E,t})_\infty^p;\xi_{F_*E,t,p}.
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetCoordinateInfinityIso
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t p : ℤ × ℤ) :
    F.map (coordinateTranslateInfinityIso E t p).hom ≫
        (nativeTargetInfinityIso F E (p - t)).hom =
      (nativeTargetInfinityIso F (coordinateTranslate E t) p).hom ≫
        nativeInfinityMap (nativeTargetCoordinateIso F E t).hom p ≫
          (coordinateTranslateInfinityIso (F.mapSpectralSequence E) t p).hom := by
  apply (cancel_epi (F.map (nativeInfinityPageProjection (coordinateTranslate E t) p))).1
  calc
    _ = F.map (coordinateTranslateInfinityCyclesIso E t p).hom ≫
        F.map (nativeInfinityPageProjection E (p - t)) ≫
          (nativeTargetInfinityIso F E (p - t)).hom := by
      simpa only [F.map_comp, Category.assoc] using congrArg
        (fun f => F.map f ≫ (nativeTargetInfinityIso F E (p - t)).hom)
        (coordinateTranslateInfinityIso_projection E t p)
    _ = F.map (coordinateTranslateInfinityCyclesIso E t p).hom ≫
        (nativeTargetInfinityCyclesIso F E (p - t)).hom ≫
          nativeInfinityPageProjection (F.mapSpectralSequence E) (p - t) := by
      rw [nativeTargetInfinityIso_projection]
    _ = (nativeTargetInfinityCyclesIso F (coordinateTranslate E t) p).hom ≫
        nativeInfinityCyclesMap (nativeTargetCoordinateIso F E t).hom p ≫
          (coordinateTranslateInfinityCyclesIso (F.mapSpectralSequence E) t p).hom ≫
            nativeInfinityPageProjection (F.mapSpectralSequence E) (p - t) := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ nativeInfinityPageProjection (F.mapSpectralSequence E) (p - t))
        (nativeTargetCoordinateInfinityCyclesIso F E t p)
    _ = (nativeTargetInfinityCyclesIso F (coordinateTranslate E t) p).hom ≫
        nativeInfinityCyclesMap (nativeTargetCoordinateIso F E t).hom p ≫
          nativeInfinityPageProjection (coordinateTranslate (F.mapSpectralSequence E) t) p ≫
            (coordinateTranslateInfinityIso (F.mapSpectralSequence E) t p).hom := by
      rw [← coordinateTranslateInfinityIso_projection]
    _ = _ := by
      rw [← nativeInfinityPageProjection_map_assoc]
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ nativeInfinityMap (nativeTargetCoordinateIso F E t).hom p ≫
          (coordinateTranslateInfinityIso (F.mapSpectralSequence E) t p).hom)
        (nativeTargetInfinityIso_projection F (coordinateTranslate E t) p).symm

end CategoryTheory.SpectralSequence
