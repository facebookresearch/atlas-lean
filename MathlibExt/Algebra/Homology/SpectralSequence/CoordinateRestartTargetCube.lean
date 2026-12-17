/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTargetCoefficientNaturality
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetRestartCoefficientNaturality
public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationRestartInfinity
public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationRestrictStart

/-!
# **The coordinate-restart-target infinity cube**

Coordinate translation, a finite change of starting page, and a coefficient
transformation retain the same original infinity maps in either order.
The comparison uses the original restart and coordinate isomorphisms together
with exact target transport. Its vertical composition and functor-isomorphism
forms preserve all three source operations.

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
  {F G H : C ⥤ D}
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
  [F.PreservesHomology] [G.PreservesHomology] [H.PreservesHomology]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesLimitsOfSize.{0, 0} F] [PreservesColimitsOfSize.{0, 0} F]
  [PreservesFiniteLimits G] [PreservesFiniteLimits H]
  {w : ℤ → ℤ × ℤ} {r₀ : ℤ}

/-- **Coordinate, finite restart and coefficient operations preserve both infinity routes**

Let \(C,D\) be abelian categories with the intersections and unions defining the infinity
stages. Let \(F:C\to D\) preserve zero morphisms, homology, finite limits and colimits, and
all limits and colimits of diagrams whose object and morphism types lie in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\), and take \(N\in\mathbf
N\). Write \(R_NE=E|_{r_0+N}\), \(\rho_{E,N}:E_\infty^p\cong(R_NE)_\infty^p\), and
\(\alpha_{F,E}:F(E_\infty^p)\cong(F_*E)_\infty^p\). Here \(p,t\in\mathbf Z^2\), the page
shapes are \(\mathrm{up}\prime(w(r))\), and \((T_tE)_r^p=E_r^{p-t}\). Write
\(\xi_{E,t,p}:(T_tE)_\infty^p\cong E_\infty^{p-t}\) and \(\Psi_{F,E,t}:F_*T_tE\cong T_tF_*E\);
their superscripts \(Z\) denote cycle comparisons. Let \(G:C\to D\) preserve zero morphisms
and homology, with \(\tau:F\to G\). Write \(\tau_\infty(E,p)\) for its induced infinity map.
The functors used in the whole coordinate comparisons also preserve finite limits. Composition
\(a;b\) means first \(a\), then \(b\).

\[
F(\rho_{T_tE,p,N}); \alpha_{F,R_NT_tE,p}; \tau_\infty(R_NT_tE,p); (\Psi_{G,R_NE,t})_\infty^p;
\xi_{G_*R_NE,t,p} = F(\xi_{E,t,p}); \alpha_{F,E,p-t}; \tau_\infty(E,p-t); \rho_{G_*E,p-t,N}.
\]

Source: derived here.
-/
@[reassoc]
theorem nativeCoordinateRestartTargetCube
    (τ : F ⟶ G) (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (N : ℕ) :
    F.map (nativeInfinityRestrictStartIso (coordinateTranslate E t) p N).hom ≫
        (nativeTargetInfinityIso F
          ((coordinateTranslate E t).restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) p).hom ≫
          nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ
            ((coordinateTranslate E t).restrictStart (r₁ := r₀ + (N : ℤ)) (by omega))) p ≫
          nativeInfinityMap (nativeTargetCoordinateIso G
            (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) t).hom p ≫
          (coordinateTranslateInfinityIso
            (G.mapSpectralSequence (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega))) t p).hom =
      F.map (coordinateTranslateInfinityIso E t p).hom ≫
        (nativeTargetInfinityIso F E (p - t)).hom ≫
          nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E) (p - t) ≫
            (nativeInfinityRestrictStartIso (G.mapSpectralSequence E) (p - t) N).hom := by
  let R := E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)
  calc
    _ = F.map (nativeInfinityRestrictStartIso (coordinateTranslate E t) p N).hom ≫
        F.map (coordinateTranslateInfinityIso R t p).hom ≫
          (nativeTargetInfinityIso F R (p - t)).hom ≫
            nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ R) (p - t) := by
      simpa only [Category.assoc] using congrArg
        (fun f => F.map (nativeInfinityRestrictStartIso (coordinateTranslate E t) p N).hom ≫ f)
        (nativeTargetCoordinateInfinityIso_coefficient τ R t p).symm
    _ = F.map (coordinateTranslateInfinityIso E t p).hom ≫
        F.map (nativeInfinityRestrictStartIso E (p - t) N).hom ≫
          (nativeTargetInfinityIso F R (p - t)).hom ≫
            nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ R) (p - t) := by
      simpa only [F.map_comp, Category.assoc] using congrArg
        (fun f => F.map f ≫ (nativeTargetInfinityIso F R (p - t)).hom ≫
          nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ R) (p - t))
        (coordinateTranslate_nativeInfinityRestrictStartIso_hom E t p N)
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun f => F.map (coordinateTranslateInfinityIso E t p).hom ≫ f)
        (nativeTargetInfinityRestrictStartIso_coefficient τ E (p - t) N)

/-- **Complete cube retains two successive coefficient components**

Let \(C,D\) be abelian categories with the intersections and unions defining the infinity
stages. Let \(F:C\to D\) preserve zero morphisms, homology, finite limits and colimits, and
all limits and colimits of diagrams whose object and morphism types lie in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\), and take \(N\in\mathbf
N\). Write \(R_NE=E|_{r_0+N}\), \(\rho_{E,N}:E_\infty^p\cong(R_NE)_\infty^p\), and
\(\alpha_{F,E}:F(E_\infty^p)\cong(F_*E)_\infty^p\). Here \(p,t\in\mathbf Z^2\), the page
shapes are \(\mathrm{up}\prime(w(r))\), and \((T_tE)_r^p=E_r^{p-t}\). Write
\(\xi_{E,t,p}:(T_tE)_\infty^p\cong E_\infty^{p-t}\) and \(\Psi_{F,E,t}:F_*T_tE\cong T_tF_*E\);
their superscripts \(Z\) denote cycle comparisons. Let \(G,H:C\to D\) preserve zero morphisms
and homology, with \(\tau:F\to G\) and \(\sigma:G\to H\). Write \(\tau_\infty(E,p)\) for its
induced infinity map. The functors used in the whole coordinate comparisons also preserve
finite limits. Composition \(a;b\) means first \(a\), then \(b\).

\[
F(\rho_{T_tE,p,N}); \alpha_{F,R_NT_tE,p}; \tau_\infty(R_NT_tE,p); \sigma_\infty(R_NT_tE,p);
(\Psi_{H,R_NE,t})_\infty^p; \xi_{H_*R_NE,t,p} = F(\xi_{E,t,p}); \alpha_{F,E,p-t};
\tau_\infty(E,p-t); \sigma_\infty(E,p-t); \rho_{H_*E,p-t,N}.
\]

Source: derived here.
-/
@[reassoc]
theorem nativeCoordinateRestartTargetCube_comp
    (τ : F ⟶ G) (σ : G ⟶ H)
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (N : ℕ) :
    F.map (nativeInfinityRestrictStartIso (coordinateTranslate E t) p N).hom ≫
        (nativeTargetInfinityIso F
          ((coordinateTranslate E t).restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) p).hom ≫
          nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ
            ((coordinateTranslate E t).restrictStart (r₁ := r₀ + (N : ℤ)) (by omega))) p ≫
          nativeInfinityMap (Functor.mapSpectralSequenceNatTrans σ
            ((coordinateTranslate E t).restrictStart (r₁ := r₀ + (N : ℤ)) (by omega))) p ≫
          nativeInfinityMap (nativeTargetCoordinateIso H
            (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) t).hom p ≫
          (coordinateTranslateInfinityIso
            (H.mapSpectralSequence (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega))) t p).hom =
      F.map (coordinateTranslateInfinityIso E t p).hom ≫
        (nativeTargetInfinityIso F E (p - t)).hom ≫
          nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E) (p - t) ≫
            nativeInfinityMap (Functor.mapSpectralSequenceNatTrans σ E) (p - t) ≫
              (nativeInfinityRestrictStartIso (H.mapSpectralSequence E) (p - t) N).hom := by
  have h := nativeCoordinateRestartTargetCube (τ ≫ σ) E t p N
  rw [Functor.mapSpectralSequenceNatTrans_comp, nativeInfinityMap_comp,
    Functor.mapSpectralSequenceNatTrans_comp, nativeInfinityMap_comp] at h
  simpa only [Category.assoc] using h

end CategoryTheory.SpectralSequence
