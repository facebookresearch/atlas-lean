/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTargetInfinity
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetCoefficientInterchange
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetCoefficientCoherence

/-!
# **Mixed coordinate and coefficient infinity naturality**

Coordinate translation, exact target transport and an arbitrary coefficient
transformation preserve the same infinity diagram. The diagram also retains
an original spectral-sequence morphism and vertical coefficient composition.
The comparison hypothesis on countable diagrams belongs to the first target
functor; the other functors use their original mapped spectral sequences.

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

/-- **An arbitrary coefficient transformation preserves the exact-target coordinate diagram**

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
F(\xi_{E,t,p}); \alpha_{F,E,p-t}; \tau_\infty(E,p-t) = \alpha_{F,T_tE,p}; \tau_\infty(T_tE,p);
(\Psi_{G,E,t})_\infty^p; \xi_{G_*E,t,p}.
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetCoordinateInfinityIso_coefficient
    (τ : F ⟶ G) (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) :
    F.map (coordinateTranslateInfinityIso E t p).hom ≫
        (nativeTargetInfinityIso F E (p - t)).hom ≫
          nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E) (p - t) =
      (nativeTargetInfinityIso F (coordinateTranslate E t) p).hom ≫
        nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ (coordinateTranslate E t)) p ≫
          nativeInfinityMap (nativeTargetCoordinateIso G E t).hom p ≫
            (coordinateTranslateInfinityIso (G.mapSpectralSequence E) t p).hom := by
  calc
    _ = (nativeTargetInfinityIso F (coordinateTranslate E t) p).hom ≫
        nativeInfinityMap (nativeTargetCoordinateIso F E t).hom p ≫
          (coordinateTranslateInfinityIso (F.mapSpectralSequence E) t p).hom ≫
            nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E) (p - t) := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E) (p - t))
        (nativeTargetCoordinateInfinityIso F E t p)
    _ = (nativeTargetInfinityIso F (coordinateTranslate E t) p).hom ≫
        nativeInfinityMap (nativeTargetCoordinateIso F E t).hom p ≫
          nativeInfinityMap (coordinateTranslateMap
            (Functor.mapSpectralSequenceNatTrans τ E) t) p ≫
            (coordinateTranslateInfinityIso (G.mapSpectralSequence E) t p).hom := by
      rw [← coordinateTranslateInfinityIso_naturality]
    _ = _ := by
      simpa only [nativeInfinityMap_comp, Category.assoc] using congrArg
        (fun φ => (nativeTargetInfinityIso F (coordinateTranslate E t) p).hom ≫
          nativeInfinityMap φ p ≫
            (coordinateTranslateInfinityIso (G.mapSpectralSequence E) t p).hom)
        (nativeTargetCoordinateIso_coefficient F τ E t).symm

/-- **Successive coefficient transformations retain the same coordinate infinity diagram**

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
F(\xi_{E,t,p}); \alpha_{F,E,p-t}; \tau_\infty(E,p-t); \sigma_\infty(E,p-t) =
\alpha_{F,T_tE,p}; \tau_\infty(T_tE,p); \sigma_\infty(T_tE,p); (\Psi_{H,E,t})_\infty^p;
\xi_{H_*E,t,p}.
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetCoordinateInfinityIso_coefficient_comp
    (τ : F ⟶ G) (σ : G ⟶ H)
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t p : ℤ × ℤ) :
    F.map (coordinateTranslateInfinityIso E t p).hom ≫
        (nativeTargetInfinityIso F E (p - t)).hom ≫
          nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E) (p - t) ≫
            nativeInfinityMap (Functor.mapSpectralSequenceNatTrans σ E) (p - t) =
      (nativeTargetInfinityIso F (coordinateTranslate E t) p).hom ≫
        nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ (coordinateTranslate E t)) p ≫
          nativeInfinityMap (Functor.mapSpectralSequenceNatTrans σ (coordinateTranslate E t)) p ≫
            nativeInfinityMap (nativeTargetCoordinateIso H E t).hom p ≫
              (coordinateTranslateInfinityIso (H.mapSpectralSequence E) t p).hom := by
  have h := nativeTargetCoordinateInfinityIso_coefficient (τ ≫ σ) E t p
  rw [Functor.mapSpectralSequenceNatTrans_comp, nativeInfinityMap_comp,
    Functor.mapSpectralSequenceNatTrans_comp, nativeInfinityMap_comp] at h
  simpa only [Category.assoc] using h

/-- **An original source morphism retains the coordinate-target-coefficient infinity cube**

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
The functors used in the whole coordinate comparisons also preserve finite limits. Let
\(\varphi:E\to E^{\prime}\) be a spectral-sequence morphism, and write \(\varphi_\infty\) for its
induced infinity map. Composition \(a;b\) means first \(a\), then \(b\).

\[
F((T_t\varphi)_\infty^p); F(\xi_{E^{\prime},t,p}); \alpha_{F,E^{\prime},p-t};
\tau_\infty(E^{\prime},p-t) = \alpha_{F,T_tE,p}; \tau_\infty(T_tE,p); (\Psi_{G,E,t})_\infty^p;
\xi_{G_*E,t,p}; (G_*\varphi)_\infty^{p-t}.
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetCoordinateInfinityIso_coefficient_source
    (τ : F ⟶ G)
    {E E' : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀}
    (φ : E ⟶ E') (t p : ℤ × ℤ) :
    F.map (nativeInfinityMap (coordinateTranslateMap φ t) p) ≫
        F.map (coordinateTranslateInfinityIso E' t p).hom ≫
          (nativeTargetInfinityIso F E' (p - t)).hom ≫
            nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E') (p - t) =
      (nativeTargetInfinityIso F (coordinateTranslate E t) p).hom ≫
        nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ (coordinateTranslate E t)) p ≫
          nativeInfinityMap (nativeTargetCoordinateIso G E t).hom p ≫
            (coordinateTranslateInfinityIso (G.mapSpectralSequence E) t p).hom ≫
              nativeInfinityMap (G.mapSpectralSequenceMap φ) (p - t) := by
  calc
    _ = F.map (coordinateTranslateInfinityIso E t p).hom ≫
        F.map (nativeInfinityMap φ (p - t)) ≫
          (nativeTargetInfinityIso F E' (p - t)).hom ≫
            nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E') (p - t) := by
      simpa only [F.map_comp, Category.assoc] using congrArg
        (fun f => F.map f ≫ (nativeTargetInfinityIso F E' (p - t)).hom ≫
          nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E') (p - t))
        (coordinateTranslateInfinityIso_naturality φ t p)
    _ = F.map (coordinateTranslateInfinityIso E t p).hom ≫
        (nativeTargetInfinityIso F E (p - t)).hom ≫
          nativeInfinityMap (F.mapSpectralSequenceMap φ) (p - t) ≫
            nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E') (p - t) := by
      rw [nativeTargetInfinityIso_naturality_assoc]
    _ = F.map (coordinateTranslateInfinityIso E t p).hom ≫
        (nativeTargetInfinityIso F E (p - t)).hom ≫
          nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E) (p - t) ≫
            nativeInfinityMap (G.mapSpectralSequenceMap φ) (p - t) := by
      rw [nativeInfinityCoefficient_interchange]
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ nativeInfinityMap (G.mapSpectralSequenceMap φ) (p - t))
        (nativeTargetCoordinateInfinityIso_coefficient τ E t p)

end CategoryTheory.SpectralSequence
