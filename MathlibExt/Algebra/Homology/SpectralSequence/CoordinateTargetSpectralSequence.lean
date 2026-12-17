/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTargetHomologyComparison
public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslation
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetFunctorCoefficients
public import MathlibExt.Algebra.Homology.SpectralSequence.NativePagewiseIsomorphism

/-!
# **Coordinate-target comparison of spectral sequences**

The canonical comparison on translated pages commutes with the successor
homology isomorphisms. Its original page components therefore give an
isomorphism of the full spectral sequences. The comparison is natural in
both the spectral sequence and the coefficient transformation.

Source: derived here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CategoryTheory.SpectralSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
  [PreservesFiniteLimits F] {w : ℤ → ℤ × ℤ} {r₀ : ℤ}

/-- **Original page comparisons commute with the successor homology maps**

Let \(C,D\) be abelian categories, and let \(F:C\to D\) preserve zero morphisms, homology and
finite limits. Let \(w:\mathbf Z\to\mathbf Z^2\), and let \(E\) start at \(r_0\) with page
shapes \(\mathrm{up}\prime(w(r))\). Take \(t,p\in\mathbf Z^2\), and write
\((T_tE)_r^p=E_r^{p-t}\). The map \(\Psi_{F,E,t}\) compares \(F_*T_tE\) with \(T_tF_*E\).
Composition \(a;b\) means first \(a\), then \(b\).

\[
\psi_{F,E,t}:F_*(T_tE)\longrightarrow T_t(F_*E),\qquad (\psi_{F,E,t})^p_r=1_{F(E_r^{p-t})}.
\]

Source: derived here.
-/
def nativeTargetCoordinateMap
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t : ℤ × ℤ) :
    F.mapSpectralSequence (coordinateTranslate E t) ⟶
      coordinateTranslate (F.mapSpectralSequence E) t where
  hom r hr := (coordinateTranslateTargetIso F (E.page r hr) t).hom
  comm r r' p hrr' hr := by
    change homologyMap (coordinateTranslateTargetIso F (E.page r hr) t).hom p ≫
        ((coordinateTranslateHomologyIso
            ((F.mapHomologicalComplex (ComplexShape.up' (w r))).obj (E.page r hr)) t p).hom ≫
          (((mapHomologyFunctorIso (p - t) F).app (E.page r hr)).hom ≫
            F.map (E.iso r r' (p - t) hrr' hr).hom)) =
      (((mapHomologyFunctorIso p F).app (coordinateTranslatePage (E.page r hr) t)).hom ≫
        F.map ((coordinateTranslateHomologyIso (E.page r hr) t p).hom ≫
          (E.iso r r' (p - t) hrr' hr).hom)) ≫ 𝟙 _
    simpa only [Category.assoc, F.map_comp, Category.comp_id] using congrArg
      (fun f => f ≫ F.map (E.iso r r' (p - t) hrr' hr).hom)
      (nativeTargetCoordinateHomologyIso F (E.page r hr) t p)

/-- **Coordinate-target isomorphism of spectral sequences**

Let \(C,D\) be abelian categories, and let \(F:C\to D\) preserve zero morphisms, homology and
finite limits. Let \(w:\mathbf Z\to\mathbf Z^2\), and let \(E\) start at \(r_0\) with page
shapes \(\mathrm{up}\prime(w(r))\). Take \(t,p\in\mathbf Z^2\), and write
\((T_tE)_r^p=E_r^{p-t}\). The map \(\Psi_{F,E,t}\) compares \(F_*T_tE\) with \(T_tF_*E\).
Composition \(a;b\) means first \(a\), then \(b\).

\[
\Psi_{F,E,t}:F_*(T_tE)\overset{\sim}{\longrightarrow}T_t(F_*E),\qquad(\Psi_{F,E,t})^p_r =
1_{F(E_r^{p-t})}.
\]

Source: derived here.
-/
def nativeTargetCoordinateIso
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t : ℤ × ℤ) :
    F.mapSpectralSequence (coordinateTranslate E t) ≅
      coordinateTranslate (F.mapSpectralSequence E) t :=
  nativeIsoOfPageIsos (nativeTargetCoordinateMap F E t)
    (fun r hr => (coordinateTranslateTargetIso F (E.page r hr) t).isIso_hom)

/-- **Component of the full comparison is the original identity coefficient map**

Let \(C,D\) be abelian categories, and let \(F:C\to D\) preserve zero morphisms, homology and
finite limits. Let \(w:\mathbf Z\to\mathbf Z^2\), and let \(E\) start at \(r_0\) with page
shapes \(\mathrm{up}\prime(w(r))\). Take \(t,p\in\mathbf Z^2\), and write
\((T_tE)_r^p=E_r^{p-t}\). The map \(\Psi_{F,E,t}\) compares \(F_*T_tE\) with \(T_tF_*E\). Here
\(r\ge r_0\). Composition \(a;b\) means first \(a\), then \(b\).

\[
(\Psi_{F,E,t})^p_r=1_{F(E_r^{p-t})}.
\]

Source: derived here.
-/
@[simp]
theorem nativeTargetCoordinateIso_hom_f
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t p : ℤ × ℤ)
    (r : ℤ) (hr : r₀ ≤ r) :
    ((nativeTargetCoordinateIso F E t).hom.hom r hr).f p =
      𝟙 (F.obj ((E.page r hr).X (p - t))) := rfl

/-- **Full coordinate-target comparison is natural in spectral-sequence morphisms**

Let \(C,D\) be abelian categories, and let \(F:C\to D\) preserve zero morphisms, homology and
finite limits. Let \(w:\mathbf Z\to\mathbf Z^2\), and let \(E\) start at \(r_0\) with page
shapes \(\mathrm{up}\prime(w(r))\). Take \(t,p\in\mathbf Z^2\), and write
\((T_tE)_r^p=E_r^{p-t}\). The map \(\Psi_{F,E,t}\) compares \(F_*T_tE\) with \(T_tF_*E\). Let
\(\varphi:E\to E^{\prime}\) be a spectral-sequence morphism. Composition \(a;b\) means first
\(a\), then \(b\).

\[
F_*(T_t\varphi);\Psi_{F,E^{\prime},t}=\Psi_{F,E,t};T_t(F_*\varphi).
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetCoordinateIso_naturality
    {E E' : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀}
    (φ : E ⟶ E') (t : ℤ × ℤ) :
    F.mapSpectralSequenceMap (coordinateTranslateMap φ t) ≫
        (nativeTargetCoordinateIso F E' t).hom =
      (nativeTargetCoordinateIso F E t).hom ≫
        coordinateTranslateMap (F.mapSpectralSequenceMap φ) t := by
  apply hom_ext
  intro r hr
  apply HomologicalComplex.hom_ext
  intro p
  change F.map ((φ.hom r hr).f (p - t)) ≫ 𝟙 _ =
    𝟙 _ ≫ F.map ((φ.hom r hr).f (p - t))
  simp only [Category.comp_id, Category.id_comp]

variable {G : C ⥤ D} [G.PreservesZeroMorphisms] [G.PreservesHomology]
  [PreservesFiniteLimits G]

/-- **Full coordinate-target comparison preserves noninvertible coefficient transformations**

Let \(C,D\) be abelian categories, and let \(F:C\to D\) preserve zero morphisms, homology and
finite limits. Let \(w:\mathbf Z\to\mathbf Z^2\), and let \(E\) start at \(r_0\) with page
shapes \(\mathrm{up}\prime(w(r))\). Take \(t,p\in\mathbf Z^2\), and write
\((T_tE)_r^p=E_r^{p-t}\). The map \(\Psi_{F,E,t}\) compares \(F_*T_tE\) with \(T_tF_*E\). Let
\(G:C\to D\) have the same preservation properties and let \(\tau:F\to G\) be any natural
transformation. Composition \(a;b\) means first \(a\), then \(b\).

\[
\tau_*(T_tE);\Psi_{G,E,t}=\Psi_{F,E,t};T_t(\tau_*E).
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetCoordinateIso_coefficient
    (τ : F ⟶ G) (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t : ℤ × ℤ) :
    Functor.mapSpectralSequenceNatTrans τ (coordinateTranslate E t) ≫
        (nativeTargetCoordinateIso G E t).hom =
      (nativeTargetCoordinateIso F E t).hom ≫
        coordinateTranslateMap (Functor.mapSpectralSequenceNatTrans τ E) t := by
  apply hom_ext
  intro r hr
  apply HomologicalComplex.hom_ext
  intro p
  change τ.app ((E.page r hr).X (p - t)) ≫ 𝟙 _ =
    𝟙 _ ≫ τ.app ((E.page r hr).X (p - t))
  simp only [Category.comp_id, Category.id_comp]

/-- **Original coordinate-target comparisons assemble into their functor isomorphism**

Let \(C,D\) be abelian categories, and let \(F:C\to D\) preserve zero morphisms, homology and
finite limits. Let \(w:\mathbf Z\to\mathbf Z^2\), and let \(E\) start at \(r_0\) with page
shapes \(\mathrm{up}\prime(w(r))\). Take \(t,p\in\mathbf Z^2\), and write
\((T_tE)_r^p=E_r^{p-t}\). The map \(\Psi_{F,E,t}\) compares \(F_*T_tE\) with \(T_tF_*E\).
Composition \(a;b\) means first \(a\), then \(b\).

\[
F_*\circ T_t\ \cong\ T_t\circ F_*,\qquad E\longmapsto\Psi_{F,E,t}.
\]

Source: derived here.
-/
def nativeTargetCoordinateNatIso (w : ℤ → ℤ × ℤ) (r₀ : ℤ) (t : ℤ × ℤ) :
    coordinateTranslateFunctor (C := C) w r₀ t ⋙ F.mapSpectralSequenceFunctor ≅
      F.mapSpectralSequenceFunctor ⋙ coordinateTranslateFunctor (C := D) w r₀ t :=
  NatIso.ofComponents (fun E => nativeTargetCoordinateIso F E t)
    (fun φ => nativeTargetCoordinateIso_naturality F φ t)

end CategoryTheory.SpectralSequence
