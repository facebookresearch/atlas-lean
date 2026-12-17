/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationTargetFunctor
public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationHomology
public import MathlibExt.Algebra.Homology.Functor

/-!
# **Homology comparison for coordinate and target transport**

The canonical comparison between applying a target functor and translating a
page preserves its cycle inclusion and homology projection. Consequently the
two homology comparisons commute, with the original differential vectors and
the original component at \(p-t\).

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
  [PreservesFiniteLimits F] {v₀ : ℤ × ℤ}

local instance {X Y : C} (f : X ⟶ Y) [Mono f] : Mono (F.map f) :=
  preserves_mono_of_preservesLimit F f

/-- **Original component comparison retains the target map of the coordinate chart**

Let \(C,D\) be abelian categories, and let \(F:C\to D\) preserve zero morphisms, homology and
finite limits. Take a complex \(K\) of shape \(\mathrm{up}\prime(v_0)\), and degrees
\(t,p\in\mathbf Z^2\). Write \(T_tK\) for translation, \(\theta:F_*T_tK\cong T_tF_*K\) for its
component comparison, \(\chi,\chi^Z,\chi^H\) for the object, cycle and homology translation
charts, and \(\gamma,\eta\) for cycle and homology transport to \(F\). Composition \(a;b\)
means first \(a\), then \(b\).

\[
\theta_{F,K,t}^{p};\chi_{F_*K,t,p}=F(\chi_{K,t,p}).
\]

Source: derived here.
-/
theorem nativeTargetCoordinatePageAtIso
    (K : HomologicalComplex C (ComplexShape.up' v₀)) (t p : ℤ × ℤ) :
    (coordinateTranslateTargetIso F K t).hom.f p ≫
        (coordinateTranslatePageAtIso ((F.mapHomologicalComplex _).obj K) t p).hom =
      F.map (coordinateTranslatePageAtIso K t p).hom := by
  change 𝟙 (F.obj (K.X (p - t))) ≫ 𝟙 _ = F.map (𝟙 (K.X (p - t)))
  simp only [Category.id_comp, F.map_id]

/-- **Original cycle comparisons commute with coordinate-target interchange**

Let \(C,D\) be abelian categories, and let \(F:C\to D\) preserve zero morphisms, homology and
finite limits. Take a complex \(K\) of shape \(\mathrm{up}\prime(v_0)\), and degrees
\(t,p\in\mathbf Z^2\). Write \(T_tK\) for translation, \(\theta:F_*T_tK\cong T_tF_*K\) for its
component comparison, \(\chi,\chi^Z,\chi^H\) for the object, cycle and homology translation
charts, and \(\gamma,\eta\) for cycle and homology transport to \(F\). Composition \(a;b\)
means first \(a\), then \(b\).

\[
Z^p(\theta_{F,K,t});\chi^Z_{F_*K,t,p};\gamma_{F,K,p-t}=\gamma_{F,T_tK,p};F(\chi^Z_{K,t,p}).
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetCoordinateCyclesIso
    (K : HomologicalComplex C (ComplexShape.up' v₀)) (t p : ℤ × ℤ) :
    HomologicalComplex.cyclesMap (coordinateTranslateTargetIso F K t).hom p ≫
        (coordinateTranslateCyclesIso ((F.mapHomologicalComplex _).obj K) t p).hom ≫
          ((K.sc (p - t)).mapCyclesIso F).hom =
      (((coordinateTranslatePage K t).sc p).mapCyclesIso F).hom ≫
        F.map (coordinateTranslateCyclesIso K t p).hom := by
  let A := (F.mapHomologicalComplex (ComplexShape.up' v₀)).obj (coordinateTranslatePage K t)
  let B := coordinateTranslatePage ((F.mapHomologicalComplex (ComplexShape.up' v₀)).obj K) t
  have hK := ShortComplex.mapCyclesIso_hom_iCycles (K.sc (p - t)) F
  change ((K.sc (p - t)).mapCyclesIso F).hom ≫ F.map (K.iCycles (p - t)) =
    ((F.mapHomologicalComplex _).obj K).iCycles (p - t) at hK
  have hA := ShortComplex.mapCyclesIso_hom_iCycles ((coordinateTranslatePage K t).sc p) F
  change (((coordinateTranslatePage K t).sc p).mapCyclesIso F).hom ≫
    F.map ((coordinateTranslatePage K t).iCycles p) = A.iCycles p at hA
  apply (cancel_mono (F.map (K.iCycles (p - t)))).1
  calc
    _ = HomologicalComplex.cyclesMap (coordinateTranslateTargetIso F K t).hom p ≫
        (coordinateTranslateCyclesIso ((F.mapHomologicalComplex _).obj K) t p).hom ≫
          ((F.mapHomologicalComplex _).obj K).iCycles (p - t) := by
      simp only [Category.assoc, hK]
    _ = HomologicalComplex.cyclesMap (coordinateTranslateTargetIso F K t).hom p ≫
        B.iCycles p ≫
          (coordinateTranslatePageAtIso ((F.mapHomologicalComplex _).obj K) t p).hom := by
      rw [coordinateTranslateCyclesIso_hom_iCycles]
    _ = A.iCycles p ≫ (coordinateTranslateTargetIso F K t).hom.f p ≫
        (coordinateTranslatePageAtIso ((F.mapHomologicalComplex _).obj K) t p).hom := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫
          (coordinateTranslatePageAtIso ((F.mapHomologicalComplex _).obj K) t p).hom)
        (HomologicalComplex.cyclesMap_i (coordinateTranslateTargetIso F K t).hom p)
    _ = A.iCycles p ≫ F.map (coordinateTranslatePageAtIso K t p).hom := by
      rw [nativeTargetCoordinatePageAtIso]
    _ = (((coordinateTranslatePage K t).sc p).mapCyclesIso F).hom ≫
        F.map ((coordinateTranslatePage K t).iCycles p) ≫
          F.map (coordinateTranslatePageAtIso K t p).hom := by
      rw [← hA]
      simp only [Category.assoc]
    _ = _ := by
      rw [← F.map_comp, ← coordinateTranslateCyclesIso_hom_iCycles, F.map_comp]
      simp only [Category.assoc]

/-- **Original homology comparisons commute with coordinate-target interchange**

Let \(C,D\) be abelian categories, and let \(F:C\to D\) preserve zero morphisms, homology and
finite limits. Take a complex \(K\) of shape \(\mathrm{up}\prime(v_0)\), and degrees
\(t,p\in\mathbf Z^2\). Write \(T_tK\) for translation, \(\theta:F_*T_tK\cong T_tF_*K\) for its
component comparison, \(\chi,\chi^Z,\chi^H\) for the object, cycle and homology translation
charts, and \(\gamma,\eta\) for cycle and homology transport to \(F\). Composition \(a;b\)
means first \(a\), then \(b\).

\[
H^p(\theta_{F,K,t});\chi^H_{F_*K,t,p};\eta_{F,K,p-t}=\eta_{F,T_tK,p};F(\chi^H_{K,t,p}).
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetCoordinateHomologyIso
    (K : HomologicalComplex C (ComplexShape.up' v₀)) (t p : ℤ × ℤ) :
    homologyMap (coordinateTranslateTargetIso F K t).hom p ≫
        (coordinateTranslateHomologyIso ((F.mapHomologicalComplex _).obj K) t p).hom ≫
          ((mapHomologyFunctorIso (p - t) F).app K).hom =
      ((mapHomologyFunctorIso p F).app (coordinateTranslatePage K t)).hom ≫
        F.map (coordinateTranslateHomologyIso K t p).hom := by
  let A := (F.mapHomologicalComplex (ComplexShape.up' v₀)).obj (coordinateTranslatePage K t)
  have hK := ShortComplex.homologyπ_comp_mapHomologyIso_hom (K.sc (p - t)) F
  change ((F.mapHomologicalComplex _).obj K).homologyπ (p - t) ≫
      ((mapHomologyFunctorIso (p - t) F).app K).hom =
    ((K.sc (p - t)).mapCyclesIso F).hom ≫ F.map (K.homologyπ (p - t)) at hK
  have hA := ShortComplex.homologyπ_comp_mapHomologyIso_hom
    ((coordinateTranslatePage K t).sc p) F
  change A.homologyπ p ≫ ((mapHomologyFunctorIso p F).app (coordinateTranslatePage K t)).hom =
    (((coordinateTranslatePage K t).sc p).mapCyclesIso F).hom ≫
      F.map ((coordinateTranslatePage K t).homologyπ p) at hA
  apply (cancel_epi (A.homologyπ p)).1
  calc
    _ = HomologicalComplex.cyclesMap (coordinateTranslateTargetIso F K t).hom p ≫
        (coordinateTranslateCyclesIso ((F.mapHomologicalComplex _).obj K) t p).hom ≫
          ((F.mapHomologicalComplex _).obj K).homologyπ (p - t) ≫
            ((mapHomologyFunctorIso (p - t) F).app K).hom := by
      simpa only [Category.assoc, coordinateTranslateHomologyIso_homologyπ_assoc] using
        congrArg (fun f => f ≫
          (coordinateTranslateHomologyIso ((F.mapHomologicalComplex _).obj K) t p).hom ≫
          ((mapHomologyFunctorIso (p - t) F).app K).hom)
          (HomologicalComplex.homologyπ_naturality (coordinateTranslateTargetIso F K t).hom p)
    _ = HomologicalComplex.cyclesMap (coordinateTranslateTargetIso F K t).hom p ≫
        (coordinateTranslateCyclesIso ((F.mapHomologicalComplex _).obj K) t p).hom ≫
          ((K.sc (p - t)).mapCyclesIso F).hom ≫ F.map (K.homologyπ (p - t)) := by
      rw [hK]
    _ = (((coordinateTranslatePage K t).sc p).mapCyclesIso F).hom ≫
        F.map (coordinateTranslateCyclesIso K t p).hom ≫ F.map (K.homologyπ (p - t)) := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ F.map (K.homologyπ (p - t)))
        (nativeTargetCoordinateCyclesIso F K t p)
    _ = (((coordinateTranslatePage K t).sc p).mapCyclesIso F).hom ≫
        F.map ((coordinateTranslatePage K t).homologyπ p) ≫
          F.map (coordinateTranslateHomologyIso K t p).hom := by
      rw [← F.map_comp, ← coordinateTranslateHomologyIso_homologyπ, F.map_comp]
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ F.map (coordinateTranslateHomologyIso K t p).hom) hA.symm

end CategoryTheory.SpectralSequence
