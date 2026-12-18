/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeSixTermExactTransport
public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeSixTermSourceMaps
public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeExactCoefficientNaturality
public meta import Lean.Elab.Tactic.Omega

/-!
# Exact cone-sequence transport retains arbitrary original source squares

The earned six-term sequence comparison is natural in an actual strict source
square. Its four original-complex components use native exact homology
naturality; its two cone components use the actual original-target cone
reader square. The result compares the original native sequence morphisms
through the existing `F.mapComposableArrows` functor.

Neither endpoint maps nor the native cone map are assumed invertible.
All integer grades and independent category universes are retained.

Source: native exact homology and the original cone-reader source square.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex.NativeConeSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {I J I' J' : CochainComplex C ℤ}

/-- **Exact-coefficient sequence transport retains the actual original strict source square.**

For original `φ,ψ,a,b` with `φ ≫ b = a ≫ ψ`, exact additive `F : C ⥤ D`
between independently universe-indexed abelian categories, and any integer
`n`, the native source-sequence map of the mapped square followed by the
`ψ` sequence comparison equals the `φ` comparison followed by the existing
`F.mapComposableArrows` image of the original source-sequence map. The four
ordinary components use native exact homology naturality; both cone
components read the original cone map in `F` of its actual homology.
No endpoint, cone or source-sequence isomorphism is assumed.

Source: actual original source maps and the earned exact cone homology readers. -/
theorem exactConeSixTermTransportIso_source_naturality
    (φ : I ⟶ J) (ψ : I' ⟶ J') (a : I ⟶ I') (b : J ⟶ J')
    (h : φ ≫ b = a ≫ ψ) (n : ℤ) :
    nativeConeSixTermSourceMap ((F.mapHomologicalComplex (.up ℤ)).map φ)
        ((F.mapHomologicalComplex (.up ℤ)).map ψ)
        ((F.mapHomologicalComplex (.up ℤ)).map a)
        ((F.mapHomologicalComplex (.up ℤ)).map b)
        (by rw [← Functor.map_comp, h, Functor.map_comp]) n ≫
      (exactConeSixTermTransportIso F ψ n).hom =
    (exactConeSixTermTransportIso F φ n).hom ≫
      (F.mapComposableArrows 5).map (nativeConeSixTermSourceMap φ ψ a b h n) := by
  let H := F.mapHomologicalComplex (.up ℤ)
  let m := mappingCone.map φ ψ a b h
  let mH := mappingCone.map (H.map φ) (H.map ψ) (H.map a) (H.map b)
    (by rw [← H.map_comp, h, H.map_comp])
  apply ComposableArrows.hom_ext₅
  · change homologyMap (H.map a) n ≫ ((I'.sc n).mapHomologyIso F).hom =
      ((I.sc n).mapHomologyIso F).hom ≫ F.map (homologyMap a n)
    simpa only [] using (ShortComplex.mapHomologyIso_hom_naturality (F := F)
      (φ := (shortComplexFunctor C (.up ℤ) n).map a))
  · change homologyMap (H.map b) n ≫ ((J'.sc n).mapHomologyIso F).hom =
      ((J.sc n).mapHomologyIso F).hom ≫ F.map (homologyMap b n)
    simpa only [] using (ShortComplex.mapHomologyIso_hom_naturality (F := F)
      (φ := (shortComplexFunctor C (.up ℤ) n).map b))
  · change homologyMap mH n ≫ exactConeHomologyTransport F ψ n =
      exactConeHomologyTransport F φ n ≫ F.map (homologyMap m n)
    exact exactConeHomologyTransport_source F φ ψ a b h n
  · change homologyMap (H.map a) (n + 1) ≫ ((I'.sc (n + 1)).mapHomologyIso F).hom =
      ((I.sc (n + 1)).mapHomologyIso F).hom ≫ F.map (homologyMap a (n + 1))
    simpa only [] using (ShortComplex.mapHomologyIso_hom_naturality (F := F)
      (φ := (shortComplexFunctor C (.up ℤ) (n + 1)).map a))
  · change homologyMap (H.map b) (n + 1) ≫ ((J'.sc (n + 1)).mapHomologyIso F).hom =
      ((J.sc (n + 1)).mapHomologyIso F).hom ≫ F.map (homologyMap b (n + 1))
    simpa only [] using (ShortComplex.mapHomologyIso_hom_naturality (F := F)
      (φ := (shortComplexFunctor C (.up ℤ) (n + 1)).map b))
  · change homologyMap mH (n + 1) ≫ exactConeHomologyTransport F ψ (n + 1) =
      exactConeHomologyTransport F φ (n + 1) ≫ F.map (homologyMap m (n + 1))
    exact exactConeHomologyTransport_source F φ ψ a b h (n + 1)

end CochainComplex.NativeConeSequence
