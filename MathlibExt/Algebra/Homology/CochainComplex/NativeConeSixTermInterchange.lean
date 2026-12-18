/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeSixTermCoefficientMaps
public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeSixTermExactNaturality
public meta import Lean.Elab.Tactic.Omega

/-!
# Original source squares and arbitrary exact coefficients interchange

The actual coefficient morphism of mapped-cone six-term sequences commutes
with the native morphism of an arbitrary original strict source square.
The proof retains the earned sequence comparisons and uses naturality of
the existing native right-whiskering functor on the original sequence.

No endpoint map, coefficient or cone map is assumed invertible. The original
integer index and independent category worlds remain unchanged.

Source: native whiskering and actual exact cone-sequence source naturality.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex.NativeConeSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {I J I' J' : CochainComplex C ℤ}

private theorem imageCoefficientSourceSquare {S T : ComposableArrows C 5}
    (u : S ⟶ T) (τ : F ⟶ G) :
    Functor.whiskerLeft S τ ≫ (G.mapComposableArrows 5).map u =
      (F.mapComposableArrows 5).map u ≫ Functor.whiskerLeft T τ :=
  (((Functor.whiskeringRight (Fin 6) C D).map τ).naturality u).symm

/-- **Actual strict source maps and arbitrary exact-coefficient sequence maps interchange.**

For independently universe-indexed abelian `C,D`, exact additive `F,G`,
arbitrary `τ : F ⟶ G`, original `φ,ψ,a,b` with `φ ≫ b = a ≫ ψ`, and integer
`n`, the coefficient map of the `φ` sequence followed by the `G` source map
equals the `F` source map followed by the coefficient map of the `ψ` sequence.
All maps are the actual native cone homology maps characterized earlier.
The equality follows from the earned original-target sequence comparisons
and native whiskering; no coefficient or source comparison is assumed Iso.

Source: actual source naturality and native image-coefficient naturality. -/
theorem exactConeSixTermCoefficientMap_source_interchange
    (τ : F ⟶ G) (φ : I ⟶ J) (ψ : I' ⟶ J') (a : I ⟶ I') (b : J ⟶ J')
    (h : φ ≫ b = a ≫ ψ) (n : ℤ) :
    exactConeSixTermCoefficientMap F G τ φ n ≫
        nativeConeSixTermSourceMap ((G.mapHomologicalComplex (.up ℤ)).map φ)
          ((G.mapHomologicalComplex (.up ℤ)).map ψ)
          ((G.mapHomologicalComplex (.up ℤ)).map a)
          ((G.mapHomologicalComplex (.up ℤ)).map b)
          (by rw [← Functor.map_comp, h, Functor.map_comp]) n =
      nativeConeSixTermSourceMap ((F.mapHomologicalComplex (.up ℤ)).map φ)
          ((F.mapHomologicalComplex (.up ℤ)).map ψ)
          ((F.mapHomologicalComplex (.up ℤ)).map a)
          ((F.mapHomologicalComplex (.up ℤ)).map b)
          (by rw [← Functor.map_comp, h, Functor.map_comp]) n ≫
        exactConeSixTermCoefficientMap F G τ ψ n := by
  let S := ComposableArrows.mk₅ (homologyMap φ n) (homologyMap (mappingCone.inr φ) n)
    ((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
      ((mappingCone.triangle φ).mor₃) n (n + 1) (by omega))
    (homologyMap φ (n + 1)) (homologyMap (mappingCone.inr φ) (n + 1))
  let T := ComposableArrows.mk₅ (homologyMap ψ n) (homologyMap (mappingCone.inr ψ) n)
    ((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
      ((mappingCone.triangle ψ).mor₃) n (n + 1) (by omega))
    (homologyMap ψ (n + 1)) (homologyMap (mappingCone.inr ψ) (n + 1))
  let u := nativeConeSixTermSourceMap φ ψ a b h n
  let HF := F.mapHomologicalComplex (.up ℤ)
  let HG := G.mapHomologicalComplex (.up ℤ)
  let f := nativeConeSixTermSourceMap (HF.map φ) (HF.map ψ) (HF.map a) (HF.map b)
    (by rw [← HF.map_comp, h, HF.map_comp]) n
  let g := nativeConeSixTermSourceMap (HG.map φ) (HG.map ψ) (HG.map a) (HG.map b)
    (by rw [← HG.map_comp, h, HG.map_comp]) n
  let eF := exactConeSixTermTransportIso F φ n
  let eF' := exactConeSixTermTransportIso F ψ n
  let eG := exactConeSixTermTransportIso G φ n
  let eG' := exactConeSixTermTransportIso G ψ n
  let tS := Functor.whiskerLeft S τ
  let tT := Functor.whiskerLeft T τ
  have hf : f ≫ eF'.hom = eF.hom ≫ (F.mapComposableArrows 5).map u :=
    exactConeSixTermTransportIso_source_naturality F φ ψ a b h n
  have hg : g ≫ eG'.hom = eG.hom ≫ (G.mapComposableArrows 5).map u :=
    exactConeSixTermTransportIso_source_naturality G φ ψ a b h n
  have himage : tS ≫ (G.mapComposableArrows 5).map u =
      (F.mapComposableArrows 5).map u ≫ tT := imageCoefficientSourceSquare F G u τ
  apply (cancel_mono eG'.hom).1
  change ((eF.hom ≫ tS ≫ eG.inv) ≫ g) ≫ eG'.hom =
    (f ≫ (eF'.hom ≫ tT ≫ eG'.inv)) ≫ eG'.hom
  calc
    _ = eF.hom ≫ tS ≫ (eG.inv ≫ (g ≫ eG'.hom)) := by simp only [Category.assoc]
    _ = eF.hom ≫ tS ≫ (eG.inv ≫ (eG.hom ≫ (G.mapComposableArrows 5).map u)) := by
      rw [hg]
    _ = eF.hom ≫ tS ≫ (G.mapComposableArrows 5).map u := by
      rw [Iso.inv_hom_id_assoc]
    _ = eF.hom ≫ ((F.mapComposableArrows 5).map u ≫ tT) := by rw [himage]
    _ = (f ≫ eF'.hom) ≫ tT := by rw [← Category.assoc, ← hf]
    _ = _ := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end CochainComplex.NativeConeSequence
