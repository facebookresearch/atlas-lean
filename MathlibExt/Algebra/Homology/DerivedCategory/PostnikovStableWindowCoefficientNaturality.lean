/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.PostnikovCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovInfinityWindow
public import MathlibExt.Algebra.Homology.SpectralObject.StableWindowNaturality
public import MathlibExt.Algebra.Homology.SpectralObject.StableImageGradeNaturality
public import MathlibExt.Algebra.Homology.SpectralSequence.SupportedIntegerInfinityNaturality
public import MathlibExt.Algebra.Homology.SpectralObjectPageMap

/-!
# Coefficient naturality of the original Postnikov stable-window reader

The actual coefficient map commutes with the original finite-page
window chart and with its native lower and upper endpoint comparisons.
The same initial support earns the infinity-to-finite-page comparison.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open CategoryTheory.SpectralSequence CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Functor

universe uC vC wC uA vA wA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  {G G' : C ⥤ A} [G.Additive] [G'.Additive]

unseal Abelian.SpectralObject.spectralSequence in
/-- **Original finite-window coefficient square.** The constructed
page map at \((p,q)\) is the original spectral \(E\)-map on the four
cuts \(q-r+2,q,q+1,q+r-1\), after the existing native window charts.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovPageWindowIso_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom r hr).f (p, q) ≫
        (G'.nativeRightDerivedPostnikovPageWindowIso X r hr p q).hom =
      (G.nativeRightDerivedPostnikovPageWindowIso X r hr p q).hom ≫
        Abelian.SpectralObject.Hom.EMap (nativeRightDerivedPostnikovCoefficientMap τ X)
          (homOfLE (show ((q - r + 2 : ℤ) : EInt) ≤ (q : EInt) by simp; omega))
          (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))
          (homOfLE (show ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) by simp; omega))
          (p + q - 1) (p + q) (p + q + 1) (by omega) (by omega) := by
  have h := Abelian.SpectralObject.Hom.spectralSequencePageMap_f
    (nativeRightDerivedPostnikovCoefficientMap τ X) Abelian.SpectralObject.coreE₂Cohomological
    r hr (p, q)
  simpa only [nativeRightDerivedPostnikovCoefficientSpectralSequenceMap,
    Abelian.SpectralObject.Hom.nativeSpectralSequenceMap_hom,
    nativeRightDerivedPostnikovPageWindowIso, Abelian.SpectralObject.Hom.pageMapComponent] using h

/-- **Stable-window coefficient square.** For \(p\ge0\) and
\(q\ge a\), the original finite page at the diagonal bound maps to
the full stable interval naturally in the coefficient functor.
The outside zero intervals are earned from the same input support.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovStableWindowIso_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom
        (2 + ((p + q - a).toNat : ℤ)) (by omega)).f (p, q) ≫
        (G'.nativeRightDerivedPostnikovStableWindowIso X a p q hp hq).hom =
      (G.nativeRightDerivedPostnikovStableWindowIso X a p q hp hq).hom ≫
        Abelian.SpectralObject.Hom.EMap (nativeRightDerivedPostnikovCoefficientMap τ X)
          (homOfLE (show (⊥ : EInt) ≤ (q : EInt) from bot_le))
          (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))
          (homOfLE (show ((q + 1 : ℤ) : EInt) ≤ (⊤ : EInt) from le_top))
          (p + q - 1) (p + q) (p + q + 1) (by omega) (by omega) := by
  let r : ℤ := 2 + ((p + q - a).toNat : ℤ)
  let Y := G.nativeRightDerivedPostnikovSpectralObject X
  let Z := G'.nativeRightDerivedPostnikovSpectralObject X
  have hli : ((q - r + 2 : ℤ) : EInt) ≤ (q : EInt) := by simp; dsimp only [r]; omega
  have hij : (q : EInt) ≤ ((q + 1 : ℤ) : EInt) := by simp
  have hju : ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) := by
    simp; dsimp only [r]; omega
  have hLY : IsZero ((Y.H (p + q + 1)).obj
      (ComposableArrows.mk₁ (homOfLE (show (⊥ : EInt) ≤
        ((q - r + 2 : ℤ) : EInt) from bot_le)))) :=
    G.nativeRightDerivedPostnikov_H_isZero_of_upper_le X a
      (⊥ : EInt) ((q - r + 2 : ℤ) : EInt) bot_le (by simp; dsimp only [r]; omega) (p + q + 1)
  have hLZ : IsZero ((Z.H (p + q + 1)).obj
      (ComposableArrows.mk₁ (homOfLE (show (⊥ : EInt) ≤
        ((q - r + 2 : ℤ) : EInt) from bot_le)))) :=
    G'.nativeRightDerivedPostnikov_H_isZero_of_upper_le X a
      (⊥ : EInt) ((q - r + 2 : ℤ) : EInt) bot_le (by simp; dsimp only [r]; omega) (p + q + 1)
  have hUY : IsZero ((Y.H (p + q - 1)).obj
      (ComposableArrows.mk₁ (homOfLE (show ((q + r - 1 : ℤ) : EInt) ≤
        (⊤ : EInt) from le_top)))) :=
    G.nativeRightDerivedPostnikov_H_isZero_of_degree_lt X
      ((q + r - 1 : ℤ) : EInt) (⊤ : EInt) le_top (p + q - 1) (by simp; dsimp only [r]; omega)
  have hUZ : IsZero ((Z.H (p + q - 1)).obj
      (ComposableArrows.mk₁ (homOfLE (show ((q + r - 1 : ℤ) : EInt) ≤
        (⊤ : EInt) from le_top)))) :=
    G'.nativeRightDerivedPostnikov_H_isZero_of_degree_lt X
      ((q + r - 1 : ℤ) : EInt) (⊤ : EInt) le_top (p + q - 1) (by simp; dsimp only [r]; omega)
  have h₀ := nativeRightDerivedPostnikovPageWindowIso_coefficient_naturality
    τ X r (by dsimp only [r]; omega) p q
  have h₁ := Abelian.SpectralObject.stableWindowIntervalIso_naturality
    (nativeRightDerivedPostnikovCoefficientMap τ X) (p + q) hli hij hju hLY hUY hLZ hUZ
  change ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom r
      (by dsimp only [r]; omega)).f (p, q) ≫
      ((G'.nativeRightDerivedPostnikovPageWindowIso X r
        (by dsimp only [r]; omega) p q).hom ≫
        (Z.stableWindowIntervalIso (p + q) hli hij hju hLZ hUZ).hom) =
    ((G.nativeRightDerivedPostnikovPageWindowIso X r
      (by dsimp only [r]; omega) p q).hom ≫
      (Y.stableWindowIntervalIso (p + q) hli hij hju hLY hUY).hom) ≫
      Abelian.SpectralObject.Hom.EMap (nativeRightDerivedPostnikovCoefficientMap τ X)
        (homOfLE (show (⊥ : EInt) ≤ (q : EInt) from bot_le)) (homOfLE hij)
        (homOfLE (show ((q + 1 : ℤ) : EInt) ≤ (⊤ : EInt) from le_top))
        (p + q - 1) (p + q) (p + q + 1) (by omega) (by omega)
  calc
    _ = (((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom r
        (by dsimp only [r]; omega)).f (p, q) ≫
        (G'.nativeRightDerivedPostnikovPageWindowIso X r (by dsimp only [r]; omega) p q).hom) ≫
        (Z.stableWindowIntervalIso (p + q) hli hij hju hLZ hUZ).hom := by
      simp only [Category.assoc]
    _ = ((G.nativeRightDerivedPostnikovPageWindowIso X r (by dsimp only [r]; omega) p q).hom ≫
        Abelian.SpectralObject.Hom.EMap (nativeRightDerivedPostnikovCoefficientMap τ X)
          (homOfLE hli) (homOfLE hij) (homOfLE hju)
          (p + q - 1) (p + q) (p + q + 1) (by omega) (by omega)) ≫
        (Z.stableWindowIntervalIso (p + q) hli hij hju hLZ hUZ).hom := by rw [h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

section Infinity

variable [LocallySmall.{vA} A] [WellPowered.{vA} A]
  [HasWidePullbacks.{vA} A] [HasCoproducts.{vA} A]

/-- **Original infinity-to-finite-page coefficient square.** The
input's lower support earns the actual zero tails, so the existing
infinity comparison commutes with the same coefficient sequence map.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovInfinityPageIso_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    nativeInfinityMap (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X) (p, q) ≫
        (G'.nativeRightDerivedPostnikovInfinityPageIso X a p q hp hq).hom =
      (G.nativeRightDerivedPostnikovInfinityPageIso X a p q hp hq).hom ≫
        ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom
          (2 + ((p + q - a).toNat : ℤ)) (by omega)).f (p, q) := by
  exact supportedIntegerInfinityIso_naturality
    (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X) a
    (fun i hi => G.nativeRightDerivedPostnikov_initial_negative X i.1 i.2 hi)
    (fun j hj => G.nativeRightDerivedPostnikov_initial_below X a j.1 j.2 hj)
    (fun i hi => G'.nativeRightDerivedPostnikov_initial_negative X i.1 i.2 hi)
    (fun j hj => G'.nativeRightDerivedPostnikov_initial_below X a j.1 j.2 hj) p q hp hq

/-- **Original infinity-to-stable-interval coefficient square.** The
genuine infinity map commutes with the same full stable interval reader
through the earned finite-page and endpoint comparisons.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovInfinityStableIso_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    nativeInfinityMap (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X) (p, q) ≫
        (G'.nativeRightDerivedPostnikovInfinityStableIso X a p q hp hq).hom =
      (G.nativeRightDerivedPostnikovInfinityStableIso X a p q hp hq).hom ≫
        Abelian.SpectralObject.Hom.EMap (nativeRightDerivedPostnikovCoefficientMap τ X)
          (homOfLE (show (⊥ : EInt) ≤ (q : EInt) from bot_le))
          (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))
          (homOfLE (show ((q + 1 : ℤ) : EInt) ≤ (⊤ : EInt) from le_top))
          (p + q - 1) (p + q) (p + q + 1) (by omega) (by omega) := by
  have h₀ := nativeRightDerivedPostnikovInfinityPageIso_coefficient_naturality τ X a p q hp hq
  have h₁ := nativeRightDerivedPostnikovStableWindowIso_coefficient_naturality τ X a p q hp hq
  unfold nativeRightDerivedPostnikovInfinityStableIso
  simp only [Iso.trans_hom]
  calc
    _ = (nativeInfinityMap (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X) (p, q) ≫
        (G'.nativeRightDerivedPostnikovInfinityPageIso X a p q hp hq).hom) ≫
        (G'.nativeRightDerivedPostnikovStableWindowIso X a p q hp hq).hom := by
      simp only [Category.assoc]
    _ = ((G.nativeRightDerivedPostnikovInfinityPageIso X a p q hp hq).hom ≫
        ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom
          (2 + ((p + q - a).toNat : ℤ)) (by omega)).f (p, q)) ≫
        (G'.nativeRightDerivedPostnikovStableWindowIso X a p q hp hq).hom := by rw [h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

/-- **Original infinity image-grade coefficient square.** The
existing comparison to the ordered image quotient commutes with the
genuine infinity map and the induced image-grade coefficient map.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovInfinityImageGradeIso_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    nativeInfinityMap (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X) (p, q) ≫
        (G'.nativeRightDerivedPostnikovInfinityImageGradeIso X a p q hp hq).hom =
      (G.nativeRightDerivedPostnikovInfinityImageGradeIso X a p q hp hq).hom ≫
        Abelian.SpectralObject.stableIntervalImageGradeMap
          (nativeRightDerivedPostnikovCoefficientMap τ X) (p + q)
          (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp) := by
  have h₀ := nativeRightDerivedPostnikovInfinityStableIso_coefficient_naturality τ X a p q hp hq
  have h₁ := Abelian.SpectralObject.stableIntervalImageCokernelIso_coefficient_naturality
    (nativeRightDerivedPostnikovCoefficientMap τ X) (p + q)
    (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)
  unfold nativeRightDerivedPostnikovInfinityImageGradeIso
  simp only [Iso.trans_hom]
  calc
    _ = (nativeInfinityMap (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X) (p, q) ≫
        (G'.nativeRightDerivedPostnikovInfinityStableIso X a p q hp hq).hom) ≫
        ((G'.nativeRightDerivedPostnikovSpectralObject X).stableIntervalImageCokernelIso
          (p + q) (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)).hom := by
      simp only [Category.assoc]
    _ = ((G.nativeRightDerivedPostnikovInfinityStableIso X a p q hp hq).hom ≫
        Abelian.SpectralObject.Hom.EMap (nativeRightDerivedPostnikovCoefficientMap τ X)
          (homOfLE (show (⊥ : EInt) ≤ (q : EInt) from bot_le))
          (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))
          (homOfLE (show ((q + 1 : ℤ) : EInt) ≤ (⊤ : EInt) from le_top))
          (p + q - 1) (p + q) (p + q + 1) (by omega) (by omega)) ≫
        ((G'.nativeRightDerivedPostnikovSpectralObject X).stableIntervalImageCokernelIso
          (p + q) (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)).hom := by rw [h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

end Infinity

end CategoryTheory.Functor
