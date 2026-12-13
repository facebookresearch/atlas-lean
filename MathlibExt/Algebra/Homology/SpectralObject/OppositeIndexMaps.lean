/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.OppositeDifferential

/-!
# Opposite interval-homology maps of index diagrams

Opposite interval charts commute with index diagrams and their reversals.
The index preorder determines each reversed map by its endpoints.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC uI

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} [Preorder I]

private theorem intervalIso_eq_left {i₀ i₁ i₂ i₃ : I}
    (a : i₀ ⟶ i₁) (b : i₁ ⟶ i₂) (c : i₂ ⟶ i₃)
    (n₀ n₁ n₂ : ℤ) (h₀₁ : n₀ + 1 = n₁) (h₁₂ : n₁ + 1 = n₂)
    (X : SpectralObject C I) :
    (ShortComplex.π₁ : ShortComplex Cᵒᵖ ⥤ Cᵒᵖ).mapIso
        (opShortComplexIso a b c n₀ n₁ n₂ h₀₁ h₁₂ X) = opIntervalIso X a n₂ := by
  unfold opShortComplexIso opIntervalIso
  rw [eqToIso_map]

private theorem intervalIso_eq_right {i₀ i₁ i₂ i₃ : I}
    (a : i₀ ⟶ i₁) (b : i₁ ⟶ i₂) (c : i₂ ⟶ i₃)
    (n₀ n₁ n₂ : ℤ) (h₀₁ : n₀ + 1 = n₁) (h₁₂ : n₁ + 1 = n₂)
    (X : SpectralObject C I) :
    (ShortComplex.π₃ : ShortComplex Cᵒᵖ ⥤ Cᵒᵖ).mapIso
        (opShortComplexIso a b c n₀ n₁ n₂ h₀₁ h₁₂ X) = opIntervalIso X c n₀ := by
  unfold opShortComplexIso opIntervalIso
  rw [eqToIso_map]

private theorem interval_naturality_any_reverse (X : SpectralObject C I)
    {i j i' j' : I} (f : i ⟶ j) (g : i' ⟶ j') (α : mk₁ f ⟶ mk₁ g)
    (β : mk₁ ((orderDualEquivalence I).inverse.map g.op) ⟶
      mk₁ ((orderDualEquivalence I).inverse.map f.op)) (n : ℤ) :
    (X.op.H (-n)).map β ≫ (opIntervalIso X f n).hom =
      (opIntervalIso X g n).hom ≫ ((X.H n).map α).op := by
  have h := opIntervalIso_naturality X f g α n
  have hb : β = homMk₁ ((orderDualEquivalence I).inverse.map (α.app 1).op)
      ((orderDualEquivalence I).inverse.map (α.app 0).op) (Subsingleton.elim _ _) := by
    apply NatTrans.ext
    funext k
    exact Subsingleton.elim _ _
  rw [hb]
  exact h

section IndexDiagrams

variable {i₀ i₁ i₂ i₃ j₀ j₁ j₂ j₃ : I}
  (f₁ : i₀ ⟶ i₁) (f₂ : i₁ ⟶ i₂) (f₃ : i₂ ⟶ i₃)
  (g₁ : j₀ ⟶ j₁) (g₂ : j₁ ⟶ j₂) (g₃ : j₂ ⟶ j₃)
  (α : mk₃ f₁ f₂ f₃ ⟶ mk₃ g₁ g₂ g₃)
  (β : mk₃ ((orderDualEquivalence I).inverse.map g₃.op)
      ((orderDualEquivalence I).inverse.map g₂.op)
      ((orderDualEquivalence I).inverse.map g₁.op) ⟶
    mk₃ ((orderDualEquivalence I).inverse.map f₃.op)
      ((orderDualEquivalence I).inverse.map f₂.op)
      ((orderDualEquivalence I).inverse.map f₁.op))
  (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂)

private theorem definingComplex_naturality (X : SpectralObject C I) :
    X.op.shortComplexMap ((orderDualEquivalence I).inverse.map g₃.op)
        ((orderDualEquivalence I).inverse.map g₂.op)
        ((orderDualEquivalence I).inverse.map g₁.op)
        ((orderDualEquivalence I).inverse.map f₃.op)
        ((orderDualEquivalence I).inverse.map f₂.op)
        ((orderDualEquivalence I).inverse.map f₁.op) β
        (-n₂) (-n₁) (-n₀) (by omega) (by omega) ≫
          (opShortComplexIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X).hom =
      (opShortComplexIso g₁ g₂ g₃ n₀ n₁ n₂ hn₁ hn₂ X).hom ≫
        ShortComplex.opMap (X.shortComplexMap f₁ f₂ f₃ g₁ g₂ g₃ α n₀ n₁ n₂ hn₁ hn₂) := by
  let ef := opShortComplexIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X
  let eg := opShortComplexIso g₁ g₂ g₃ n₀ n₁ n₂ hn₁ hn₂ X
  apply ShortComplex.Hom.ext
  · have hf : ef.hom.τ₁ = (opIntervalIso X f₁ n₂).hom := by
      change ((ShortComplex.π₁ : ShortComplex Cᵒᵖ ⥤ Cᵒᵖ).mapIso ef).hom = _
      rw [intervalIso_eq_left]
    have hg : eg.hom.τ₁ = (opIntervalIso X g₁ n₂).hom := by
      change ((ShortComplex.π₁ : ShortComplex Cᵒᵖ ⥤ Cᵒᵖ).mapIso eg).hom = _
      rw [intervalIso_eq_left]
    change (X.op.H (-n₂)).map (homMk₁ (β.app 2) (β.app 3) (naturality' β 2 3)) ≫ ef.hom.τ₁ =
      eg.hom.τ₁ ≫ ((X.H n₂).map (homMk₁ (α.app 0) (α.app 1) (naturality' α 0 1))).op
    rw [hf, hg]
    exact interval_naturality_any_reverse X f₁ g₁ _ _ n₂
  · have hf : ef.hom.τ₂ = (opIntervalIso X f₂ n₁).hom := by
      change ((ShortComplex.π₂ : ShortComplex Cᵒᵖ ⥤ Cᵒᵖ).mapIso ef).hom = _
      rw [opIntervalIso_eq_mid]
    have hg : eg.hom.τ₂ = (opIntervalIso X g₂ n₁).hom := by
      change ((ShortComplex.π₂ : ShortComplex Cᵒᵖ ⥤ Cᵒᵖ).mapIso eg).hom = _
      rw [opIntervalIso_eq_mid]
    change (X.op.H (-n₁)).map (homMk₁ (β.app 1) (β.app 2) (naturality' β 1 2)) ≫ ef.hom.τ₂ =
      eg.hom.τ₂ ≫ ((X.H n₁).map (homMk₁ (α.app 1) (α.app 2) (naturality' α 1 2))).op
    rw [hf, hg]
    exact interval_naturality_any_reverse X f₂ g₂ _ _ n₁
  · have hf : ef.hom.τ₃ = (opIntervalIso X f₃ n₀).hom := by
      change ((ShortComplex.π₃ : ShortComplex Cᵒᵖ ⥤ Cᵒᵖ).mapIso ef).hom = _
      rw [intervalIso_eq_right]
    have hg : eg.hom.τ₃ = (opIntervalIso X g₃ n₀).hom := by
      change ((ShortComplex.π₃ : ShortComplex Cᵒᵖ ⥤ Cᵒᵖ).mapIso eg).hom = _
      rw [intervalIso_eq_right]
    change (X.op.H (-n₀)).map (homMk₁ (β.app 0) (β.app 1) (naturality' β 0 1)) ≫ ef.hom.τ₃ =
      eg.hom.τ₃ ≫ ((X.H n₀).map (homMk₁ (α.app 2) (α.app 3) (naturality' α 2 3))).op
    rw [hf, hg]
    exact interval_naturality_any_reverse X f₃ g₃ _ _ n₀

/-- The canonical opposite interval-homology chart intertwines the actual
original index diagram and every reversed diagram with the same endpoints. -/
@[reassoc]
theorem op_map (X : SpectralObject C I) :
    X.op.map ((orderDualEquivalence I).inverse.map g₃.op)
        ((orderDualEquivalence I).inverse.map g₂.op)
        ((orderDualEquivalence I).inverse.map g₁.op)
        ((orderDualEquivalence I).inverse.map f₃.op)
        ((orderDualEquivalence I).inverse.map f₂.op)
        ((orderDualEquivalence I).inverse.map f₁.op) β
        (-n₂) (-n₁) (-n₀) (by omega) (by omega) ≫
          (opEIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X).hom =
      (opEIso g₁ g₂ g₃ n₀ n₁ n₂ hn₁ hn₂ X).hom ≫
        (X.map f₁ f₂ f₃ g₁ g₂ g₃ α n₀ n₁ n₂ hn₁ hn₂).op := by
  have h := (ShortComplex.homologyFunctor Cᵒᵖ).congr_map
    (definingComplex_naturality f₁ f₂ f₃ g₁ g₂ g₃ α β n₀ n₁ n₂ hn₁ hn₂ X)
  simp only [Functor.map_comp] at h
  change ShortComplex.homologyMap _ ≫
      ((ShortComplex.homologyFunctor Cᵒᵖ).map _ ≫
        (X.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).homologyOpIso.hom) =
    ((ShortComplex.homologyFunctor Cᵒᵖ).map _ ≫
        (X.shortComplex g₁ g₂ g₃ n₀ n₁ n₂ hn₁ hn₂).homologyOpIso.hom) ≫
      (ShortComplex.homologyMap _).op
  rw [← Category.assoc, h, Category.assoc,
    ShortComplex.homologyOpIso_hom_naturality, ← Category.assoc]

end IndexDiagrams

section Enlargements

variable (i₀ i₁ i₂ i₃ i₄ : I)
  (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃) (h₃₄ : i₃ ≤ i₄)
  (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂)

/-- Reversing an original left-endpoint enlargement gives the actual
right-endpoint enlargement through the canonical opposite interval charts. -/
@[reassoc]
theorem op_mapFourδ₁Toδ₀' (X : SpectralObject C I) :
    X.op.mapFourδ₄Toδ₃' (i₄ : Iᵒᵈ) (i₃ : Iᵒᵈ) (i₂ : Iᵒᵈ) (i₁ : Iᵒᵈ) (i₀ : Iᵒᵈ)
        h₃₄ h₂₃ h₁₂ h₀₁ (-n₂) (-n₁) (-n₀) (by omega) (by omega) ≫
          (opEIso (homOfLE (h₀₁.trans h₁₂)) (homOfLE h₂₃) (homOfLE h₃₄)
            n₀ n₁ n₂ hn₁ hn₂ X).hom =
      (opEIso (homOfLE h₁₂) (homOfLE h₂₃) (homOfLE h₃₄) n₀ n₁ n₂ hn₁ hn₂ X).hom ≫
        (X.mapFourδ₁Toδ₀' i₀ i₁ i₂ i₃ i₄ h₀₁ h₁₂ h₂₃ h₃₄ n₀ n₁ n₂ hn₁ hn₂).op := by
  simpa only [mapFourδ₁Toδ₀', mapFourδ₄Toδ₃'] using
    op_map (homOfLE (h₀₁.trans h₁₂)) (homOfLE h₂₃) (homOfLE h₃₄)
      (homOfLE h₁₂) (homOfLE h₂₃) (homOfLE h₃₄)
      (fourδ₁Toδ₀' i₀ i₁ i₂ i₃ i₄ h₀₁ h₁₂ h₂₃ h₃₄)
      (fourδ₄Toδ₃' (i₄ : Iᵒᵈ) (i₃ : Iᵒᵈ) (i₂ : Iᵒᵈ) (i₁ : Iᵒᵈ) (i₀ : Iᵒᵈ)
        h₃₄ h₂₃ h₁₂ h₀₁) n₀ n₁ n₂ hn₁ hn₂ X

/-- Reversing an original right-endpoint enlargement gives the original
left-endpoint enlargement on the opposite interval-homology objects. -/
@[reassoc]
theorem op_mapFourδ₄Toδ₃' (X : SpectralObject C I) :
    X.op.mapFourδ₁Toδ₀' (i₄ : Iᵒᵈ) (i₃ : Iᵒᵈ) (i₂ : Iᵒᵈ) (i₁ : Iᵒᵈ) (i₀ : Iᵒᵈ)
        h₃₄ h₂₃ h₁₂ h₀₁ (-n₂) (-n₁) (-n₀) (by omega) (by omega) ≫
          (opEIso (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
            n₀ n₁ n₂ hn₁ hn₂ X).hom =
      (opEIso (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE (h₂₃.trans h₃₄))
          n₀ n₁ n₂ hn₁ hn₂ X).hom ≫
        (X.mapFourδ₄Toδ₃' i₀ i₁ i₂ i₃ i₄ h₀₁ h₁₂ h₂₃ h₃₄ n₀ n₁ n₂ hn₁ hn₂).op := by
  simpa only [mapFourδ₁Toδ₀', mapFourδ₄Toδ₃'] using
    op_map (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
      (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE (h₂₃.trans h₃₄))
      (fourδ₄Toδ₃' i₀ i₁ i₂ i₃ i₄ h₀₁ h₁₂ h₂₃ h₃₄)
      (fourδ₁Toδ₀' (i₄ : Iᵒᵈ) (i₃ : Iᵒᵈ) (i₂ : Iᵒᵈ) (i₁ : Iᵒᵈ) (i₀ : Iᵒᵈ)
        h₃₄ h₂₃ h₁₂ h₀₁) n₀ n₁ n₂ hn₁ hn₂ X

end Enlargements

end CategoryTheory.Abelian.SpectralObject
