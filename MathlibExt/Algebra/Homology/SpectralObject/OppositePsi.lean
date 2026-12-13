/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.OppositeDifferential

/-!
# Opposite interval boundaries and differentials

Opposite cycle/opcycle charts exchange `toCycles` and `fromOpcycles`.
Thus `Ψ` and the interval-homology differential become their opposites,
with no additional scalar sign.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC uI

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} [Preorder I]

section IntervalMaps

variable {i₀ i₁ i₂ i₃ : I} (f₁ : i₀ ⟶ i₁) (f₂ : i₁ ⟶ i₂) (f₃ : i₂ ⟶ i₃)
  (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂)

/-- The reversed opcycle chart exchanges the original cycle projection
with the reversed opcycle inclusion at the same composite interval. -/
@[reassoc]
theorem op_fromOpcycles (X : SpectralObject C I) (f₁₂ : i₀ ⟶ i₂) (h₁₂ : f₁ ≫ f₂ = f₁₂) :
    (opOpcyclesIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X).hom ≫
        (X.toCycles f₁ f₂ f₁₂ h₁₂ n₁).op =
      X.op.fromOpcycles ((orderDualEquivalence I).inverse.map f₂.op)
          ((orderDualEquivalence I).inverse.map f₁.op)
          ((orderDualEquivalence I).inverse.map f₁₂.op) (Subsingleton.elim _ _) (-n₁) ≫
        (opIntervalIso X f₁₂ n₁).hom := by
  let α := twoδ₁Toδ₀ f₁ f₂ f₁₂ h₁₂
  let a := (orderDualEquivalence I).inverse.map f₂.op
  let b := (orderDualEquivalence I).inverse.map f₁.op
  let ab := (orderDualEquivalence I).inverse.map f₁₂.op
  have ha : a ≫ b = ab := Subsingleton.elim _ _
  have h := opIntervalIso_naturality X f₁₂ f₂ α n₁
  have hb : homMk₁ ((orderDualEquivalence I).inverse.map (α.app 1).op)
      ((orderDualEquivalence I).inverse.map (α.app 0).op) (Subsingleton.elim _ _) =
        twoδ₂Toδ₁ a b ab ha := by
    apply NatTrans.ext
    funext k
    exact Subsingleton.elim _ _
  rw [hb] at h
  apply (cancel_epi (X.op.pOpcycles a b (-n₁))).1
  calc
    _ = (opIntervalIso X f₂ n₁).hom ≫ (X.iCycles f₁ f₂ n₁).op ≫
        (X.toCycles f₁ f₂ f₁₂ h₁₂ n₁).op := by
      rw [← Category.assoc, p_opOpcyclesIso, Category.assoc]
    _ = (opIntervalIso X f₂ n₁).hom ≫ ((X.H n₁).map α).op := by
      rw [← op_comp, X.toCycles_i]
    _ = X.op.pOpcycles a b (-n₁) ≫ X.op.fromOpcycles a b ab ha (-n₁) ≫
        (opIntervalIso X f₁₂ n₁).hom := by
      rw [← Category.assoc, X.op.p_fromOpcycles]
      exact h.symm

/-- The reversed cycle chart exchanges the original opcycle inclusion
with the reversed cycle projection at the same composite interval. -/
@[reassoc]
theorem op_toCycles (X : SpectralObject C I) (f₂₃ : i₁ ⟶ i₃) (h₂₃ : f₂ ≫ f₃ = f₂₃) :
    X.op.toCycles ((orderDualEquivalence I).inverse.map f₃.op)
        ((orderDualEquivalence I).inverse.map f₂.op)
        ((orderDualEquivalence I).inverse.map f₂₃.op) (Subsingleton.elim _ _) (-n₁) ≫
          (opCyclesIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X).hom =
      (opIntervalIso X f₂₃ n₁).hom ≫ (X.fromOpcycles f₂ f₃ f₂₃ h₂₃ n₁).op := by
  let α := twoδ₂Toδ₁ f₂ f₃ f₂₃ h₂₃
  let a := (orderDualEquivalence I).inverse.map f₃.op
  let b := (orderDualEquivalence I).inverse.map f₂.op
  let ab := (orderDualEquivalence I).inverse.map f₂₃.op
  have ha : a ≫ b = ab := Subsingleton.elim _ _
  have h := opIntervalIso_naturality X f₂ f₂₃ α n₁
  have hb : homMk₁ ((orderDualEquivalence I).inverse.map (α.app 1).op)
      ((orderDualEquivalence I).inverse.map (α.app 0).op) (Subsingleton.elim _ _) =
        twoδ₁Toδ₀ a b ab ha := by
    apply NatTrans.ext
    funext k
    exact Subsingleton.elim _ _
  rw [hb] at h
  apply (cancel_mono (X.pOpcycles f₂ f₃ n₁).op).1
  calc
    _ = X.op.toCycles a b ab ha (-n₁) ≫ X.op.iCycles a b (-n₁) ≫
        (opIntervalIso X f₂ n₁).hom := by
      rw [Category.assoc, opCyclesIso_i]
    _ = (X.op.H (-n₁)).map (twoδ₁Toδ₀ a b ab ha) ≫
        (opIntervalIso X f₂ n₁).hom := by rw [← Category.assoc, X.op.toCycles_i]
    _ = (opIntervalIso X f₂₃ n₁).hom ≫ ((X.H n₁).map α).op := h
    _ = (opIntervalIso X f₂₃ n₁).hom ≫ (X.fromOpcycles f₂ f₃ f₂₃ h₂₃ n₁).op ≫
        (X.pOpcycles f₂ f₃ n₁).op := by rw [← op_comp, X.p_fromOpcycles]

end IntervalMaps

section Differentials

variable {i₀ i₁ i₂ i₃ i₄ i₅ : I}
  (f₁ : i₀ ⟶ i₁) (f₂ : i₁ ⟶ i₂) (f₃ : i₂ ⟶ i₃)
  (f₄ : i₃ ⟶ i₄) (f₅ : i₄ ⟶ i₅)
  (n₀ n₁ n₂ n₃ : ℤ) (hn₁ : n₀ + 1 = n₁)
  (hn₂ : n₁ + 1 = n₂) (hn₃ : n₂ + 1 = n₃)

/-- The canonical reversed interval map `Ψ` is the opposite original
map through the actual cycle and opcycle charts. -/
@[reassoc]
theorem op_Ψ (X : SpectralObject C I) :
    X.op.Ψ ((orderDualEquivalence I).inverse.map f₄.op)
        ((orderDualEquivalence I).inverse.map f₃.op)
        ((orderDualEquivalence I).inverse.map f₂.op) (-n₂) (-n₁) (by omega) ≫
          (opOpcyclesIso f₃ f₄ f₅ n₀ n₁ n₂ hn₁ hn₂ X).hom =
      (opCyclesIso f₁ f₂ f₃ n₁ n₂ n₃ hn₂ hn₃ X).hom ≫ (X.Ψ f₂ f₃ f₄ n₁ n₂ hn₂).op := by
  let a := (orderDualEquivalence I).inverse.map f₄.op
  let b := (orderDualEquivalence I).inverse.map f₃.op
  let c := (orderDualEquivalence I).inverse.map f₂.op
  let ab := (orderDualEquivalence I).inverse.map (f₃ ≫ f₄).op
  have hab : a ≫ b = ab := Subsingleton.elim _ _
  apply (cancel_mono (X.toCycles f₃ f₄ (f₃ ≫ f₄) rfl n₁).op).1
  calc
    _ = X.op.Ψ a b c (-n₂) (-n₁) (by omega) ≫
        X.op.fromOpcycles a b ab hab (-n₁) ≫ (opIntervalIso X (f₃ ≫ f₄) n₁).hom := by
      rw [Category.assoc, op_fromOpcycles]
    _ = X.op.iCycles b c (-n₂) ≫ X.op.δ ab c (-n₂) (-n₁) (by omega) ≫
        (opIntervalIso X (f₃ ≫ f₄) n₁).hom := by
      rw [← Category.assoc, X.op.Ψ_fromOpcycles, Category.assoc]
    _ = X.op.iCycles b c (-n₂) ≫ (opIntervalIso X f₂ n₂).hom ≫
        (X.δ f₂ (f₃ ≫ f₄) n₁ n₂ hn₂).op := by rw [opIntervalIso_δ]
    _ = (opCyclesIso f₁ f₂ f₃ n₁ n₂ n₃ hn₂ hn₃ X).hom ≫
        (X.pOpcycles f₂ f₃ n₂).op ≫ (X.δ f₂ (f₃ ≫ f₄) n₁ n₂ hn₂).op := by
      rw [← Category.assoc, ← opCyclesIso_i f₁ f₂ f₃ n₁ n₂ n₃ hn₂ hn₃ X, Category.assoc]
    _ = (opCyclesIso f₁ f₂ f₃ n₁ n₂ n₃ hn₂ hn₃ X).hom ≫ (X.Ψ f₂ f₃ f₄ n₁ n₂ hn₂).op ≫
        (X.toCycles f₃ f₄ (f₃ ≫ f₄) rfl n₁).op := by
      rw [← op_comp, ← op_comp, X.toCycles_Ψ]

/-- The actual reversed interval differential is the opposite original
differential under its canonical interval-homology charts. -/
@[reassoc]
theorem op_d (X : SpectralObject C I) :
    X.op.d ((orderDualEquivalence I).inverse.map f₅.op)
        ((orderDualEquivalence I).inverse.map f₄.op)
        ((orderDualEquivalence I).inverse.map f₃.op)
        ((orderDualEquivalence I).inverse.map f₂.op)
        ((orderDualEquivalence I).inverse.map f₁.op)
        (-n₃) (-n₂) (-n₁) (-n₀) (by omega) (by omega) (by omega) ≫
          (opEIso f₃ f₄ f₅ n₀ n₁ n₂ hn₁ hn₂ X).hom =
      (opEIso f₁ f₂ f₃ n₁ n₂ n₃ hn₂ hn₃ X).hom ≫
        (X.d f₁ f₂ f₃ f₄ f₅ n₀ n₁ n₂ n₃ hn₁ hn₂ hn₃).op := by
  apply (cancel_epi (X.op.πE ((orderDualEquivalence I).inverse.map f₃.op)
    ((orderDualEquivalence I).inverse.map f₂.op)
    ((orderDualEquivalence I).inverse.map f₁.op)
    (-n₃) (-n₂) (-n₁) (by omega) (by omega))).1
  apply (cancel_mono (X.πE f₃ f₄ f₅ n₀ n₁ n₂ hn₁ hn₂).op).1
  simp only [Category.assoc]
  rw [op_ιE f₃ f₄ f₅ n₀ n₁ n₂ hn₁ hn₂ X,
    reassoc_of% (X.op.πE_d_ιE
      ((orderDualEquivalence I).inverse.map f₅.op)
      ((orderDualEquivalence I).inverse.map f₄.op)
      ((orderDualEquivalence I).inverse.map f₃.op)
      ((orderDualEquivalence I).inverse.map f₂.op)
      ((orderDualEquivalence I).inverse.map f₁.op)
      (-n₃) (-n₂) (-n₁) (-n₀) (by omega) (by omega) (by omega)),
    reassoc_of% (op_πE f₁ f₂ f₃ n₁ n₂ n₃ hn₂ hn₃ X)]
  have h : (X.πE f₃ f₄ f₅ n₀ n₁ n₂ hn₁ hn₂ ≫
      X.d f₁ f₂ f₃ f₄ f₅ n₀ n₁ n₂ n₃ hn₁ hn₂ hn₃ ≫
        X.ιE f₁ f₂ f₃ n₁ n₂ n₃ hn₂ hn₃).op =
      (X.ιE f₁ f₂ f₃ n₁ n₂ n₃ hn₂ hn₃).op ≫
        (X.d f₁ f₂ f₃ f₄ f₅ n₀ n₁ n₂ n₃ hn₁ hn₂ hn₃).op ≫
        (X.πE f₃ f₄ f₅ n₀ n₁ n₂ hn₁ hn₂).op := by simp only [op_comp, Category.assoc]
  rw [← h, X.πE_d_ιE]
  exact op_Ψ f₁ f₂ f₃ f₄ f₅ n₀ n₁ n₂ n₃ hn₁ hn₂ hn₃ X

end Differentials

end CategoryTheory.Abelian.SpectralObject
