/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyResidualSurjection

/-!
# Actual primary projection of the joint homology cokernel

Projection to the original left target coordinate descends from the joint
cokernel to the left homology cokernel. It is surjective by original left
coordinate representatives and kills the actual right-coordinate class map.
Primary zero means one local left homology lift; no global left surjectivity,
left cycle-lifting family, or expected residual isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uE vE wE uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  {A : Type uA} [Ring A]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {X Y : C} (r : Retract X Y)
  (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)

/-- **The actual joint cokernel projects to the original left homology cokernel.**
For coefficient ring `A`, actual `F:C→D`, `G:C→E`, native `r:X ⊂ Y`, and
original `S,m`, native product projection sends each joint image into the actual left image.

Source: native quotient mapping on the actual product projection and original image witnesses.
-/
def jointExactHomologyPrimaryProjection :
    (((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range) →ₗ[A]
    ((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ⧸
      (exactCoefficientHomologyLinearMap F r S m).range) :=
  (jointExactHomologyLinearMap F G r S m).range.mapQ _
    (LinearMap.fst A _ _) (by
      rintro p ⟨h, rfl⟩
      exact ⟨h, rfl⟩)

/-- **The actual primary projection retains each original left target class.**
For coefficient ring `A`, actual `F,G,r,S,m,p`, its value on the joint class
of `p` is the original left class of `p.1` modulo the actual left comparison image.

Source: native product projection and actual quotient-map representatives.
-/
theorem jointExactHomologyPrimaryProjection_mk
    (p : (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :
    jointExactHomologyPrimaryProjection F G r S m (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk p.1 := rfl

/-- **The actual primary projection is onto the original left homology cokernel.**
For coefficient ring `A`, actual `F,G,r,S,m`, a left target representative `x`
has the actual joint cokernel preimage `[(x,0)]`, with no source lifting premise.

Source: native left quotient representatives and original zero-right-coordinate pairs.
-/
theorem jointExactHomologyPrimaryProjection_surjective :
    Function.Surjective (jointExactHomologyPrimaryProjection F G r S m) := by
  intro q
  obtain ⟨x, hx⟩ := (exactCoefficientHomologyLinearMap F r S m).range.mkQ_surjective q
  exact ⟨Submodule.Quotient.mk (x, 0), hx⟩

/-- **Primary zero of an actual joint target class is a local original left lift.**
For coefficient ring `A`, actual `F,G,r,S,m,p`, zero means a source homology
vector has the one left coordinate `F_H(h)=p.1`; no global left surjectivity follows.

Source: native original left image-quotient zero criterion.
-/
theorem jointExactHomologyPrimaryProjection_zero_iff
    (p : (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :
    jointExactHomologyPrimaryProjection F G r S m (Submodule.Quotient.mk p) = 0 ↔
      ∃ h : (coefficientHomologyFunctor r m).obj S,
        exactCoefficientHomologyLinearMap F r S m h = p.1 := by
  rw [jointExactHomologyPrimaryProjection_mk, Submodule.Quotient.mk_eq_zero]
  rfl

/-- **The actual primary projection kills every original right-coordinate joint class.**
For coefficient ring `A`, actual `F,G,r,S,m,y`, the pair `(0,y)` projects to
the zero class of the original left target, before any global left lift is available.

Source: actual right-coordinate class map and native primary quotient representative.
-/
theorem jointExactHomologyPrimaryProjection_right
    (y : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :
    jointExactHomologyPrimaryProjection F G r S m (jointExactHomologyRightClassMap F G r S m y) =
      0 := by
  change (exactCoefficientHomologyLinearMap F r S m).range.mkQ 0 = 0
  exact map_zero _

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
