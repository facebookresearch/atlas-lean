/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.CoefficientSourceExtTargetLinear

/-!
# Original coefficient action in the binary Ext chart

For an additive homology- and projective-preserving coefficient functor $F$ between
abelian categories, the original supplied-model source action on
$\operatorname{Ext}^n(F(X),M_0\oplus M_1)$ is diagonal in the existing binary Ext chart.
Both coordinates are the original projections, and the inverse chart retains the
original two inclusions and their sum.

The same source action therefore commutes with every actual target matrix. Restricting
a target matrix to the two original projections describes its action coordinatewise,
without choosing a new Ext model or imposing a faithfulness condition.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian

universe w u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {F : C ⥤ D} [F.Additive] [F.PreservesHomology] [F.PreservesProjectiveObjects]
variable {X : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution (F.obj X))
variable (ψ : ProjectiveResolution.Hom Q (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
variable (φ : ProjectiveResolution.Hom (F.mapProjectiveResolution P) Q (𝟙 (F.obj X)))
variable (M₀ M₁ : D) (n : ℕ)

/-- **The original two projection coordinates.**
Let $F:\mathcal C\to\mathcal D$ be additive and preserve homology and projectives
between abelian categories. Use $P\to X$ and $Q\to F(X)$ with given augmented
projective comparison maps.
For actual supplied projective
coefficient models, the existing binary Ext chart sends the source action to the pair
of its original actions on the two projected Ext classes.

Source: derived here.
-/
theorem coefficientSourceExtAction_addEquivBiprod (a : (End F)ᵐᵒᵖ)
    (ξ : Ext.{w} (F.obj X) (M₀ ⊞ M₁) n) :
    Ext.addEquivBiprod (coefficientSourceExtAction P Q ψ φ (M₀ ⊞ M₁) n a ξ) =
      (coefficientSourceExtAction P Q ψ φ M₀ n a (Ext.addEquivBiprod ξ).1,
        coefficientSourceExtAction P Q ψ φ M₁ n a (Ext.addEquivBiprod ξ).2) := by
  apply Prod.ext
  · exact (coefficientSourceExtAction_target P Q ψ φ a ξ biprod.fst).symm
  · exact (coefficientSourceExtAction_target P Q ψ φ a ξ biprod.snd).symm

/-- **The original inverse binary chart.**
Let $F:\mathcal C\to\mathcal D$ be additive and preserve homology and projectives
between abelian categories. Use $P\to X$ and $Q\to F(X)$ with given augmented
projective comparison maps.
For actual supplied projective models,
source action commutes with the existing inverse Ext chart formed by the two original
inclusions and addition.

Source: derived here.
-/
theorem coefficientSourceExtAction_addEquivBiprod_symm (a : (End F)ᵐᵒᵖ)
    (ξ₀ : Ext.{w} (F.obj X) M₀ n) (ξ₁ : Ext.{w} (F.obj X) M₁ n) :
    coefficientSourceExtAction P Q ψ φ (M₀ ⊞ M₁) n a
        (Ext.addEquivBiprod.symm (ξ₀, ξ₁)) =
      Ext.addEquivBiprod.symm
        (coefficientSourceExtAction P Q ψ φ M₀ n a ξ₀,
          coefficientSourceExtAction P Q ψ φ M₁ n a ξ₁) := by
  apply Ext.addEquivBiprod.injective
  rw [coefficientSourceExtAction_addEquivBiprod]
  simp only [AddEquiv.apply_symm_apply]

/-- **The first actual matrix coordinate.**
Let $\mathcal C$ be a category, $\mathcal D$ abelian, $F:\mathcal C\to\mathcal D$,
$X\in\mathcal C$ and $M_0,M_1\in\mathcal D$. Use the existing binary Ext chart.
For an endomorphism $b$ of
$M_0\oplus M_1$, the first coordinate of its native target action on an Ext class is
postcomposition by the original composite $\pi_0b$.

Source: derived here.
-/
theorem coefficientExt_targetMatrix_fst (b : End (M₀ ⊞ M₁))
    (ξ : Ext.{w} (F.obj X) (M₀ ⊞ M₁) n) :
    (Ext.addEquivBiprod (b • ξ)).1 =
      ξ.comp (Ext.mk₀ (b.asHom ≫ biprod.fst)) (add_zero n) := by
  change (b • ξ).comp (Ext.mk₀ biprod.fst) (add_zero n) = _
  rw [Ext.smul_end_def, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

/-- **The second actual matrix coordinate.**
Let $\mathcal C$ be a category, $\mathcal D$ abelian, $F:\mathcal C\to\mathcal D$,
$X\in\mathcal C$ and $M_0,M_1\in\mathcal D$. Use the existing binary Ext chart.
For an endomorphism of the original
binary target, its second Ext coordinate is postcomposition by the original matrix
map followed by the second projection.

Source: derived here.
-/
theorem coefficientExt_targetMatrix_snd (b : End (M₀ ⊞ M₁))
    (ξ : Ext.{w} (F.obj X) (M₀ ⊞ M₁) n) :
    (Ext.addEquivBiprod (b • ξ)).2 =
      ξ.comp (Ext.mk₀ (b.asHom ≫ biprod.snd)) (add_zero n) := by
  change (b • ξ).comp (Ext.mk₀ biprod.snd) (add_zero n) = _
  rw [Ext.smul_end_def, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

end CategoryTheory.ProjectiveResolution
