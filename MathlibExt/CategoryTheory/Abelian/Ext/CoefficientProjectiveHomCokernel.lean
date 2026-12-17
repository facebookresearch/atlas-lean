/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientProjectiveKernelSequence
public import Mathlib.Algebra.Module.TransferInstance

/-!
# Coefficient modules on the native projective Hom cokernel

For an arbitrary functor $F$ into an abelian category with enough projectives,
use the existing native cover of $F(X)$ and the existing ordinary-Hom cokernel
chart for Ext¹. Transport the original coefficient module through that actual
chart. Each computed cover lift acts on the Hom cokernel by the original source
coefficient, so its quotient actions satisfy identity and multiplication even
though no strict composition law for the chosen lifts is required.

Source: derived here.
-/

@[expose] public section

noncomputable section

universe v v' u u' uA

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [EnoughProjectives D]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F) (X : C)

local instance : HasExt.{max u' v'} D := HasExt.standard D

/-- **The original ordinary-Hom cokernel of the native cover.** For arbitrary $F$
and $X,Y$, take the existing cokernel of Hom precomposition by the kernel
inclusion of the native projective cover of $F(X)$. The native universe lift is
retained on both Hom groups.

Source: derived here.
-/
abbrev coefficientProjectiveHomCokernel (Y : D) : AddCommGrpCat.{max u' v'} :=
  cokernel (ShortComplex.ShortExact.homPresentationArrow
    (F.coefficientProjectiveKernelSequence X) Y)

/-- **The existing native ordinary-Hom cokernel chart.** For arbitrary $F$
and $X,Y$, the native cover kernel sequence identifies its original
Hom cokernel with $\operatorname{Ext}^1(F(X),Y)$. Use the existing additive chart
with its native universe $\max(u',v')$.

Source: derived here.
-/
def coefficientProjectiveHomCokernelAddEquiv (Y : D) :
    F.coefficientProjectiveHomCokernel X Y ≃+
      Ext.{max u' v'} (F.obj X) Y 1 :=
  by
    letI : Projective (F.coefficientProjectiveKernelSequence X).X₂ :=
      inferInstanceAs (Projective (Projective.over (F.obj X)))
    exact ((F.coefficientProjectiveKernelSequence_shortExact X).homPresentationCokernelIso Y)
      .addCommGroupIsoToAddEquiv

/-- **The original coefficient module transported to the Hom cokernel.** For
arbitrary $F$, $\theta:A\to\operatorname{End}(F)$ and $X,Y$, transfer the existing
$A^{\mathrm{op}}$-module structure on Ext¹ along the native Hom cokernel chart.
This is an explicit module structure on the same original cokernel group.

Source: derived here.
-/
def coefficientProjectiveHomCokernelModule (Y : D) :
    Module Aᵐᵒᵖ (F.coefficientProjectiveHomCokernel X Y) :=
  by
    letI : Module Aᵐᵒᵖ (Ext.{max u' v'} (F.obj X) Y 1) :=
      ((F.coefficientExtTargetFunctor θ X 1).obj Y).isModule
    exact (F.coefficientProjectiveHomCokernelAddEquiv X Y).module Aᵐᵒᵖ

/-- **The original Hom cokernel chart is coefficient-linear.** For arbitrary $F$,
$\theta$ and $X,Y$, equip the original Hom cokernel with its computed transported
module structure; the same native additive chart is then an
$A^{\mathrm{op}}$-linear equivalence to the original Ext¹ module.

Source: derived here.
-/
def coefficientProjectiveHomCokernelLinearEquiv (Y : D) :
    letI := F.coefficientProjectiveHomCokernelModule θ X Y
    F.coefficientProjectiveHomCokernel X Y ≃ₗ[Aᵐᵒᵖ]
      (F.coefficientExtTargetFunctor θ X 1).obj Y :=
  by
    letI : Module Aᵐᵒᵖ (Ext.{max u' v'} (F.obj X) Y 1) :=
      ((F.coefficientExtTargetFunctor θ X 1).obj Y).isModule
    exact (F.coefficientProjectiveHomCokernelAddEquiv X Y).linearEquiv Aᵐᵒᵖ

/-- **The chart retains the original ordinary-Hom representative.** For arbitrary
$F$, $\theta$, $X,Y$ and an original morphism $k:\ker\pi\to Y$, the coefficient-linear
Hom cokernel chart sends its original cokernel class to the original Yoneda
product of the cover extension class with $k$.

Source: derived here.
-/
theorem coefficientProjectiveHomCokernelLinearEquiv_π (Y : D)
    (k : (F.coefficientProjectiveKernelSequence X).X₁ ⟶ Y) :
    letI := F.coefficientProjectiveHomCokernelModule θ X Y
    F.coefficientProjectiveHomCokernelLinearEquiv θ X Y
        (cokernel.π (ShortComplex.ShortExact.homPresentationArrow
          (F.coefficientProjectiveKernelSequence X) Y) (ULift.up k)) =
      (F.coefficientProjectiveKernelSequence_shortExact X).extClass.comp
        (Ext.mk₀ k) (add_zero 1) :=
  by
    letI : Projective (F.coefficientProjectiveKernelSequence X).X₂ :=
      inferInstanceAs (Projective (Projective.over (F.obj X)))
    exact (F.coefficientProjectiveKernelSequence_shortExact X).homPresentationCokernelIso_apply Y k

/-- **A native cover lift gives the original coefficient on the Hom cokernel.**
For arbitrary $F$, $\theta$, $X,Y$ and $a\in A^{\mathrm{op}}$, its computed action on
the original Hom cokernel is the existing cokernel map of the native sequence
lift of $\theta(a^{\mathrm{unop}})_X$. No strict ring law for those lifts is assumed.

Source: derived here.
-/
theorem coefficientProjectiveHomCokernel_smul (Y : D) (a : Aᵐᵒᵖ)
    (ξ : F.coefficientProjectiveHomCokernel X Y) :
    letI := F.coefficientProjectiveHomCokernelModule θ X Y
    a • ξ = ShortComplex.ShortExact.homPresentationCokernelMap
      (F.coefficientProjectiveCoefficientSequenceMap X θ a.unop) (𝟙 Y) ξ := by
  letI := F.coefficientProjectiveHomCokernelModule θ X Y
  letI : Module Aᵐᵒᵖ (Ext.{max u' v'} (F.obj X) Y 1) :=
    ((F.coefficientExtTargetFunctor θ X 1).obj Y).isModule
  letI : Projective (F.coefficientProjectiveKernelSequence X).X₂ :=
    inferInstanceAs (Projective (Projective.over (F.obj X)))
  let e := F.coefficientProjectiveHomCokernelAddEquiv X Y
  let φ := F.coefficientProjectiveCoefficientSequenceMap X θ a.unop
  apply e.injective
  have hs := (F.coefficientProjectiveHomCokernelLinearEquiv θ X Y).map_smul a ξ
  change e (a • ξ) = a • e ξ at hs
  rw [hs, coefficientExtTargetFunctor_smul]
  have hn := ConcreteCategory.congr_hom
    ((F.coefficientProjectiveKernelSequence_shortExact X).homPresentationCokernelIso_naturality
      (F.coefficientProjectiveKernelSequence_shortExact X) φ (𝟙 Y)) ξ
  change e (ShortComplex.ShortExact.homPresentationCokernelMap φ (𝟙 Y) ξ) =
    ((Ext.mk₀ φ.τ₃).comp (e ξ) (zero_add 1)).comp (Ext.mk₀ (𝟙 Y)) (add_zero 1) at hn
  simp only [Ext.comp_mk₀_id] at hn
  change e (ShortComplex.ShortExact.homPresentationCokernelMap φ (𝟙 Y) ξ) =
    (Ext.mk₀ ((θ a.unop).asHom.app X)).comp (e ξ) (zero_add 1) at hn
  exact hn.symm

/-- **The native identity coefficient gives identity on Hom cokernel classes.**
For arbitrary $F$, $\theta$ and $X,Y$, the existing cokernel map of the computed
sequence lift of the unit coefficient fixes every original Hom cokernel class.

Source: derived here.
-/
theorem coefficientProjectiveHomCokernel_one (Y : D)
    (ξ : F.coefficientProjectiveHomCokernel X Y) :
    ShortComplex.ShortExact.homPresentationCokernelMap
      (F.coefficientProjectiveCoefficientSequenceMap X θ 1) (𝟙 Y) ξ = ξ := by
  letI := F.coefficientProjectiveHomCokernelModule θ X Y
  rw [← coefficientProjectiveHomCokernel_smul F θ X Y (1 : Aᵐᵒᵖ) ξ, one_smul]

/-- **The original noncommutative coefficient order holds after taking the Hom cokernel.**
For arbitrary $F$, $\theta$ and $a,b\in A$, the computed cokernel action of $ba$
is the action of $b$ followed by that of $a$. This is the original left
$A^{\mathrm{op}}$-module law on the same Hom cokernel classes.

Source: derived here.
-/
theorem coefficientProjectiveHomCokernel_mul (Y : D) (a b : A)
    (ξ : F.coefficientProjectiveHomCokernel X Y) :
    ShortComplex.ShortExact.homPresentationCokernelMap
        (F.coefficientProjectiveCoefficientSequenceMap X θ (b * a)) (𝟙 Y) ξ =
      ShortComplex.ShortExact.homPresentationCokernelMap
        (F.coefficientProjectiveCoefficientSequenceMap X θ a) (𝟙 Y)
          (ShortComplex.ShortExact.homPresentationCokernelMap
            (F.coefficientProjectiveCoefficientSequenceMap X θ b) (𝟙 Y) ξ) := by
  letI := F.coefficientProjectiveHomCokernelModule θ X Y
  rw [← coefficientProjectiveHomCokernel_smul F θ X Y (MulOpposite.op (b * a)) ξ,
    ← coefficientProjectiveHomCokernel_smul F θ X Y (MulOpposite.op a),
    ← coefficientProjectiveHomCokernel_smul F θ X Y (MulOpposite.op b)]
  change ((MulOpposite.op a) * (MulOpposite.op b)) • ξ =
    (MulOpposite.op a) • ((MulOpposite.op b) • ξ)
  exact mul_smul _ _ _

end CategoryTheory.Functor
