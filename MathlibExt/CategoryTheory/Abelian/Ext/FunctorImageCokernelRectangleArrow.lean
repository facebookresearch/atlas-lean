/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelCoefficientRectangle
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Images

/-!
# Kernel, image and cokernel comparisons of coefficient rectangles

The coefficient square gives two actual morphisms in the native arrow
category of endpoint families. Their source and target maps are the existing
coefficient cospan maps, rather than assumed maps between their kernels or
quotients. Applying native `kernel.map`, `image.map` and `cokernel.map`
therefore gives the three obstruction comparisons. In particular, a class
annihilated along the first coefficient is sent to one annihilated along the
other route. No coefficient map or induced obstruction map is assumed to be
invertible.

The evaluated arrow is available when a concrete client needs the native
kernel or cokernel of one actual additive group map. This retains the family
square instead of replacing it by an independently supplied pointwise square.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

universe uC vC uD vD eC eD

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
  {F G K H : C ⥤ D}
  [F.Additive] [G.Additive] [K.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits K] [PreservesFiniteColimits K]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (α : F ⟶ G) (τ : G ⟶ H) (σ : F ⟶ K) (β : K ⟶ H)
  (h : α ≫ τ = σ ≫ β)

/-- The source coefficient rectangle as a native arrow morphism of endpoint families. Its common target uses the actual equality of coefficient composites. -/
def sourceRectangleArrow (n : ℕ) :
    Arrow.mk (fromLeftFamily α n) ⟶ Arrow.mk
      (extendRightFamily σ β n ≫
        eqToHom (congrArg (fun a => mixedFamily a n) h.symm)) :=
  Arrow.homMk (fromLeftFamily σ n) (extendRightFamily α τ n)
    (coefficientRectangle_source_condition α τ σ β h n).symm

/-- The contravariant coefficient rectangle is a second actual arrow morphism, with the same composite coefficient target. -/
def targetRectangleArrow (n : ℕ) :
    Arrow.mk (fromRightFamily τ n) ⟶ Arrow.mk
      (extendLeftFamily σ β n ≫
        eqToHom (congrArg (fun a => mixedFamily a n) h.symm)) :=
  Arrow.homMk (fromRightFamily β n) (extendLeftFamily α τ n)
    (coefficientRectangle_target_condition α τ σ β h n).symm

/-- The actual evaluated source square, whose native kernel/image/cokernel maps are used by concrete obstruction readers. -/
def sourceRectangleArrowAt (n : ℕ) (P : Cᵒᵖ × C) :
    Arrow.mk ((fromLeftFamily α n).app P) ⟶ Arrow.mk
      ((extendRightFamily σ β n ≫
        eqToHom (congrArg (fun a => mixedFamily a n) h.symm)).app P) :=
  Arrow.homMk ((fromLeftFamily σ n).app P) ((extendRightFamily α τ n).app P)
    (congrArg (fun η => η.app P)
      (coefficientRectangle_source_condition α τ σ β h n)).symm

/-- The evaluated contravariant square retains the original two endpoint objects. -/
def targetRectangleArrowAt (n : ℕ) (P : Cᵒᵖ × C) :
    Arrow.mk ((fromRightFamily τ n).app P) ⟶ Arrow.mk
      ((extendLeftFamily σ β n ≫
        eqToHom (congrArg (fun a => mixedFamily a n) h.symm)).app P) :=
  Arrow.homMk ((fromRightFamily β n).app P) ((extendLeftFamily α τ n).app P)
    (congrArg (fun η => η.app P)
      (coefficientRectangle_target_condition α τ σ β h n)).symm

/-- A source class killed by the first coefficient maps to an actual kernel class on the other rectangle route. -/
theorem sourceRectangle_kernel_condition (n : ℕ) (P : Cᵒᵖ × C)
    (q : Cokernel F P.1.unop P.2 n)
    (hq : fromLeft α P.1.unop P.2 n q = 0) :
    ((extendRightFamily σ β n ≫
      eqToHom (congrArg (fun a => mixedFamily a n) h.symm)).app P).hom
        (fromLeft σ P.1.unop P.2 n q) = 0 := by
  calc
    _ = extendRight α τ P.1.unop P.2 n (fromLeft α P.1.unop P.2 n q) :=
      ConcreteCategory.congr_hom (sourceRectangleArrowAt α τ σ β h n P).w q
    _ = 0 := by rw [hq, map_zero]

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
