/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Original pointwise short exact diagrams as a short exact row

The native equivalence between diagrams of short complexes and short
complexes of diagrams retains the original components. Pointwise kernel
universality and the original monic inclusions construct a kernel in the
diagram category. Pointwise epic projections give an epic diagram map.
Thus a diagram of original short exact sequences forms a short exact row
to which ordinary right-derived functors of diagrams can be applied.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.ShortComplex

universe uI vI uC vC
variable {I : Type uI} [Category.{vI} I]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  (Λ : I ⥤ ShortComplex C) (hΛ : ∀ i, (Λ.obj i).ShortExact)

/-- The native inverse equivalence forms the original row of diagrams. -/
abbrev pointwiseShortExactRow : ShortComplex (I ⥤ C) :=
  (functorEquivalence I C).inverse.obj Λ

/-- The original row inclusion is monic, as each original component is monic. -/
theorem pointwiseShortExactRow_mono : Mono (pointwiseShortExactRow Λ).f := by
  constructor
  intro Z x y h
  apply NatTrans.ext
  funext i
  haveI : Mono (Λ.obj i).f := (hΛ i).mono_f
  apply (cancel_mono (Λ.obj i).f).1
  exact congrArg (fun f => f.app i) h

/-- The original row projection is epic, as each original component is epic. -/
theorem pointwiseShortExactRow_epi : Epi (pointwiseShortExactRow Λ).g := by
  constructor
  intro Z x y h
  apply NatTrans.ext
  funext i
  haveI : Epi (Λ.obj i).g := (hΛ i).epi_g
  apply (cancel_epi (Λ.obj i).g).1
  exact congrArg (fun f => f.app i) h

/-- The original pointwise kernels lift a compatible middle-term diagram morphism. -/
def pointwiseShortExactKernelLift {Z : I ⥤ C}
    (k : Z ⟶ (pointwiseShortExactRow Λ).X₂)
    (hk : k ≫ (pointwiseShortExactRow Λ).g = 0) :
    Z ⟶ (pointwiseShortExactRow Λ).X₁ where
  app i := (hΛ i).fIsKernel.lift (KernelFork.ofι (k.app i)
    (congrArg (fun f => f.app i) hk))
  naturality {i j} u := by
    haveI : Mono (Λ.obj j).f := (hΛ j).mono_f
    apply (cancel_mono (Λ.obj j).f).1
    change (Z.map u ≫ (hΛ j).fIsKernel.lift _) ≫ (Λ.obj j).f =
      ((hΛ i).fIsKernel.lift _ ≫ (Λ.map u).τ₁) ≫ (Λ.obj j).f
    rw [Category.assoc, Fork.IsLimit.lift_ι, Category.assoc,
      (Λ.map u).comm₁₂, ← Category.assoc, Fork.IsLimit.lift_ι]
    exact k.naturality u

/-- The pointwise kernel lift retains the original row inclusion. -/
@[reassoc (attr := simp)]
theorem pointwiseShortExactKernelLift_f {Z : I ⥤ C}
    (k : Z ⟶ (pointwiseShortExactRow Λ).X₂)
    (hk : k ≫ (pointwiseShortExactRow Λ).g = 0) :
    pointwiseShortExactKernelLift Λ hΛ k hk ≫ (pointwiseShortExactRow Λ).f = k := by
  apply NatTrans.ext
  funext i
  exact Fork.IsLimit.lift_ι _

/-- Original componentwise kernels assemble into a kernel in the diagram category. -/
def pointwiseShortExactRowIsKernel :
    IsLimit (KernelFork.ofι (pointwiseShortExactRow Λ).f (pointwiseShortExactRow Λ).zero) := by
  letI : Mono (pointwiseShortExactRow Λ).f := pointwiseShortExactRow_mono Λ hΛ
  exact KernelFork.IsLimit.ofι' _ _ (fun k hk =>
    ⟨pointwiseShortExactKernelLift Λ hΛ k hk,
      pointwiseShortExactKernelLift_f Λ hΛ k hk⟩)

/-- Pointwise original short exactness gives actual short exactness of the row of diagrams. -/
theorem pointwiseShortExactRow_shortExact : (pointwiseShortExactRow Λ).ShortExact :=
  ShortExact.mk'
    ((pointwiseShortExactRow Λ).exact_of_f_is_kernel (pointwiseShortExactRowIsKernel Λ hΛ))
    (pointwiseShortExactRow_mono Λ hΛ) (pointwiseShortExactRow_epi Λ hΛ)

/-- An original diagram transformation gives the native row morphism on all three components. -/
def pointwiseShortExactRowMap {Λ Μ : I ⥤ ShortComplex C} (φ : Λ ⟶ Μ) :
    pointwiseShortExactRow Λ ⟶ pointwiseShortExactRow Μ :=
  (functorEquivalence I C).inverse.map φ

/-- The first row-map component is the original left transformation. -/
@[simp]
theorem pointwiseShortExactRowMap_τ₁_app {Λ Μ : I ⥤ ShortComplex C}
    (φ : Λ ⟶ Μ) (i : I) : (pointwiseShortExactRowMap φ).τ₁.app i = (φ.app i).τ₁ := rfl

/-- The middle row-map component is the original middle transformation. -/
@[simp]
theorem pointwiseShortExactRowMap_τ₂_app {Λ Μ : I ⥤ ShortComplex C}
    (φ : Λ ⟶ Μ) (i : I) : (pointwiseShortExactRowMap φ).τ₂.app i = (φ.app i).τ₂ := rfl

/-- The last row-map component is the original right transformation. -/
@[simp]
theorem pointwiseShortExactRowMap_τ₃_app {Λ Μ : I ⥤ ShortComplex C}
    (φ : Λ ⟶ Μ) (i : I) : (pointwiseShortExactRowMap φ).τ₃.app i = (φ.app i).τ₃ := rfl

end CategoryTheory.ShortComplex
