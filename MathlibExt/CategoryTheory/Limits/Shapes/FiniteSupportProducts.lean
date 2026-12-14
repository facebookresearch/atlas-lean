/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Products with finite support

A product whose factors outside a finite set are zero is determined by its
restriction to that set. A zero-preserving functor that preserves finite
limits therefore preserves the original product cone and its comparison map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uI

namespace CategoryTheory.Limits.FiniteSupportProducts

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {I : Type uI} [DecidableEq I] (X : I → C) (s : Finset I)

/-- Restriction retains the point and projections of the original fan. -/
def restrictFan (c : Fan X) : Fan (fun i : s => X i) :=
  Fan.mk c.pt (fun i => c.proj i)

/-- A fan on the finite support extends by zero projections. -/
def extendFan (c : Fan (fun i : s => X i)) : Fan X :=
  Fan.mk c.pt (fun i => if hi : i ∈ s then c.proj ⟨i, hi⟩ else 0)

/-- A limiting restriction is a limit for the original finite-support family. -/
def isLimit_of_restrict (hzero : ∀ i, i ∉ s → IsZero (X i))
    (c : Fan X) (hc : IsLimit (restrictFan X s c)) : IsLimit c :=
  Fan.IsLimit.mk c
    (fun t => hc.lift (restrictFan X s t))
    (fun t i => by
      by_cases hi : i ∈ s
      · exact hc.fac (restrictFan X s t) (Discrete.mk ⟨i, hi⟩)
      · exact (hzero i hi).eq_of_tgt _ _)
    (fun t f hf => by
      apply hc.uniq (restrictFan X s t) f
      rintro ⟨i⟩
      exact hf (i : I))

/-- A limiting original fan restricts to a limit when the omitted factors are zero. -/
def restrictFanIsLimit (hzero : ∀ i, i ∉ s → IsZero (X i))
    (c : Fan X) (hc : IsLimit c) : IsLimit (restrictFan X s c) :=
  Fan.IsLimit.mk (restrictFan X s c)
    (fun t => hc.lift (extendFan X s t))
    (fun t i => by
      change hc.lift (extendFan X s t) ≫ c.proj (i : I) = t.proj i
      have h := hc.fac (extendFan X s t) (Discrete.mk (i : I))
      change hc.lift (extendFan X s t) ≫ c.proj (i : I) =
        (extendFan X s t).proj (i : I) at h
      simpa only [extendFan, fan_mk_proj, dif_pos i.property] using h)
    (fun t f hf => by
      apply hc.uniq (extendFan X s t) f
      rintro ⟨i⟩
      by_cases hi : i ∈ s
      · simpa only [restrictFan, extendFan, fan_mk_proj, dif_pos hi] using hf ⟨i, hi⟩
      · exact (hzero i hi).eq_of_tgt _ _)

/-- A finite product extended by zero is a product of the whole supported family. -/
def finiteSupportFan [HasFiniteProducts C] : Fan X :=
  Fan.mk (∏ᶜ fun i : s => X i)
    (fun i => if hi : i ∈ s then Pi.π (fun j : s => X j) ⟨i, hi⟩ else 0)

/-- The finite-support product is earned from the native finite product. -/
def finiteSupportFanIsLimit [HasFiniteProducts C]
    (hzero : ∀ i, i ∉ s → IsZero (X i)) : IsLimit (finiteSupportFan X s) :=
  Fan.IsLimit.mk (finiteSupportFan X s)
    (fun t => Pi.lift (fun i : s => t.proj i))
    (fun t i => by
      by_cases hi : i ∈ s
      · simp only [finiteSupportFan, fan_mk_proj, dif_pos hi, Pi.lift_π]
      · exact (hzero i hi).eq_of_tgt _ _)
    (fun t f hf => by
      apply Pi.hom_ext
      intro i
      simpa only [finiteSupportFan, fan_mk_proj, dif_pos i.property, Pi.lift_π] using
        hf (i : I))

/-- Finite support gives existence of the original product without products of arbitrary shape. -/
theorem hasProduct_of_finiteSupport [HasFiniteProducts C]
    (hzero : ∀ i, i ∉ s → IsZero (X i)) : HasProduct X :=
  HasLimit.mk ⟨finiteSupportFan X s, finiteSupportFanIsLimit X s hzero⟩

/-- Finite-limit preservation preserves the original chosen finite-support product cone. -/
def mappedFanIsLimit (H : C ⥤ D) [H.PreservesZeroMorphisms] [PreservesFiniteLimits H]
    (hzero : ∀ i, i ∉ s → IsZero (X i)) (c : Fan X) (hc : IsLimit c) :
    IsLimit (Fan.mk (H.obj c.pt) (fun i => H.map (c.proj i))) := by
  let cs := restrictFan X s c
  have hcs : IsLimit cs := restrictFanIsLimit X s hzero c hc
  have hm := (Fan.isLimitMapConeEquiv H (fun i : s => X i) cs)
    (isLimitOfPreserves H hcs)
  exact isLimit_of_restrict (fun i => H.obj (X i)) s
    (fun i hi => H.map_isZero (hzero i hi)) _ hm

/-- The actual product diagram is preserved from finite support, not from a large-product premise. -/
theorem preservesProduct_of_finiteSupport (H : C ⥤ D)
    [H.PreservesZeroMorphisms] [PreservesFiniteLimits H]
    (hzero : ∀ i, i ∉ s → IsZero (X i)) [HasProduct X] :
    PreservesLimit (Discrete.functor X) H :=
  preservesLimit_of_preserves_limit_cone (productIsProduct X)
    ((Fan.isLimitMapConeEquiv H X _).symm
      (mappedFanIsLimit X s H hzero _ (productIsProduct X)))

/-- The canonical comparison is invertible with its original product projections. -/
theorem piComparison_isIso_of_finiteSupport (H : C ⥤ D)
    [H.PreservesZeroMorphisms] [PreservesFiniteLimits H]
    (hzero : ∀ i, i ∉ s → IsZero (X i)) [HasProduct X]
    [HasProduct (fun i => H.obj (X i))] : IsIso (piComparison H X) := by
  letI := preservesProduct_of_finiteSupport X s H hzero
  infer_instance

end CategoryTheory.Limits.FiniteSupportProducts
