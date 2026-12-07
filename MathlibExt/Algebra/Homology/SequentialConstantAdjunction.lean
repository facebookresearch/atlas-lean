/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.AdjointKInjectiveTransport
public import MathlibExt.Algebra.Homology.SequentialAdjointModelData
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Actual constant-system adjunction and constant model computations

Zero is terminal in the inverse-sequence category. The original restriction
maps to that stage give the native unit for evaluation at zero followed by
the constant-system functor. The counit is the original identity map. Their
literal triangle identities earn the evaluation/constant adjunction.

Exact native evaluation consequently transports actual injectives and
K-injectives into constant systems. A constant cone has its actual original
zero-stage projection as limit inverse. These formulas provide importing
coefficient clients with literal constant-system maps, without supplied
system models or chosen output isomorphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialConstantAdjunction

universe u v

variable {C : Type u} [Category.{v} C]

abbrev constant : C ⥤ (ℕᵒᵖ ⥤ C) := Functor.const ℕᵒᵖ
abbrev atZero : (ℕᵒᵖ ⥤ C) ⥤ C := (evaluation ℕᵒᵖ C).obj (op 0)

def zeroArrow (n : ℕᵒᵖ) : n ⟶ op 0 := (homOfLE (Nat.zero_le (unop n))).op

@[simp]
theorem zeroArrow_zero : zeroArrow (op 0) = 𝟙 (op 0) := Subsingleton.elim _ _

@[simp, reassoc]
theorem comp_zeroArrow {n m : ℕᵒᵖ} (f : n ⟶ m) : f ≫ zeroArrow m = zeroArrow n :=
  Subsingleton.elim _ _

def unit : 𝟭 (ℕᵒᵖ ⥤ C) ⟶ atZero (C := C) ⋙ constant (C := C) where
  app A :=
    { app n := A.map (zeroArrow n)
      naturality n m f := by
        change A.map f ≫ A.map (zeroArrow m) = A.map (zeroArrow n) ≫ 𝟙 _
        rw [← A.map_comp, comp_zeroArrow, Category.comp_id] }
  naturality A B f := by
    ext n
    exact (f.naturality (zeroArrow n)).symm

def counit : constant (C := C) ⋙ atZero (C := C) ⟶ 𝟭 C where
  app M := 𝟙 M

def adjunction : atZero (C := C) ⊣ constant (C := C) where
  unit := unit
  counit := counit
  left_triangle_components A := by
    change A.map (zeroArrow (op 0)) ≫ 𝟙 _ = 𝟙 _
    rw [zeroArrow_zero, A.map_id, Category.comp_id]
  right_triangle_components M := by
    ext n
    change 𝟙 M ≫ 𝟙 M = 𝟙 M
    exact Category.id_comp _

def cone (M : C) : Cone ((constant (C := C)).obj M) where
  pt := M
  π := { app _ := 𝟙 M }

/-- Compatibility with the actual zero-stage arrow earns the limit
property of the original constant cone. -/
def cone_isLimit (M : C) : IsLimit (cone M) where
  lift s := s.π.app (op 0)
  fac s n := by
    have h := s.w (zeroArrow n)
    simpa only [Functor.const_obj_map, Category.comp_id] using h.symm
  uniq s f h := by
    simpa only [cone, Category.comp_id] using h (op 0)

section Abelian

variable [Abelian C]

section Limits

variable [HasCountableProducts C]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits

def limitIso (M : C) : limit ((constant (C := C)).obj M) ≅ M :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit _) (cone_isLimit M)

@[simp]
theorem limitIso_hom (M : C) : (limitIso M).hom = limit.π ((constant (C := C)).obj M) (op 0) := by
  simpa only [cone, Category.comp_id] using
    IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit ((constant (C := C)).obj M))
      (cone_isLimit M) (op 0)

end Limits

/-- Exact ordinary evaluation earns injectivity of the actual constant
system, independently of a resolution choice. -/
theorem constant_injective (M : C) [Injective M] : Injective ((constant (C := C)).obj M) :=
  (adjunction (C := C)).map_injective M inferInstance

theorem constant_isKInjective (I : CochainComplex C ℤ) [I.IsKInjective] :
    (((constant (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).IsKInjective :=
  AdjointKInjectiveTransport.map_isKInjective (adjunction (C := C)) I

end Abelian

end CochainComplex.SequentialConstantAdjunction
