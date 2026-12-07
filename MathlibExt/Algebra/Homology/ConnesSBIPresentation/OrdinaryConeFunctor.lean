/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ConnesSBI
public import MathlibExt.Algebra.Homology.ShortComplex.NativeConeTriangleFunctor

/-!
# The preferred ordinary model of an SBI cone triangle

Precomposing the native short-complex inclusion with the preferred ordinary
comparison gives another short complex, functorially on presentation maps.
Its cone triangle exists without claiming that this precomposed short complex
is short exact. The actual ordinary comparison and identity cyclic/tail maps
give the native comparison to the original inclusion triangle.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u v

namespace CategoryTheory.ConnesSBIPresentation

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The preferred ordinary model followed by the actual inclusion and cokernel.
No short-exactness assertion is made for this precomposed short complex. -/
def ordinaryShortComplexFunctor :
    ConnesSBIPresentation (A := C) ⥤ ShortComplex (ChainComplex C ℕ) where
  obj D := ShortComplex.mk (D.ordinaryComparison ≫ D.shortComplex.f)
    D.shortComplex.g (by rw [Category.assoc, D.shortComplex.zero, Category.comp_zero])
  map {D E} φ :=
    { τ₁ := φ.ordinaryMap
      τ₂ := φ.shortMap.τ₂
      τ₃ := φ.shortMap.τ₃
      comm₁₂ := by
        rw [Category.assoc, ← φ.shortMap.comm₁₂, ← Category.assoc,
          φ.ordinaryComparison_naturality, Category.assoc]
      comm₂₃ := φ.shortMap.comm₂₃ }
  map_id D := by
    apply ShortComplex.hom_ext <;> rfl
  map_comp φ ψ := by
    apply ShortComplex.hom_ext <;> rfl

/-- The actual preferred-model comparison is a short-complex transformation,
with the identity maps on the original cyclic and cokernel-tail terms. -/
def ordinaryShortComplexComparison :
    ordinaryShortComplexFunctor C ⟶ shortComplexFunctor where
  app D :=
    { τ₁ := D.ordinaryComparison
      τ₂ := 𝟙 D.shortComplex.X₂
      τ₃ := 𝟙 D.shortComplex.X₃
      comm₁₂ := by simp
      comm₂₃ := by simp }
  naturality _ _ φ := by
    apply ShortComplex.hom_ext
    · exact φ.ordinaryComparison_naturality
    · simp
    · simp

/-- The third original short-complex component is retained literally. -/
theorem ordinaryShortComplexComparison_τ₃
    (D : ConnesSBIPresentation (A := C)) :
    ((ordinaryShortComplexComparison C).app D).τ₃ = 𝟙 D.shortComplex.X₃ := rfl

end CategoryTheory.ConnesSBIPresentation
