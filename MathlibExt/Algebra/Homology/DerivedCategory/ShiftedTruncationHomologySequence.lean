/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.ShiftedUpperTruncationComparison
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Homology of the actual shifted truncation triangle

Shift first, then form the native triangle from upper and complementary lower
truncation. A triangulated functor sends this same triangle to a distinguished
triangle. Its homology sequence retains the original inclusion, projection and
connecting map, including the native shift convention on the last map.

The sequence is natural both in the original derived object and in a natural
transformation of triangulated functors which commutes with shift. Exactness is
the existing homological-functor exactness of distinguished triangles.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.DerivedCategory.HomologySequence

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]

/-- The native connecting homomorphism commutes with every actual triangle map. -/
@[reassoc]
theorem connecting_naturality {T T' : Triangle (DerivedCategory D)}
    (φ : T ⟶ T') (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (homologyFunctor D n₀).map φ.hom₃ ≫ δ T' n₀ n₁ h =
      δ T n₀ n₁ h ≫ (homologyFunctor D n₁).map φ.hom₁ := by
  change ((homologyFunctor D 0).shift n₀).map φ.hom₃ ≫
      (homologyFunctor D 0).homologySequenceδ T' n₀ n₁ h =
    (homologyFunctor D 0).homologySequenceδ T n₀ n₁ h ≫
      ((homologyFunctor D 0).shift n₁).map φ.hom₁
  exact (homologyFunctor D 0).homologySequenceδ_naturality φ n₀ n₁ h

end CategoryTheory.DerivedCategory.HomologySequence

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (E : DerivedCategory C ⥤ DerivedCategory D) [E.CommShift ℤ] [E.IsTriangulated]

local notation "t" => DerivedCategory.TStructure.t (C := C)
local notation "H" => DerivedCategory.homologyFunctor D

/-- Shift followed by the native truncation triangle and the actual derived functor. -/
def shiftedTruncationTriangleFunctor (s b : ℤ) :
    DerivedCategory C ⥤ Triangle (DerivedCategory D) :=
  shiftFunctor (DerivedCategory C) s ⋙ t.triangleLEGT b ⋙ E.mapTriangle

/-- The distinguished triangle of the same shifted input. -/
abbrev shiftedTruncationTriangle (A : DerivedCategory C) (s b : ℤ) :
    Triangle (DerivedCategory D) :=
  (shiftedTruncationTriangleFunctor E s b).obj A

theorem shiftedTruncationTriangle_distinguished (A : DerivedCategory C) (s b : ℤ) :
    shiftedTruncationTriangle E A s b ∈ distTriang (DerivedCategory D) :=
  E.map_distinguished _ (t.triangleLEGT_distinguished b (A⟦s⟧))

/-- The actual inclusion from the image of the shifted upper truncation. -/
abbrev shiftedTruncationInjection (A : DerivedCategory C) (s b : ℤ) :
    E.obj ((t.truncLE b).obj (A⟦s⟧)) ⟶ E.obj (A⟦s⟧) :=
  E.map ((t.truncLEι b).app (A⟦s⟧))

/-- The actual projection to the image of the complementary lower truncation. -/
abbrev shiftedTruncationProjection (A : DerivedCategory C) (s b : ℤ) :
    E.obj (A⟦s⟧) ⟶ E.obj ((t.truncGT b).obj (A⟦s⟧)) :=
  E.map ((t.truncGTπ b).app (A⟦s⟧))

/-- The connecting map of the actual mapped distinguished triangle. -/
def shiftedTruncationConnecting (A : DerivedCategory C) (s b n : ℤ) :
    (H n).obj (E.obj ((t.truncGT b).obj (A⟦s⟧))) ⟶
      (H (n + 1)).obj (E.obj ((t.truncLE b).obj (A⟦s⟧))) :=
  DerivedCategory.HomologySequence.δ (shiftedTruncationTriangle E A s b) n (n + 1) rfl

theorem shiftedTruncation_injection_projection_zero (A : DerivedCategory C)
    (s b n : ℤ) :
    (H n).map (shiftedTruncationInjection E A s b) ≫
      (H n).map (shiftedTruncationProjection E A s b) = 0 := by
  simpa only [Functor.map_comp, Functor.map_zero] using
    congrArg (H n).map (comp_distTriang_mor_zero₁₂
      (shiftedTruncationTriangle E A s b)
      (shiftedTruncationTriangle_distinguished E A s b))

theorem shiftedTruncation_projection_connecting_zero (A : DerivedCategory C)
    (s b n : ℤ) :
    (H n).map (shiftedTruncationProjection E A s b) ≫
      shiftedTruncationConnecting E A s b n = 0 :=
  DerivedCategory.HomologySequence.comp_δ _ (shiftedTruncationTriangle_distinguished E A s b) n (n + 1) rfl

theorem shiftedTruncation_connecting_injection_zero (A : DerivedCategory C)
    (s b n : ℤ) :
    shiftedTruncationConnecting E A s b n ≫
      (H (n + 1)).map (shiftedTruncationInjection E A s b) = 0 :=
  DerivedCategory.HomologySequence.δ_comp _ (shiftedTruncationTriangle_distinguished E A s b) n (n + 1) rfl

/-- Exactness at the cohomology of the shifted original object. -/
theorem shiftedTruncation_exact_at_middle (A : DerivedCategory C) (s b n : ℤ) :
    (ShortComplex.mk ((H n).map (shiftedTruncationInjection E A s b))
      ((H n).map (shiftedTruncationProjection E A s b))
      (shiftedTruncation_injection_projection_zero E A s b n)).Exact :=
  DerivedCategory.HomologySequence.exact₂ _ (shiftedTruncationTriangle_distinguished E A s b) n

/-- Exactness at the cohomology of the complementary lower truncation. -/
theorem shiftedTruncation_exact_at_upper (A : DerivedCategory C) (s b n : ℤ) :
    (ShortComplex.mk ((H n).map (shiftedTruncationProjection E A s b))
      (shiftedTruncationConnecting E A s b n)
      (shiftedTruncation_projection_connecting_zero E A s b n)).Exact :=
  DerivedCategory.HomologySequence.exact₃ _ (shiftedTruncationTriangle_distinguished E A s b) n (n + 1) rfl

/-- Exactness at the next cohomology of the shifted upper truncation. -/
theorem shiftedTruncation_exact_at_next_tail (A : DerivedCategory C) (s b n : ℤ) :
    (ShortComplex.mk (shiftedTruncationConnecting E A s b n)
      ((H (n + 1)).map (shiftedTruncationInjection E A s b))
      (shiftedTruncation_connecting_injection_zero E A s b n)).Exact :=
  DerivedCategory.HomologySequence.exact₁ _ (shiftedTruncationTriangle_distinguished E A s b) n (n + 1) rfl

/-- The original map gives the native map between the two truncation triangles. -/
abbrev shiftedTruncationSequenceMap {A B : DerivedCategory C} (f : A ⟶ B) (s b : ℤ) :
    shiftedTruncationTriangle E A s b ⟶ shiftedTruncationTriangle E B s b :=
  (shiftedTruncationTriangleFunctor E s b).map f

/-- Naturality of the original projection in the original derived object. -/
@[reassoc]
theorem shiftedTruncationProjection_naturality {A B : DerivedCategory C}
    (f : A ⟶ B) (s b : ℤ) :
    E.map ((shiftFunctor (DerivedCategory C) s).map f) ≫
        shiftedTruncationProjection E B s b =
      shiftedTruncationProjection E A s b ≫
        E.map ((t.truncGT b).map ((shiftFunctor (DerivedCategory C) s).map f)) := by
  rw [← E.map_comp, ← E.map_comp]
  exact congrArg E.map ((t.truncGTπ b).naturality _)

/-- The original input map commutes with the actual connecting homomorphism. -/
@[reassoc]
theorem shiftedTruncationConnecting_naturality {A B : DerivedCategory C}
    (f : A ⟶ B) (s b n : ℤ) :
    (H n).map (E.map ((t.truncGT b).map ((shiftFunctor (DerivedCategory C) s).map f))) ≫
        shiftedTruncationConnecting E B s b n =
      shiftedTruncationConnecting E A s b n ≫
        (H (n + 1)).map
          (E.map ((t.truncLE b).map ((shiftFunctor (DerivedCategory C) s).map f))) :=
  DerivedCategory.HomologySequence.connecting_naturality (shiftedTruncationSequenceMap E f s b) n (n + 1) rfl

variable {E}
  {E' : DerivedCategory C ⥤ DerivedCategory D} [E'.CommShift ℤ] [E'.IsTriangulated]
  (τ : E ⟶ E') [τ.CommShift ℤ]

/-- A shift-compatible coefficient map gives a map of these actual triangles. -/
def shiftedTruncationCoefficientTriangleMap (A : DerivedCategory C) (s b : ℤ) :
    shiftedTruncationTriangle E A s b ⟶ shiftedTruncationTriangle E' A s b where
  hom₁ := τ.app ((t.truncLE b).obj (A⟦s⟧))
  hom₂ := τ.app (A⟦s⟧)
  hom₃ := τ.app ((t.truncGT b).obj (A⟦s⟧))
  comm₁ := τ.naturality ((t.truncLEι b).app (A⟦s⟧))
  comm₂ := τ.naturality ((t.truncGTπ b).app (A⟦s⟧))
  comm₃ := by
    dsimp [shiftedTruncationTriangleFunctor, Functor.mapTriangle]
    rw [Category.assoc, NatTrans.shift_app_comm, ← Category.assoc, τ.naturality]
    simp only [Category.assoc]

/-- Coefficient naturality retains the actual connecting map and its shift. -/
@[reassoc]
theorem shiftedTruncationConnecting_coefficient_naturality
    (A : DerivedCategory C) (s b n : ℤ) :
    (H n).map (τ.app ((t.truncGT b).obj (A⟦s⟧))) ≫
        shiftedTruncationConnecting E' A s b n =
      shiftedTruncationConnecting E A s b n ≫
        (H (n + 1)).map (τ.app ((t.truncLE b).obj (A⟦s⟧))) :=
  DerivedCategory.HomologySequence.connecting_naturality (shiftedTruncationCoefficientTriangleMap τ A s b)
    n (n + 1) rfl

/-- The original projection commutes with the actual coefficient transformation. -/
@[reassoc]
theorem shiftedTruncationProjection_coefficient_naturality
    (A : DerivedCategory C) (s b : ℤ) :
    τ.app (A⟦s⟧) ≫ shiftedTruncationProjection E' A s b =
      shiftedTruncationProjection E A s b ≫ τ.app ((t.truncGT b).obj (A⟦s⟧)) :=
  (τ.naturality ((t.truncGTπ b).app (A⟦s⟧))).symm

end CategoryTheory.Functor
