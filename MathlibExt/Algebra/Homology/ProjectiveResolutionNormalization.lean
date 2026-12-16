/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Projective resolutions normalized at zero objects

A supplied projective resolution can be replaced by the native degree-zero
resolution when its resolved object is zero, while retaining it otherwise.
Every term of the zero branch is zero. The construction needs only zero
objects and zero morphisms; the native homotopy comparisons additionally
require an abelian category.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ProjectiveResolution

section ZeroObjects

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]

/-- **Of Is Zero.** Let $P_\bullet\to X$ be a projective resolution in a category with zero
objects and zero morphisms; the homotopy comparisons use an abelian category. For a zero
object $X$, use the projective resolution concentrated in degree zero on $X$, with identity
augmentation.

Source: derived here. -/
def ofIsZero (Z : C) (hZ : IsZero Z) : ProjectiveResolution Z := by
  let _ : Projective Z := hZ.projective
  exact ProjectiveResolution.self Z

/-- **Of Is Zero complex X is Zero.** Let $P_\bullet\to X$ be a projective resolution in a
category with zero objects and zero morphisms; the homotopy comparisons use an abelian
category. Every term of this resolution of a zero object is zero.

Source: derived here. -/
theorem ofIsZero_complex_X_isZero (Z : C) (hZ : IsZero Z) (n : ℕ) :
    IsZero ((ofIsZero Z hZ).complex.X n) := by
  cases n with
  | zero => simpa [ofIsZero] using hZ
  | succ n =>
      change IsZero (((ChainComplex.single₀ C).obj Z).X (n + 1))
      exact HomologicalComplex.isZero_single_obj_X
        (ComplexShape.down ℕ) 0 Z (n + 1) (Nat.succ_ne_zero n)

/-- **Zero Normalized.** Let $P_\bullet\to X$ be a projective resolution in a category with zero
objects and zero morphisms; the homotopy comparisons use an abelian category. Retain $P$ when
$X\ne0$, and choose the zero-object resolution when $X=0$.

Source: derived here. -/
def zeroNormalized {Z : C} (P : ProjectiveResolution Z) : ProjectiveResolution Z := by
  classical
  exact if hZ : IsZero Z then ofIsZero Z hZ else P

@[simp]
theorem zeroNormalized_of_isZero {Z : C} (P : ProjectiveResolution Z)
    (hZ : IsZero Z) : P.zeroNormalized = ofIsZero Z hZ := by
  simp [zeroNormalized, hZ]

@[simp]
theorem zeroNormalized_of_not_isZero {Z : C} (P : ProjectiveResolution Z)
    (hZ : ¬ IsZero Z) : P.zeroNormalized = P := by
  simp [zeroNormalized, hZ]

/-- **Zero Normalized complex X is Zero.** Let $P_\bullet\to X$ be a projective resolution in a
category with zero objects and zero morphisms; the homotopy comparisons use an abelian
category. If $X=0$, all terms of its normalized projective resolution are zero.

Source: derived here. -/
theorem zeroNormalized_complex_X_isZero {Z : C} (P : ProjectiveResolution Z)
    (hZ : IsZero Z) (n : ℕ) : IsZero (P.zeroNormalized.complex.X n) := by
  rw [P.zeroNormalized_of_isZero hZ]
  exact ofIsZero_complex_X_isZero Z hZ n

end ZeroObjects

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **Zero Normalized Homotopy Equiv.** Let $P_\bullet\to X$ be a projective resolution in a
category with zero objects and zero morphisms; the homotopy comparisons use an abelian
category. The zero-normalized resolution is homotopy equivalent to the supplied resolution of
$X$.

Source: derived here. -/
def zeroNormalizedHomotopyEquiv {Z : C} (P : ProjectiveResolution Z) :
    HomotopyEquiv P.zeroNormalized.complex P.complex :=
  ProjectiveResolution.homotopyEquiv P.zeroNormalized P

/-- **Zero Normalized Homotopy Equiv hom π.** Let $P_\bullet\to X$ be a projective resolution in a
category with zero objects and zero morphisms; the homotopy comparisons use an abelian
category. The homotopy-equivalence map from the normalized resolution commutes with its
augmentation to $X$.

Source: derived here. -/
@[reassoc]
theorem zeroNormalizedHomotopyEquiv_hom_π {Z : C} (P : ProjectiveResolution Z) :
    P.zeroNormalizedHomotopyEquiv.hom ≫ P.π = P.zeroNormalized.π :=
  ProjectiveResolution.homotopyEquiv_hom_π P.zeroNormalized P

end Abelian

end CategoryTheory.ProjectiveResolution

end
