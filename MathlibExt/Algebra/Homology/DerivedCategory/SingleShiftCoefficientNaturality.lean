/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.TruncGELTSingle

/-!
# Coefficient naturality of the shifted single-complex reader

The comparison moving a single complex from degree \(q\) to degree zero
commutes with a transformation of shift-compatible functors. Its three
factors use the single-complex shift, the functor's shift comparison, and
the cohomology shift sequence. Their squares come from the original
transformation and its compatibility with shift.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.DerivedCategory.Plus

universe uA vA wA uB vB wB

variable {A : Type uA} [Category.{vA} A] [Abelian A]
  [HasDerivedCategory.{wA} A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
  {Φ Ψ : Plus A ⥤ Plus B} [Φ.CommShift ℤ] [Ψ.CommShift ℤ]

private theorem threeSquares {D : Type*} [Category* D]
    {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ : D}
    (a₀ : X₀ ⟶ X₁) (a₁ : X₁ ⟶ X₂) (a₂ : X₂ ⟶ X₃)
    (b₀ : Y₀ ⟶ Y₁) (b₁ : Y₁ ⟶ Y₂) (b₂ : Y₂ ⟶ Y₃)
    (t₀ : X₀ ⟶ Y₀) (t₁ : X₁ ⟶ Y₁) (t₂ : X₂ ⟶ Y₂) (t₃ : X₃ ⟶ Y₃)
    (h₀ : t₀ ≫ b₀ = a₀ ≫ t₁) (h₁ : t₁ ≫ b₁ = a₁ ≫ t₂)
    (h₂ : t₂ ≫ b₂ = a₂ ≫ t₃) :
    t₀ ≫ b₀ ≫ b₁ ≫ b₂ = (a₀ ≫ a₁ ≫ a₂) ≫ t₃ := by
  calc
    _ = (t₀ ≫ b₀) ≫ b₁ ≫ b₂ := by simp only [Category.assoc]
    _ = (a₀ ≫ t₁) ≫ b₁ ≫ b₂ := by rw [h₀]
    _ = a₀ ≫ (t₁ ≫ b₁) ≫ b₂ := by simp only [Category.assoc]
    _ = a₀ ≫ (a₁ ≫ t₂) ≫ b₂ := by rw [h₁]
    _ = a₀ ≫ a₁ ≫ (t₂ ≫ b₂) := by simp only [Category.assoc]
    _ = a₀ ≫ a₁ ≫ (a₂ ≫ t₃) := by rw [h₂]
    _ = _ := by simp only [Category.assoc]

/-- **Shifted single-complex coefficient square.** For
\(p+q=r\), the comparison
\(H^r(\Phi(M[q]))\cong H^p(\Phi(M[0]))\) commutes with a
shift-compatible coefficient transformation \(\beta:\Phi\to\Psi\).

Source: derived here. -/
@[reassoc]
theorem singleFunctorCompHomologyFunctorShiftIsoOfEq_coefficient_naturality
    (β : Φ ⟶ Ψ) [β.CommShift ℤ] (p q r : ℤ) (hr : p + q = r) (M : A) :
    (homologyFunctor B r).map (β.app ((singleFunctor A q).obj M)) ≫
        (singleFunctorCompHomologyFunctorShiftIsoOfEq Ψ p q r hr).hom.app M =
      (singleFunctorCompHomologyFunctorShiftIsoOfEq Φ p q r hr).hom.app M ≫
        (homologyFunctor B p).map (β.app ((singleFunctor A 0).obj M)) := by
  let S := (singleFunctor A 0).obj M
  let h := (((singleFunctors A).shiftIso (-q) q 0 (by omega)).inv.app M)
  let H := homologyFunctor B r
  let e := (homologyFunctor B 0).shiftIso (-q) r p (by omega)
  have h₀ : H.map (β.app ((singleFunctor A q).obj M)) ≫ H.map (Ψ.map h) =
      H.map (Φ.map h) ≫ H.map (β.app (S⟦-q⟧)) := by
    simpa only [← H.map_comp] using congrArg (fun f => H.map f) (β.naturality h).symm
  have h₁ : H.map (β.app (S⟦-q⟧)) ≫ H.map ((Ψ.commShiftIso (-q)).hom.app S) =
      H.map ((Φ.commShiftIso (-q)).hom.app S) ≫ H.map ((β.app S)⟦-q⟧') := by
    simpa only [← H.map_comp] using
      congrArg (fun f => H.map f) (β.shift_app_comm (-q) S).symm
  have h₂ : H.map ((β.app S)⟦-q⟧') ≫ e.hom.app (Ψ.obj S) =
      e.hom.app (Φ.obj S) ≫ (homologyFunctor B p).map (β.app S) := by
    exact e.hom.naturality (β.app S)
  change H.map (β.app ((singleFunctor A q).obj M)) ≫
      (H.map (Ψ.map h) ≫ H.map ((Ψ.commShiftIso (-q)).hom.app S) ≫
        e.hom.app (Ψ.obj S)) =
    (H.map (Φ.map h) ≫ H.map ((Φ.commShiftIso (-q)).hom.app S) ≫
        e.hom.app (Φ.obj S)) ≫ (homologyFunctor B p).map (β.app S)
  simpa only [Category.assoc] using threeSquares
    (H.map (Φ.map h)) (H.map ((Φ.commShiftIso (-q)).hom.app S))
    (e.hom.app (Φ.obj S)) (H.map (Ψ.map h))
    (H.map ((Ψ.commShiftIso (-q)).hom.app S)) (e.hom.app (Ψ.obj S))
    (H.map (β.app ((singleFunctor A q).obj M))) (H.map (β.app (S⟦-q⟧)))
    (H.map ((β.app S)⟦-q⟧')) ((homologyFunctor B p).map (β.app S)) h₀ h₁ h₂

/-- **Coefficient square in the sum degree.** The usual reader in
degree \(p+q\) satisfies the same square without a separate index equality.

Source: derived here. -/
@[reassoc]
theorem singleFunctorCompHomologyFunctorShiftIso_coefficient_naturality
    (β : Φ ⟶ Ψ) [β.CommShift ℤ] (p q : ℤ) (M : A) :
    (homologyFunctor B (p + q)).map (β.app ((singleFunctor A q).obj M)) ≫
        (singleFunctorCompHomologyFunctorShiftIso Ψ p q).hom.app M =
      (singleFunctorCompHomologyFunctorShiftIso Φ p q).hom.app M ≫
        (homologyFunctor B p).map (β.app ((singleFunctor A 0).obj M)) := by
  exact singleFunctorCompHomologyFunctorShiftIsoOfEq_coefficient_naturality
    β p q (p + q) rfl M

end CategoryTheory.DerivedCategory.Plus
