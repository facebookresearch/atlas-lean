/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactSourceAcyclicityCriterion
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactSourceCoefficientNaturality

/-!
# Canonical comparison isomorphisms from injective acyclicity

An original coefficient isomorphism and coefficient acyclicity on source
injectives make each existing comparison map invertible. The resulting
natural isomorphism has that same map as its forward direction. Its inverse
retains degree-zero normalization, arbitrary coefficient squares and specified
original cochain readers. The underlying map still has no acyclicity premise.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uA vA uB vB uD vD uI

namespace CategoryTheory.Functor.RightDerived

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasInjectiveResolutions A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasInjectiveResolutions B]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S : A ⥤ B) [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  (P : A ⥤ D) [P.Additive] [PreservesFiniteLimits P]
  (F : B ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  (e : P ≅ S ⋙ F)
  (hA : ∀ I : A, Injective I → ∀ n : ℕ,
    IsZero ((F.rightDerived (n + 1)).obj (S.obj I)))

/-- The canonical natural isomorphism is the existing comparison map made invertible. -/
def rightDerivedExactSourceIso (n : ℕ) : P.rightDerived n ≅ S ⋙ F.rightDerived n := by
  letI := rightDerivedExactSourceMap_isIso_of_injective_acyclicity S P F e hA n
  exact asIso (rightDerivedExactSourceMap S P F e.hom n)

/-- The forward map retains the original acyclicity-independent comparison. -/
@[simp]
theorem rightDerivedExactSourceIso_hom (n : ℕ) :
    (rightDerivedExactSourceIso S P F e hA n).hom =
      rightDerivedExactSourceMap S P F e.hom n := rfl

/-- Degree-zero inverse normalization retains the original coefficient inverse. -/
@[reassoc]
theorem rightDerivedExactSourceIso_inv_zero_normalization :
    (rightDerivedExactSourceIso S P F e hA 0).inv ≫ P.rightDerivedZeroIsoSelf.hom =
      (precompTargetZeroIso S F).hom ≫ e.inv := by
  have h : (rightDerivedExactSourceIso S P F e hA 0).hom ≫
      (precompTargetZeroIso S F).hom = P.rightDerivedZeroIsoSelf.hom ≫ e.hom := by
    exact rightDerivedExactSourceMap_zero_normalization S P F e.hom
  apply (cancel_mono e.hom).mp
  calc
    _ = (rightDerivedExactSourceIso S P F e hA 0).inv ≫
        (P.rightDerivedZeroIsoSelf.hom ≫ e.hom) := Category.assoc _ _ _
    _ = (rightDerivedExactSourceIso S P F e hA 0).inv ≫
        ((rightDerivedExactSourceIso S P F e hA 0).hom ≫
          (precompTargetZeroIso S F).hom) := by rw [← h]
    _ = (precompTargetZeroIso S F).hom := by
      simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    _ = _ := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Original source and coefficient squares retain the canonical forward maps. -/
@[reassoc]
theorem rightDerivedExactSourceIso_hom_coefficient_square
    (Q : A ⥤ D) [Q.Additive] [PreservesFiniteLimits Q]
    (G : B ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    (f : Q ≅ S ⋙ G)
    (hG : ∀ I : A, Injective I → ∀ n : ℕ,
      IsZero ((G.rightDerived (n + 1)).obj (S.obj I)))
    (β : P ⟶ Q) (τ : F ⟶ G)
    (h : β ≫ f.hom = e.hom ≫ whiskerLeft S τ) (n : ℕ) :
    NatTrans.rightDerived β n ≫ (rightDerivedExactSourceIso S Q G f hG n).hom =
      (rightDerivedExactSourceIso S P F e hA n).hom ≫
        whiskerLeft S (NatTrans.rightDerived τ n) := by
  change NatTrans.rightDerived β n ≫ rightDerivedExactSourceMap S Q G f.hom n =
    rightDerivedExactSourceMap S P F e.hom n ≫ whiskerLeft S (NatTrans.rightDerived τ n)
  rw [rightDerivedExactSourceMap_source_naturality,
    rightDerivedExactSourceMap_coefficient_naturality, h]

/-- The same arbitrary coefficient square is retained by the canonical inverse maps. -/
@[reassoc]
theorem rightDerivedExactSourceIso_inv_coefficient_square
    (Q : A ⥤ D) [Q.Additive] [PreservesFiniteLimits Q]
    (G : B ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    (f : Q ≅ S ⋙ G)
    (hG : ∀ I : A, Injective I → ∀ n : ℕ,
      IsZero ((G.rightDerived (n + 1)).obj (S.obj I)))
    (β : P ⟶ Q) (τ : F ⟶ G)
    (h : β ≫ f.hom = e.hom ≫ whiskerLeft S τ) (n : ℕ) :
    whiskerLeft S (NatTrans.rightDerived τ n) ≫
        (rightDerivedExactSourceIso S Q G f hG n).inv =
      (rightDerivedExactSourceIso S P F e hA n).inv ≫ NatTrans.rightDerived β n := by
  have hf := rightDerivedExactSourceIso_hom_coefficient_square S P F e hA Q G f hG β τ h n
  apply (cancel_epi (rightDerivedExactSourceIso S P F e hA n).hom).mp
  calc
    _ = ((rightDerivedExactSourceIso S P F e hA n).hom ≫
        whiskerLeft S (NatTrans.rightDerived τ n)) ≫
        (rightDerivedExactSourceIso S Q G f hG n).inv := (Category.assoc _ _ _).symm
    _ = (NatTrans.rightDerived β n ≫
        (rightDerivedExactSourceIso S Q G f hG n).hom) ≫
        (rightDerivedExactSourceIso S Q G f hG n).inv := by rw [← hf]
    _ = NatTrans.rightDerived β n := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = _ := by simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The inverse comparison returns the exact same specified original cochain reader. -/
@[reassoc]
theorem cochainReaderExactSourceIso_inv
    {I : Type uI} (c : ComplexShape I) (i : I) (K : HomologicalComplex A c)
    (n : ℕ) (X : A)
    (r : ((P.mapHomologicalComplex c).obj K).homology i ⟶ (P.rightDerived n).obj X) :
    cochainReaderExactSourceTransport S P F e.hom c i K n X r ≫
        (rightDerivedExactSourceIso S P F e hA n).inv.app X = r := by
  change (r ≫ (rightDerivedExactSourceIso S P F e hA n).hom.app X) ≫
    (rightDerivedExactSourceIso S P F e hA n).inv.app X = r
  simp only [Category.assoc, NatIso.hom_inv_id_app, Category.comp_id]

end CategoryTheory.Functor.RightDerived
