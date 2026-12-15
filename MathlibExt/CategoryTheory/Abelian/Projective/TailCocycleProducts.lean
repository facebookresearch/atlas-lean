/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomComplex.ProjectiveResolutionTailCocycle
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCocycleProducts

/-!
# Original term formulas for higher projective Yoneda products

The native Ext class of a graded resolution lift has the original
augmented term as its representative. Its Yoneda product with an actual
native Ext representative reads the corresponding term of the lift.
The representative's closure follows from the original signed square.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex.HomComplex

universe w u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {X Y Z : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)

/-- The native single-target cocycle of an original projective-resolution term map. -/
def termCocycle (n : ℕ) (f : P.complex.X n ⟶ Y)
    (hf : P.complex.d (n + 1) n ≫ f = 0) :
    Cocycle P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ) :=
  Cocycle.toSingleMk ((P.cochainComplexXIso (-n) n rfl).hom ≫ f)
    (by omega) (-((n + 1 : ℕ) : ℤ)) (by omega) (by
      rw [P.cochainComplex_d (-((n + 1 : ℕ) : ℤ)) (-n) (n + 1) n rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, hf, comp_zero])

theorem extMk_cohomologyClass (n : ℕ) (f : P.complex.X n ⟶ Y)
    (hf : P.complex.d (n + 1) n ≫ f = 0) :
    P.extEquivCohomologyClass (P.extMk f (n + 1) rfl hf) =
      CohomologyClass.mk (P.termCocycle n f hf) := by
  rw [P.extEquivCohomologyClass_extMk]
  rfl

/-- The actual graded native lift is read through its actual target augmentation. -/
def tailExtClass (k : ℕ)
    (g : ∀ n : ℕ, P.complex.X (k + n) ⟶ Q.complex.X n)
    (w : ∀ n : ℕ, g (n + 1) ≫ Q.complex.d (n + 1) n +
      ((k : ℤ) + 1).negOnePow • (P.complex.d (k + (n + 1)) (k + n) ≫ g n) = 0) :
    Ext.{w} X Y k := P.extOfResolutionCocycle Q k (P.tailCocycle Q k g w)

/-- Its original augmented degree-k term is the native extMk representative. -/
theorem tailExtClass_eq_extMk (k : ℕ)
    (g : ∀ n : ℕ, P.complex.X (k + n) ⟶ Q.complex.X n)
    (w : ∀ n : ℕ, g (n + 1) ≫ Q.complex.d (n + 1) n +
      ((k : ℤ) + 1).negOnePow • (P.complex.d (k + (n + 1)) (k + n) ≫ g n) = 0) :
    P.tailExtClass Q k g w = P.extMk (g 0 ≫ Q.π.f 0) (k + 1) rfl
      (P.tailTerm_augmentation_closed Q k g w) := by
  apply P.extEquivCohomologyClass.injective
  rw [tailExtClass, extOfResolutionCocycle_cohomologyClass,
    tailCocycle_postcomp_augmentation, extMk_cohomologyClass]
  rfl

/-- The original signed square proves closure of every term read by a second cocycle. -/
theorem tailTerm_comp_closed (k : ℕ)
    (g : ∀ n : ℕ, P.complex.X (k + n) ⟶ Q.complex.X n)
    (w : ∀ n : ℕ, g (n + 1) ≫ Q.complex.d (n + 1) n +
      ((k : ℤ) + 1).negOnePow • (P.complex.d (k + (n + 1)) (k + n) ≫ g n) = 0)
    (n : ℕ) (f : Q.complex.X n ⟶ Z) (hf : Q.complex.d (n + 1) n ≫ f = 0) :
    P.complex.d (k + n + 1) (k + n) ≫ (g n ≫ f) = 0 := by
  have h : ((k : ℤ) + 1).negOnePow •
      (P.complex.d (k + n + 1) (k + n) ≫ (g n ≫ f)) = 0 := by
    simpa only [Nat.add_succ, Preadditive.add_comp, Linear.units_smul_comp,
      Category.assoc, hf, comp_zero, zero_add, zero_comp] using
      congrArg (fun φ => φ ≫ f) (w n)
  have hs : ((k : ℤ) + 1).negOnePow * ((k : ℤ) + 1).negOnePow = 1 := by
    rw [← Int.negOnePow_add]
    exact Int.negOnePow_even _ ⟨(k : ℤ) + 1, rfl⟩
  simpa only [smul_smul, hs, one_smul, smul_zero] using
    congrArg (fun φ => ((k : ℤ) + 1).negOnePow • φ) h

/-- Composition of the original graded lift with a target cocycle retains its actual term map. -/
theorem tailCocycle_comp_termCocycle (k : ℕ)
    (g : ∀ n : ℕ, P.complex.X (k + n) ⟶ Q.complex.X n)
    (w : ∀ n : ℕ, g (n + 1) ≫ Q.complex.d (n + 1) n +
      ((k : ℤ) + 1).negOnePow • (P.complex.d (k + (n + 1)) (k + n) ≫ g n) = 0)
    (n : ℕ) (f : Q.complex.X n ⟶ Z) (hf : Q.complex.d (n + 1) n ≫ f = 0) :
    (P.tailCocycle Q k g w).comp (Q.termCocycle n f hf) (by omega) =
      P.termCocycle (k + n) (g n ≫ f) (P.tailTerm_comp_closed Q k g w n f hf) := by
  apply Subtype.ext
  let e := Cochain.toSingleEquiv (K := P.cochainComplex) (X := Z)
    (p := -((k + n : ℕ) : ℤ)) (q := 0) (n := (k + n : ℕ)) (by omega)
  apply e.injective
  change e ((P.tailCochain Q k g).comp
      (Cochain.toSingleMk ((Q.cochainComplexXIso (-n) n rfl).hom ≫ f) (by omega))
      (by omega)) = e (e.symm ((P.cochainComplexXIso (-((k + n : ℕ) : ℤ))
        (k + n) rfl).hom ≫ g n ≫ f))
  rw [e.apply_symm_apply]
  change ((P.tailCochain Q k g).comp
    (Cochain.toSingleMk ((Q.cochainComplexXIso (-n) n rfl).hom ≫ f) (by omega))
    (by omega)).v (-((k + n : ℕ) : ℤ)) 0 (by omega) ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Z).hom = _
  rw [Cochain.comp_v _ _ _ (-((k + n : ℕ) : ℤ)) (-n) 0 (by omega) (by omega),
    tailCochain_v_negative P Q k g n, Cochain.toSingleMk_v]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The native higher Yoneda product has the original graded lift's degree-n representative. -/
theorem tailExtClass_comp_extMk (k : ℕ)
    (g : ∀ n : ℕ, P.complex.X (k + n) ⟶ Q.complex.X n)
    (w : ∀ n : ℕ, g (n + 1) ≫ Q.complex.d (n + 1) n +
      ((k : ℤ) + 1).negOnePow • (P.complex.d (k + (n + 1)) (k + n) ≫ g n) = 0)
    (n : ℕ) (f : Q.complex.X n ⟶ Z) (hf : Q.complex.d (n + 1) n ≫ f = 0) :
    (P.tailExtClass Q k g w).comp (Q.extMk f (n + 1) rfl hf) rfl =
      P.extMk (g n ≫ f) (k + n + 1) rfl (P.tailTerm_comp_closed Q k g w n f hf) := by
  have h := P.extOfResolutionCocycle_comp Q k n (P.tailCocycle Q k g w)
    (Q.termCocycle n f hf)
  have hβ : Q.extEquivCohomologyClass.symm (CohomologyClass.mk (Q.termCocycle n f hf)) =
      Q.extMk f (n + 1) rfl hf := by
    rw [← extMk_cohomologyClass Q n f hf, Equiv.symm_apply_apply]
  rw [hβ, tailCocycle_comp_termCocycle] at h
  rw [← extMk_cohomologyClass P (k + n) (g n ≫ f)
    (P.tailTerm_comp_closed Q k g w n f hf), Equiv.symm_apply_apply] at h
  exact h

/-- A literal grade equality transports the original composed term through the native index Iso. -/
theorem tailTerm_comp_closed_of_eq (k : ℕ)
    (g : ∀ n : ℕ, P.complex.X (k + n) ⟶ Q.complex.X n)
    (w : ∀ n : ℕ, g (n + 1) ≫ Q.complex.d (n + 1) n +
      ((k : ℤ) + 1).negOnePow • (P.complex.d (k + (n + 1)) (k + n) ≫ g n) = 0)
    (n t : ℕ) (h : k + n = t) (f : Q.complex.X n ⟶ Z)
    (hf : Q.complex.d (n + 1) n ≫ f = 0) :
    P.complex.d (t + 1) t ≫
      ((P.complex.XIsoOfEq h.symm).hom ≫ g n ≫ f) = 0 := by
  cases h
  simpa only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp] using
    P.tailTerm_comp_closed Q k g w n f hf

/-- The actual higher product retains its original term at any equal chosen native grade. -/
theorem tailExtClass_comp_extMk_of_eq (k : ℕ)
    (g : ∀ n : ℕ, P.complex.X (k + n) ⟶ Q.complex.X n)
    (w : ∀ n : ℕ, g (n + 1) ≫ Q.complex.d (n + 1) n +
      ((k : ℤ) + 1).negOnePow • (P.complex.d (k + (n + 1)) (k + n) ≫ g n) = 0)
    (n t : ℕ) (h : k + n = t) (f : Q.complex.X n ⟶ Z)
    (hf : Q.complex.d (n + 1) n ≫ f = 0) :
    (P.tailExtClass Q k g w).comp (Q.extMk f (n + 1) rfl hf) h =
      P.extMk ((P.complex.XIsoOfEq h.symm).hom ≫ g n ≫ f) (t + 1) rfl
        (P.tailTerm_comp_closed_of_eq Q k g w n t h f hf) := by
  cases h
  simpa only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp] using
    P.tailExtClass_comp_extMk Q k g w n f hf

end CategoryTheory.ProjectiveResolution
