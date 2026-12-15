/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# Graded cocycles from original projective-resolution terms

Maps from the degree `k + n` term of one native projective resolution to
the degree `n` term of another give a cochain of degree `k`. The actual
signed differential square makes it a native cocycle. Its augmentation
retains the original degree-`k` term map.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)

/-- The original term maps, extended through the native projective cochain charts. -/
def tailCochain (k : ℕ) (g : ∀ n : ℕ, P.complex.X (k + n) ⟶ Q.complex.X n) :
    Cochain P.cochainComplex Q.cochainComplex (k : ℤ) :=
  Cochain.mk (fun p q hpq =>
    if hq : q ≤ 0 then
      (P.cochainComplexXIso p (k + (-q).toNat) (by omega)).hom ≫ g (-q).toNat ≫
        (Q.cochainComplexXIso q (-q).toNat (by omega)).inv
    else 0)

/-- Every original nonpositive component has the given term map, including degree zero. -/
theorem tailCochain_v_negative (k : ℕ)
    (g : ∀ n : ℕ, P.complex.X (k + n) ⟶ Q.complex.X n) (n : ℕ) :
    (P.tailCochain Q k g).v (-((k + n : ℕ) : ℤ)) (-n) (by omega) =
      (P.cochainComplexXIso (-((k + n : ℕ) : ℤ)) (k + n) rfl).hom ≫ g n ≫
        (Q.cochainComplexXIso (-n) n rfl).inv := by
  simp [tailCochain]

theorem tailCochain_v_positive (k : ℕ)
    (g : ∀ n : ℕ, P.complex.X (k + n) ⟶ Q.complex.X n)
    (p q : ℤ) (hpq : p + k = q) (hq : 0 < q) :
    (P.tailCochain Q k g).v p q hpq = 0 := by
  simp only [tailCochain, Cochain.mk_v, not_le_of_gt hq, dite_false]

/-- The original signed term squares imply the actual native cochain differential is zero. -/
theorem tailCochain_delta (k : ℕ)
    (g : ∀ n : ℕ, P.complex.X (k + n) ⟶ Q.complex.X n)
    (w : ∀ n : ℕ, g (n + 1) ≫ Q.complex.d (n + 1) n +
      ((k : ℤ) + 1).negOnePow • (P.complex.d (k + (n + 1)) (k + n) ≫ g n) = 0) :
    δ (k : ℤ) ((k : ℤ) + 1) (P.tailCochain Q k g) = 0 := by
  apply Cochain.ext
  intro p q hpq
  by_cases hq : q ≤ 0
  · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hq
    have hp : p = -((k + (n + 1) : ℕ) : ℤ) := by omega
    subst p
    rw [δ_v (k : ℤ) ((k : ℤ) + 1) rfl _ _ _ hpq
      (-((k + n : ℕ) : ℤ)) (-((n + 1 : ℕ) : ℤ)) (by omega) (by omega),
      tailCochain_v_negative P Q k g (n + 1), tailCochain_v_negative P Q k g n,
      Q.cochainComplex_d (-((n + 1 : ℕ) : ℤ)) (-n) (n + 1) n rfl rfl,
      P.cochainComplex_d (-((k + (n + 1) : ℕ) : ℤ)) (-((k + n : ℕ) : ℤ))
        (k + (n + 1)) (k + n) rfl rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Cochain.zero_v]
    simpa only [Preadditive.comp_add, Preadditive.add_comp,
      Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc,
      comp_zero, zero_comp] using congrArg
        (fun f => (P.cochainComplexXIso (-((k + (n + 1) : ℕ) : ℤ))
          (k + (n + 1)) rfl).hom ≫ f ≫ (Q.cochainComplexXIso (-n) n rfl).inv) (w n)
  · exact (CochainComplex.isZero_of_isStrictlyLE Q.cochainComplex 0 q (by omega)).eq_of_tgt _ _

/-- The actual signed term maps define a native cocycle, rather than a supplied lift. -/
def tailCocycle (k : ℕ)
    (g : ∀ n : ℕ, P.complex.X (k + n) ⟶ Q.complex.X n)
    (w : ∀ n : ℕ, g (n + 1) ≫ Q.complex.d (n + 1) n +
      ((k : ℤ) + 1).negOnePow • (P.complex.d (k + (n + 1)) (k + n) ≫ g n) = 0) :
    Cocycle P.cochainComplex Q.cochainComplex (k : ℤ) :=
  Cocycle.mk (P.tailCochain Q k g) ((k : ℤ) + 1) rfl (P.tailCochain_delta Q k g w)

/-- The original augmented term map is closed by the signed square and the target augmentation. -/
theorem tailTerm_augmentation_closed (k : ℕ)
    (g : ∀ n : ℕ, P.complex.X (k + n) ⟶ Q.complex.X n)
    (w : ∀ n : ℕ, g (n + 1) ≫ Q.complex.d (n + 1) n +
      ((k : ℤ) + 1).negOnePow • (P.complex.d (k + (n + 1)) (k + n) ≫ g n) = 0) :
    P.complex.d (k + 1) k ≫ (g 0 ≫ Q.π.f 0) = 0 := by
  have h : ((k : ℤ) + 1).negOnePow •
      (P.complex.d (k + 1) k ≫ (g 0 ≫ Q.π.f 0)) = 0 := by
    simpa only [Nat.add_zero, Preadditive.add_comp, Linear.units_smul_comp,
      Category.assoc, Q.complex_d_comp_π_f_zero, comp_zero, zero_add, zero_comp] using
      congrArg (fun f => f ≫ Q.π.f 0) (w 0)
  have hs : ((k : ℤ) + 1).negOnePow * ((k : ℤ) + 1).negOnePow = 1 := by
    rw [← Int.negOnePow_add]
    exact Int.negOnePow_even _ ⟨(k : ℤ) + 1, rfl⟩
  simpa only [smul_smul, hs, one_smul, smul_zero] using
    congrArg (fun f => ((k : ℤ) + 1).negOnePow • f) h

/-- The native single-target cocycle of the original augmented term map. -/
def tailAugmentationCocycle (k : ℕ)
    (g : ∀ n : ℕ, P.complex.X (k + n) ⟶ Q.complex.X n)
    (w : ∀ n : ℕ, g (n + 1) ≫ Q.complex.d (n + 1) n +
      ((k : ℤ) + 1).negOnePow • (P.complex.d (k + (n + 1)) (k + n) ≫ g n) = 0) :
    Cocycle P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) (k : ℤ) :=
  Cocycle.toSingleMk ((P.cochainComplexXIso (-k) k rfl).hom ≫ g 0 ≫ Q.π.f 0)
    (by omega) (-((k + 1 : ℕ) : ℤ)) (by omega) (by
      rw [P.cochainComplex_d (-((k + 1 : ℕ) : ℤ)) (-k) (k + 1) k rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc,
        tailTerm_augmentation_closed P Q k g w, comp_zero])

/-- Postcomposition with the actual target augmentation has the original degree-k reader. -/
theorem tailCocycle_postcomp_augmentation (k : ℕ)
    (g : ∀ n : ℕ, P.complex.X (k + n) ⟶ Q.complex.X n)
    (w : ∀ n : ℕ, g (n + 1) ≫ Q.complex.d (n + 1) n +
      ((k : ℤ) + 1).negOnePow • (P.complex.d (k + (n + 1)) (k + n) ≫ g n) = 0) :
    (P.tailCocycle Q k g w).postcomp Q.π' = P.tailAugmentationCocycle Q k g w := by
  apply Subtype.ext
  let e := Cochain.toSingleEquiv (K := P.cochainComplex) (X := Y)
    (p := -k) (q := 0) (n := (k : ℤ)) (by omega)
  apply e.injective
  change e ((P.tailCochain Q k g).comp (Cochain.ofHom Q.π') (add_zero (k : ℤ))) =
    e (e.symm ((P.cochainComplexXIso (-k) k rfl).hom ≫ g 0 ≫ Q.π.f 0))
  rw [e.apply_symm_apply]
  change (P.tailCochain Q k g).v (-k) 0 (by omega) ≫ Q.π'.f 0 ≫
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom = _
  rw [tailCochain_v_negative P Q k g 0, Q.π'_f_zero]
  simp only [Nat.add_zero, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

end CategoryTheory.ProjectiveResolution
