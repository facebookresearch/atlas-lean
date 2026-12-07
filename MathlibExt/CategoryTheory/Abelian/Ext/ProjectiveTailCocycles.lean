/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveProductCoordinates

meta import Mathlib.Tactic.NormNum

/-!
# Degree-two tail lifts on projective resolutions

Maps from term `n + 2` of one resolution to term `n` of another resolution,
commuting with the differentials, form a homogeneous cocycle of degree two.
The extension to integer-indexed cochain complexes is zero above degree
zero. The product component of this cocycle is the given tail map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
  CochainComplex CochainComplex.HomComplex

universe u v w

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : C}

/-- Extend a two-term tail map to a homogeneous degree-two cochain. -/
def twoTailCochain (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (a : ∀ n : ℕ, P.complex.X (2 + n) ⟶ Q.complex.X n) :
    Cochain P.cochainComplex Q.cochainComplex 2 :=
  Cochain.mk (fun i j hij => if hj : j ≤ 0 then
    (P.cochainComplexXIso i (2 + (-j).toNat) (by omega)).hom ≫
      a (-j).toNat ≫ (Q.cochainComplexXIso j (-j).toNat (by omega)).inv
    else 0)

/-- On the nonpositive terms, the cochain is the original tail map. -/
theorem twoTailCochain_v (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (a : ∀ n : ℕ, P.complex.X (2 + n) ⟶ Q.complex.X n) (n : ℕ) :
    (twoTailCochain P Q a).v (-((2 + n : ℕ) : ℤ)) (-(n : ℤ)) (by omega) =
      (P.cochainComplexXIso (-((2 + n : ℕ) : ℤ)) (2 + n) rfl).hom ≫ a n ≫
        (Q.cochainComplexXIso (-(n : ℤ)) n rfl).inv := by
  simp [twoTailCochain, Cochain.mk_v]

private theorem cochainComplex_X_positive (P : ProjectiveResolution X)
    (i : ℤ) (hi : 0 < i) : IsZero (P.cochainComplex.X i) :=
  P.complex.isZero_extend_X ComplexShape.embeddingDownNat i (by
    intro n
    change -(n : ℤ) ≠ i
    omega)

/-- Commuting with the two tail differentials is precisely the degree-two cycle equation. -/
theorem twoTailCochain_cycle (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (a : ∀ n : ℕ, P.complex.X (2 + n) ⟶ Q.complex.X n)
    (ha : ∀ n : ℕ, P.complex.d (2 + (n + 1)) (2 + n) ≫ a n =
      a (n + 1) ≫ Q.complex.d (n + 1) n) :
    δ 2 3 (twoTailCochain P Q a) = 0 := by
  ext i j hij
  by_cases hj : j ≤ 0
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = -(n : ℤ) := ⟨(-j).toNat, by omega⟩
    have hi' : i = -((2 + (n + 1) : ℕ) : ℤ) := by omega
    subst i
    rw [Cochain.δ_v 2 3 rfl _ _ _ (by omega) (-((n + 1 : ℕ) : ℤ))
      (-((2 + n : ℕ) : ℤ)) (by omega) (by omega)]
    rw [twoTailCochain_v P Q a (n + 1), twoTailCochain_v P Q a n,
      Q.cochainComplex_d _ _ (n + 1) n rfl rfl,
      P.cochainComplex_d _ _ (2 + (n + 1)) (2 + n) rfl rfl]
    have hsign : (3 : ℤ).negOnePow = (-1 : ℤˣ) := by norm_num
    simp only [Cochain.zero_v, Category.assoc, Iso.inv_hom_id_assoc, hsign]
    change (P.cochainComplexXIso _ _ rfl).hom ≫ a (n + 1) ≫
        Q.complex.d (n + 1) n ≫ (Q.cochainComplexXIso _ _ rfl).inv +
      (-1 : ℤ) • ((P.cochainComplexXIso _ _ rfl).hom ≫
        P.complex.d (2 + (n + 1)) (2 + n) ≫ a n ≫
          (Q.cochainComplexXIso _ _ rfl).inv) = 0
    have hcomp :
        (P.cochainComplexXIso (-((2 + (n + 1) : ℕ) : ℤ)) (2 + (n + 1)) rfl).hom ≫
          P.complex.d (2 + (n + 1)) (2 + n) ≫ a n ≫
            (Q.cochainComplexXIso (-(n : ℤ)) n rfl).inv =
        (P.cochainComplexXIso (-((2 + (n + 1) : ℕ) : ℤ)) (2 + (n + 1)) rfl).hom ≫
          a (n + 1) ≫ Q.complex.d (n + 1) n ≫
            (Q.cochainComplexXIso (-(n : ℤ)) n rfl).inv := by
      simpa only [Category.assoc] using congrArg
        (fun t => (P.cochainComplexXIso (-((2 + (n + 1) : ℕ) : ℤ)) (2 + (n + 1)) rfl).hom ≫
          t ≫ (Q.cochainComplexXIso (-(n : ℤ)) n rfl).inv) (ha n)
    rw [hcomp]
    simp only [neg_one_smul, add_neg_cancel]
  · exact (cochainComplex_X_positive Q j (by omega)).eq_of_tgt _ _

/-- A commuting two-term tail map gives a degree-two cocycle of projective resolutions. -/
def twoTailCocycle (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (a : ∀ n : ℕ, P.complex.X (2 + n) ⟶ Q.complex.X n)
    (ha : ∀ n : ℕ, P.complex.d (2 + (n + 1)) (2 + n) ≫ a n =
      a (n + 1) ≫ Q.complex.d (n + 1) n) :
    Cocycle P.cochainComplex Q.cochainComplex 2 :=
  Cocycle.mk (twoTailCochain P Q a) 3 rfl (twoTailCochain_cycle P Q a ha)

variable [HasExt.{w} C]

/-- Multiplication by the degree-two lift uses its original component in every degree. -/
theorem projectiveProductComponent_twoTailCocycle (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y)
    (a : ∀ n : ℕ, P.complex.X (2 + n) ⟶ Q.complex.X n)
    (ha : ∀ n : ℕ, P.complex.d (2 + (n + 1)) (2 + n) ≫ a n =
      a (n + 1) ≫ Q.complex.d (n + 1) n) (n : ℕ) :
    Ext.projectiveProductComponent P Q 2 n (twoTailCocycle P Q a ha) = a n := by
  dsimp only [Ext.projectiveProductComponent, twoTailCocycle]
  rw [twoTailCochain_v]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end CategoryTheory.ProjectiveResolution
