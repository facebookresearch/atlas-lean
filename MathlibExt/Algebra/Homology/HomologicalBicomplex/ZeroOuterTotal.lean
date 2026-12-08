/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalRow
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public meta import Lean.Elab.Tactic.Omega

/-!
# Totals with zero outer differentials

A nonnegative bicomplex with zero outer differentials is the coproduct
of its native signed rows placed in total degree. The row inclusions
and universal map use the existing total and extension coordinates.
Only finitely many rows contribute to each degree, so finite coproducts
in the coefficient category suffice.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]
  (B : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
  (hB : ∀ p p' : ℕ, B.d p p' = 0)

/-- The actual horizontal total differential vanishes when the outer differential does. -/
theorem zeroOuter_d₁ (p q n : ℕ) : B.d₁ (ComplexShape.down ℕ) p q n = 0 := by
  change ComplexShape.ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (p, q) •
        ((B.d p ((ComplexShape.down ℕ).next p)).f q ≫ _) = 0
  simp only [hB, HomologicalComplex.zero_f, zero_comp, smul_zero]

/-- A positive inner degree contributes precisely the native signed vertical differential. -/
@[reassoc]
theorem zeroOuter_ι_d_succ (p q n : ℕ) (h : p + q = n) :
    B.ιTotal (ComplexShape.down ℕ) p (q + 1) (n + 1) (by omega) ≫
        (B.total (ComplexShape.down ℕ)).d (n + 1) n =
      ((ComplexShape.down ℕ).ε p • (B.X p).d (q + 1) q) ≫
        B.ιTotal (ComplexShape.down ℕ) p q n h := by
  change B.ιTotal (ComplexShape.down ℕ) p (q + 1) (n + 1) (by omega) ≫
      (B.D₁ (ComplexShape.down ℕ) (n + 1) n +
        B.D₂ (ComplexShape.down ℕ) (n + 1) n) = _
  rw [Preadditive.comp_add, B.ι_D₁, B.ι_D₂, zeroOuter_d₁ B hB, zero_add]
  rw [B.d₂_eq (ComplexShape.down ℕ) p
    (show (ComplexShape.down ℕ).Rel (q + 1) q from rfl) n h]
  change ((ComplexShape.down ℕ).ε p) •
      ((B.X p).d (q + 1) q ≫ B.ιTotal (ComplexShape.down ℕ) p q n h) = _
  rw [Linear.units_smul_comp]

/-- The inner-degree-zero coordinate has zero outgoing total differential. -/
theorem zeroOuter_ι_d_zero (p n : ℕ) :
    B.ιTotal (ComplexShape.down ℕ) p 0 p (Nat.add_zero p) ≫
      (B.total (ComplexShape.down ℕ)).d p n = 0 := by
  change B.ιTotal (ComplexShape.down ℕ) p 0 p (Nat.add_zero p) ≫
      (B.D₁ (ComplexShape.down ℕ) p n + B.D₂ (ComplexShape.down ℕ) p n) = 0
  rw [Preadditive.comp_add, B.ι_D₁, B.ι_D₂, zeroOuter_d₁ B hB]
  rw [B.d₂_eq_zero (ComplexShape.down ℕ) p 0 n (by simp [ComplexShape.down_Rel])]
  exact zero_add 0

/-- The degree component of the canonical inclusion of the signed row in the total. -/
def zeroOuterRowInclusionX (p n : ℕ) :
    (B.totalRow p).X n ⟶ (B.total (ComplexShape.down ℕ)).X n :=
  if hp : p ≤ n then
    (B.totalRowXIso p (n - p) n (by omega)).hom ≫
      B.ιTotal (ComplexShape.down ℕ) p (n - p) n (by omega)
  else 0

/-- Native row coordinates identify the inclusion with the corresponding total injection. -/
@[reassoc (attr := simp)]
theorem zeroOuterRowInclusionX_coordinate (p q n : ℕ) (h : p + q = n) :
    (B.totalRowXIso p q n h).inv ≫ zeroOuterRowInclusionX B p n =
      B.ιTotal (ComplexShape.down ℕ) p q n h := by
  have hp : p ≤ n := by omega
  have hq : n - p = q := by omega
  simp only [zeroOuterRowInclusionX, dif_pos hp, hq, Iso.inv_hom_id_assoc]

/-- The row inclusion commutes with the native chain differentials. -/
theorem zeroOuterRowInclusionX_comm (p n : ℕ) :
    zeroOuterRowInclusionX B p (n + 1) ≫ (B.total (ComplexShape.down ℕ)).d (n + 1) n =
      (B.totalRow p).d (n + 1) n ≫ zeroOuterRowInclusionX B p n := by
  by_cases hp : p ≤ n
  · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hp
    have h : p + q = n := hq.symm
    apply (cancel_epi (B.totalRowXIso p (q + 1) (n + 1) (by omega)).inv).mp
    rw [zeroOuterRowInclusionX_coordinate_assoc,
      zeroOuter_ι_d_succ B hB p q n h,
      B.totalRowXIso_inv_comp_d_assoc p (q + 1) q (n + 1) n (by omega) h,
      zeroOuterRowInclusionX_coordinate]
  · by_cases he : p = n + 1
    · subst p
      have hz := B.totalRow_isZero_X (n + 1) n (by omega)
      have hd : (B.totalRow (n + 1)).d (n + 1) n = 0 := hz.eq_of_tgt _ _
      rw [hd, zero_comp]
      apply (cancel_epi (B.totalRowXIso (n + 1) 0 (n + 1) (Nat.add_zero _)).inv).mp
      rw [zeroOuterRowInclusionX_coordinate_assoc, comp_zero]
      exact zeroOuter_ι_d_zero B hB (n + 1) n
    · have hz := B.totalRow_isZero_X p (n + 1) (by omega)
      exact hz.eq_of_src _ _

/-- The canonical signed-row inclusion into the actual total complex. -/
def zeroOuterRowInclusion (p : ℕ) : B.totalRow p ⟶ B.total (ComplexShape.down ℕ) :=
  ChainComplex.ofHom (zeroOuterRowInclusionX B p) (zeroOuterRowInclusionX_comm B hB p)

/-- A family of signed-row maps defines the degree component of its universal total map. -/
def zeroOuterTotalDescX {K : ChainComplex C ℕ} (f : ∀ p : ℕ, B.totalRow p ⟶ K)
    (n : ℕ) : (B.total (ComplexShape.down ℕ)).X n ⟶ K.X n :=
  B.totalDesc (fun p q h => (B.totalRowXIso p q n h).inv ≫ (f p).f n)

/-- The universal total map has the prescribed value on each native coordinate. -/
@[reassoc (attr := simp)]
theorem ι_zeroOuterTotalDescX {K : ChainComplex C ℕ} (f : ∀ p : ℕ, B.totalRow p ⟶ K)
    (p q n : ℕ) (h : p + q = n) :
    B.ιTotal (ComplexShape.down ℕ) p q n h ≫ zeroOuterTotalDescX B f n =
      (B.totalRowXIso p q n h).inv ≫ (f p).f n := B.ι_totalDesc _ p q h

/-- The universal total map is a chain map, using the zero outer differential. -/
theorem zeroOuterTotalDescX_comm {K : ChainComplex C ℕ}
    (f : ∀ p : ℕ, B.totalRow p ⟶ K) (n : ℕ) :
    zeroOuterTotalDescX B f (n + 1) ≫ K.d (n + 1) n =
      (B.total (ComplexShape.down ℕ)).d (n + 1) n ≫ zeroOuterTotalDescX B f n := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  cases q with
  | zero =>
      have hp : p = n + 1 := by omega
      have hz := B.totalRow_isZero_X p n (by omega)
      have hd : (B.totalRow p).d (n + 1) n = 0 := hz.eq_of_tgt _ _
      rw [ι_zeroOuterTotalDescX_assoc, (f p).comm (n + 1) n, hd,
        zero_comp, comp_zero]
      subst p
      rw [← Category.assoc, zeroOuter_ι_d_zero B hB, zero_comp]
  | succ q =>
      have ht : p + q = n := by omega
      rw [ι_zeroOuterTotalDescX_assoc, (f p).comm (n + 1) n,
        B.totalRowXIso_inv_comp_d_assoc p (q + 1) q (n + 1) n h ht,
        zeroOuter_ι_d_succ_assoc B hB p q n ht, ι_zeroOuterTotalDescX]

/-- The universal map from the actual total to a family target. -/
def zeroOuterTotalDesc {K : ChainComplex C ℕ} (f : ∀ p : ℕ, B.totalRow p ⟶ K) :
    B.total (ComplexShape.down ℕ) ⟶ K :=
  ChainComplex.ofHom (zeroOuterTotalDescX B f) (zeroOuterTotalDescX_comm B hB f)

/-- Each signed-row inclusion recovers the corresponding family member. -/
@[reassoc]
theorem zeroOuterRowInclusion_desc {K : ChainComplex C ℕ}
    (f : ∀ p : ℕ, B.totalRow p ⟶ K) (p : ℕ) :
    zeroOuterRowInclusion B hB p ≫ zeroOuterTotalDesc B hB f = f p := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hp : p ≤ n
  · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hp
    have h : p + q = n := hq.symm
    apply (cancel_epi (B.totalRowXIso p q n h).inv).mp
    change (B.totalRowXIso p q n h).inv ≫
      (zeroOuterRowInclusionX B p n ≫ zeroOuterTotalDescX B f n) = _
    rw [zeroOuterRowInclusionX_coordinate_assoc, ι_zeroOuterTotalDescX]
  · exact (B.totalRow_isZero_X p n (by omega)).eq_of_src _ _

/-- Native coordinate values uniquely determine the universal total map. -/
theorem zeroOuterTotalDesc_unique {K : ChainComplex C ℕ}
    (f : ∀ p : ℕ, B.totalRow p ⟶ K) (g : B.total (ComplexShape.down ℕ) ⟶ K)
    (hg : ∀ p : ℕ, zeroOuterRowInclusion B hB p ≫ g = f p) :
    g = zeroOuterTotalDesc B hB f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  have hp := HomologicalComplex.congr_hom (hg p) n
  change zeroOuterRowInclusionX B p n ≫ g.f n = (f p).f n at hp
  calc
    B.ιTotal (ComplexShape.down ℕ) p q n h ≫ g.f n =
        (B.totalRowXIso p q n h).inv ≫ (zeroOuterRowInclusionX B p n ≫ g.f n) := by
      rw [← zeroOuterRowInclusionX_coordinate B p q n h, Category.assoc]
    _ = (B.totalRowXIso p q n h).inv ≫ (f p).f n := by rw [hp]
    _ = B.ιTotal (ComplexShape.down ℕ) p q n h ≫ (zeroOuterTotalDesc B hB f).f n :=
      (ι_zeroOuterTotalDescX B f p q n h).symm

/-- The total is the coproduct of its native signed rows, without an output isomorphism premise. -/
def zeroOuterRowsCofan : Cofan (fun p : ℕ => B.totalRow p) :=
  Cofan.mk (B.total (ComplexShape.down ℕ)) (zeroOuterRowInclusion B hB)

/-- Finite support in each degree proves the signed-row coproduct universal property. -/
def zeroOuterRowsCofanIsColimit : IsColimit (zeroOuterRowsCofan B hB) :=
  Cofan.IsColimit.mk _ (fun s => zeroOuterTotalDesc B hB s.inj)
    (fun s p => zeroOuterRowInclusion_desc B hB s.inj p)
    (fun s g hg => zeroOuterTotalDesc_unique B hB s.inj g hg)

end HomologicalComplex₂
