/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.TotalHomotopy
public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public import MathlibExt.Algebra.Homology.TotalComplexSymmetryDownInt

/-!
# Naturality of the native signed total-homotopy components

An actual compatible square of resolution homotopy components remains
compatible after totalization. The proof keeps the native epsilon factor
and conjugates by the two native total-flip maps.
-/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

noncomputable section

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K L K' L' : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)}
  {f g : K ⟶ L} {f' g' : K' ⟶ L'}
  [K.HasTotal (ComplexShape.down ℤ)] [L.HasTotal (ComplexShape.down ℤ)]
  [K'.HasTotal (ComplexShape.down ℤ)] [L'.HasTotal (ComplexShape.down ℤ)]

@[reassoc]
private theorem totalHomotopy₁Hom_naturality
    (h : Homotopy f g) (h' : Homotopy f' g') (a : K ⟶ K') (b : L ⟶ L')
    (hc : ∀ i j : ℤ, a.f i ≫ h'.hom i j = h.hom i j ≫ b.f j) (n m : ℤ) :
    (total.map a (ComplexShape.down ℤ)).f n ≫
        totalHomotopy₁Hom h' (ComplexShape.down ℤ) n m =
      totalHomotopy₁Hom h (ComplexShape.down ℤ) n m ≫
        (total.map b (ComplexShape.down ℤ)).f m := by
  apply total.hom_ext (ComplexShape.down ℤ)
  intro r q hn
  have hh := congrArg (fun f => f.f q) (hc r (r + 1))
  simp only [HomologicalComplex.comp_f] at hh
  calc
    K.ιTotal (ComplexShape.down ℤ) r q n hn ≫
        (total.map a (ComplexShape.down ℤ)).f n ≫
          totalHomotopy₁Hom h' (ComplexShape.down ℤ) n m =
      ComplexShape.ε₁ (ComplexShape.down ℤ) (ComplexShape.down ℤ)
        (ComplexShape.down ℤ) (r + 1, q) •
          ((a.f r).f q ≫ (h'.hom r (r + 1)).f q ≫
            L'.ιTotalOrZero (ComplexShape.down ℤ) (r + 1) q m) := by
      rw [ιTotal_map_assoc,
        ιTotal_totalHomotopy₁Hom h' (ComplexShape.down ℤ)
          (r + 1) r q n m hn (by simp),
        Linear.comp_units_smul]
    _ = ComplexShape.ε₁ (ComplexShape.down ℤ) (ComplexShape.down ℤ)
        (ComplexShape.down ℤ) (r + 1, q) •
          ((h.hom r (r + 1)).f q ≫ (b.f (r + 1)).f q ≫
            L'.ιTotalOrZero (ComplexShape.down ℤ) (r + 1) q m) := by
      rw [← Category.assoc, hh, Category.assoc]
    _ = K.ιTotal (ComplexShape.down ℤ) r q n hn ≫
        totalHomotopy₁Hom h (ComplexShape.down ℤ) n m ≫
          (total.map b (ComplexShape.down ℤ)).f m := by
      rw [ιTotal_totalHomotopy₁Hom_assoc h (ComplexShape.down ℤ)
        (r + 1) r q n m hn (by simp), Linear.units_smul_comp,
        Category.assoc, ιTotalOrZero_map]

private theorem totalFlipIso_inv_naturality (a : K ⟶ K') :
    total.map a (ComplexShape.down ℤ) ≫ (K'.totalFlipIso (ComplexShape.down ℤ)).inv =
      (K.totalFlipIso (ComplexShape.down ℤ)).inv ≫
        total.map (flipMap a) (ComplexShape.down ℤ) := by
  apply (cancel_mono (K'.totalFlipIso (ComplexShape.down ℤ)).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, totalFlipIso_hom_naturality,
    Iso.inv_hom_id_assoc]

private theorem totalMapHomotopy₂_hom
    (h : Homotopy (flipMap f) (flipMap g)) (n m : ℤ) :
    (totalMapHomotopy₂ (c := ComplexShape.down ℤ) h).hom n m =
      (K.totalFlipIso (ComplexShape.down ℤ)).inv.f n ≫
        totalHomotopy₁Hom h (ComplexShape.down ℤ) n m ≫
          (L.totalFlipIso (ComplexShape.down ℤ)).hom.f m := by
  simp only [totalMapHomotopy₂, totalMapHomotopy₁,
    Homotopy.trans, Homotopy.ofEq, Homotopy.compLeft, Homotopy.compRight,
    Pi.add_apply, Pi.zero_apply, zero_add, add_zero]

/-- Actual compatible resolution homotopies retain their map square after
the native signed totalization, including both flip signs. -/
theorem totalMapHomotopy₂_hom_naturality
    (h : Homotopy (flipMap f) (flipMap g))
    (h' : Homotopy (flipMap f') (flipMap g'))
    (a : K ⟶ K') (b : L ⟶ L')
    (hc : ∀ i j : ℤ, (flipMap a).f i ≫ h'.hom i j =
      h.hom i j ≫ (flipMap b).f j) (n m : ℤ) :
    (total.map a (ComplexShape.down ℤ)).f n ≫
        (totalMapHomotopy₂ (c := ComplexShape.down ℤ) h').hom n m =
      (totalMapHomotopy₂ (c := ComplexShape.down ℤ) h).hom n m ≫
        (total.map b (ComplexShape.down ℤ)).f m := by
  have ha := congrArg (fun f => f.f n) (totalFlipIso_inv_naturality a)
  have hb := congrArg (fun f => f.f m)
    (totalFlipIso_hom_naturality (ComplexShape.down ℤ) b)
  simp only [HomologicalComplex.comp_f] at ha hb
  rw [totalMapHomotopy₂_hom, totalMapHomotopy₂_hom]
  simp only [Category.assoc]
  calc
    (total.map a (ComplexShape.down ℤ)).f n ≫
        (K'.totalFlipIso (ComplexShape.down ℤ)).inv.f n ≫
          totalHomotopy₁Hom h' (ComplexShape.down ℤ) n m ≫
            (L'.totalFlipIso (ComplexShape.down ℤ)).hom.f m =
      (K.totalFlipIso (ComplexShape.down ℤ)).inv.f n ≫
        (total.map (flipMap a) (ComplexShape.down ℤ)).f n ≫
          totalHomotopy₁Hom h' (ComplexShape.down ℤ) n m ≫
            (L'.totalFlipIso (ComplexShape.down ℤ)).hom.f m := by
      rw [← Category.assoc, ha]
      simp only [Category.assoc]
    _ = (K.totalFlipIso (ComplexShape.down ℤ)).inv.f n ≫
        totalHomotopy₁Hom h (ComplexShape.down ℤ) n m ≫
          (total.map (flipMap b) (ComplexShape.down ℤ)).f m ≫
            (L'.totalFlipIso (ComplexShape.down ℤ)).hom.f m := by
      rw [totalHomotopy₁Hom_naturality_assoc h h' (flipMap a) (flipMap b) hc]
    _ = (K.totalFlipIso (ComplexShape.down ℤ)).inv.f n ≫
        totalHomotopy₁Hom h (ComplexShape.down ℤ) n m ≫
          (L.totalFlipIso (ComplexShape.down ℤ)).hom.f m ≫
            (total.map b (ComplexShape.down ℤ)).f m := by
      rw [hb]

end

end HomologicalComplex₂
