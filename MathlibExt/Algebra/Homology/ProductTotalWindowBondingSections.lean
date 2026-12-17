/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalTailWindowHomologyComparison
public import MathlibExt.CategoryTheory.Preadditive.CountableProductBand

/-! # Original finite-window bonding maps and their degreewise zero-extension sections -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "b" => productTotalNatDiagonal M
local notation "a" => productTotalNatEarlier M
local notation "hr" => productTotalNatDifferential_rows M hneg

/-- Every original bonding component is the actual finite-coordinate restriction. -/
theorem productTotalWindowBonding_f_restriction (p : ℕ) {r s : OrderDual ℕ}
    (f : r ⟶ s) (n : ℤ) :
    letI : ∀ i, HasProduct (X i) := fun i => productTotalNatHasProduct M hneg i
    ((productTotalWindowComplexFunctor M hneg p).map f).f n =
      Pi.finiteBandRestriction p (p + (s : ℕ) + 1) (X n) (p + (r : ℕ) + 1)
        (by have h : (s : ℕ) ≤ (r : ℕ) := leOfHom f; omega) := by
  letI : ∀ i, HasProduct (X i) := fun i => productTotalNatHasProduct M hneg i
  letI : Epi ((productTotalTailWindowProjection M hneg p r).f n) := by
    change Epi ((countableProductBandProjection K X χ b a hr
      p (p + (r : ℕ) + 1)).f n)
    infer_instance
  apply (cancel_epi ((productTotalTailWindowProjection M hneg p r).f n)).1
  have h := congrArg (fun g => g.f n)
    (productTotalTailWindowProjection_naturality M hneg p f)
  simp only [HomologicalComplex.comp_f] at h
  calc
    _ = (productTotalTailWindowProjection M hneg p s).f n := h
    _ = _ := by
      change (kernel.ι (countableProductPrefixProjection K X χ b a hr p)).f n ≫
          (χ n).hom ≫ Pi.finiteBandProjection p (p + (s : ℕ) + 1) (X n) =
        ((kernel.ι (countableProductPrefixProjection K X χ b a hr p)).f n ≫
          (χ n).hom ≫ Pi.finiteBandProjection p (p + (r : ℕ) + 1) (X n)) ≫ _
      simp only [Category.assoc, Pi.finiteBandProjection_restriction]

/-- Zero extension through the original product coordinates gives a degreewise
section of the original finite-window restriction. -/
def productTotalWindowBondingSection (p : ℕ) {r s : OrderDual ℕ} (f : r ⟶ s) (n : ℤ) :
    ((productTotalWindowComplexFunctor M hneg p).obj s).X n ⟶
      ((productTotalWindowComplexFunctor M hneg p).obj r).X n := by
  letI : ∀ i, HasProduct (X i) := fun i => productTotalNatHasProduct M hneg i
  exact Pi.finiteBandSection p (p + (s : ℕ) + 1) (X n) ≫
    Pi.finiteBandProjection p (p + (r : ℕ) + 1) (X n)

/-- The section returns each original finite-window coordinate exactly. -/
theorem productTotalWindowBondingSection_comp (p : ℕ) {r s : OrderDual ℕ}
    (f : r ⟶ s) (n : ℤ) :
    productTotalWindowBondingSection M hneg p f n ≫
        ((productTotalWindowComplexFunctor M hneg p).map f).f n = 𝟙 _ := by
  letI : ∀ i, HasProduct (X i) := fun i => productTotalNatHasProduct M hneg i
  rw [productTotalWindowBonding_f_restriction]
  apply Pi.hom_ext
  intro j
  simp only [productTotalWindowBondingSection, Category.assoc,
    Pi.finiteBandRestriction_π, Pi.finiteBandProjection_π, Pi.finiteBandSection_π,
    Category.id_comp, dif_pos ⟨j.2, j.1.isLt⟩]

/-- The original finite-window bonding maps are split epic in every cochain degree. -/
instance productTotalWindowBonding_f_isSplitEpi (p : ℕ) {r s : OrderDual ℕ}
    (f : r ⟶ s) (n : ℤ) :
    IsSplitEpi (((productTotalWindowComplexFunctor M hneg p).map f).f n) :=
  ⟨⟨{ section_ := productTotalWindowBondingSection M hneg p f n
       id := productTotalWindowBondingSection_comp M hneg p f n }⟩⟩

end HomologicalComplex₂
