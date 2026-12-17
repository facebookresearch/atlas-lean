/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.CountablePrefixQuotient
public meta import Mathlib.Tactic

/-!
# Finite bands in specified countable products

The original coordinates with M ≤ n < N form a finite product. Their
projection has the original zero extension as a section. The smaller prefix
and this band jointly determine the larger prefix, without any condition on
the factors outside the interval.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

universe uC vC

namespace CategoryTheory.Limits.Pi

/-- The finite set of original indices between two cutoffs. -/
abbrev finiteBandIndex (M N : ℕ) := {n : Fin N // M ≤ n.val}

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (M N : ℕ) (X : ℕ → C) [HasProduct X]
  [HasProduct (fun n : finiteBandIndex M N => X n.1.val)]

/-- Project the original countable product to its finite band. -/
def finiteBandProjection :
    (∏ᶜ X) ⟶ ∏ᶜ (fun n : finiteBandIndex M N => X n.1.val) :=
  Pi.map' (fun n : finiteBandIndex M N => n.1.val) (fun _ => 𝟙 _)

/-- Extend a band by zero in the original countable product. -/
def finiteBandSection :
    (∏ᶜ (fun n : finiteBandIndex M N => X n.1.val)) ⟶ ∏ᶜ X :=
  Pi.lift fun n => if h : M ≤ n ∧ n < N then
    Pi.π (fun k : finiteBandIndex M N => X k.1.val) ⟨⟨n, h.2⟩, h.1⟩ else 0

/-- The band projection retains every original coordinate in the interval. -/
@[reassoc (attr := simp)]
theorem finiteBandProjection_π (n : finiteBandIndex M N) :
    finiteBandProjection M N X ≫ Pi.π _ n = Pi.π X n.1.val := by
  simp only [finiteBandProjection, Pi.map'_comp_π, Category.comp_id]

/-- Zero extension retains precisely the coordinates in the finite band. -/
@[reassoc]
theorem finiteBandSection_π (n : ℕ) :
    finiteBandSection M N X ≫ Pi.π X n =
      if h : M ≤ n ∧ n < N then
        Pi.π (fun k : finiteBandIndex M N => X k.1.val) ⟨⟨n, h.2⟩, h.1⟩ else 0 :=
  Pi.lift_comp_π _ _

/-- The original zero extension is a section of the band projection. -/
@[reassoc (attr := simp)]
theorem finiteBandSection_projection :
    finiteBandSection M N X ≫ finiteBandProjection M N X = 𝟙 _ := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, finiteBandProjection_π, finiteBandSection_π,
    dif_pos (show M ≤ n.1.val ∧ n.1.val < N from ⟨n.2, n.1.isLt⟩),
    Category.id_comp]

/-- Every band projection is epic because its original zero extension is a section. -/
instance finiteBandProjection_epi : Epi (finiteBandProjection M N X) :=
  epi_of_epi_fac (finiteBandSection_projection M N X)

section Prefix

variable [HasProduct (fun k : Fin M => X k.val)]
  [HasProduct (fun k : Fin N => X k.val)]

/-- Zero extension of the band has zero original smaller prefix. -/
@[reassoc (attr := simp)]
theorem finiteBandSection_prefix :
    finiteBandSection M N X ≫ finitePrefixProjection M X = 0 := by
  apply Pi.hom_ext
  intro n
  have hn : ¬ (M ≤ n.val ∧ n.val < N) := by omega
  simp only [finitePrefixProjection, Category.assoc, Pi.map'_comp_π,
    finiteBandSection_π, dif_neg hn, zero_comp, comp_zero]

/-- Restrict a larger finite prefix to the original band coordinates. -/
def finitePrefixBandRestriction :
    (∏ᶜ (fun n : Fin N => X n.val)) ⟶
      ∏ᶜ (fun n : finiteBandIndex M N => X n.1.val) :=
  Pi.map' (fun n : finiteBandIndex M N => n.1) (fun _ => 𝟙 _)

/-- The band projection factors through the original larger prefix projection. -/
@[reassoc (attr := simp)]
theorem finitePrefixProjection_band :
    finitePrefixProjection N X ≫ finitePrefixBandRestriction M N X =
      finiteBandProjection M N X := by
  apply Pi.hom_ext
  intro n
  simp only [finitePrefixProjection, finitePrefixBandRestriction,
    finiteBandProjection, Category.assoc, Pi.map'_comp_π, Category.comp_id]

/-- Equality on the smaller prefix and on the band determines the larger prefix. -/
theorem finitePrefixProjection_eq_of_band {Z : C} (f g : Z ⟶ ∏ᶜ X)
    (hM : f ≫ finitePrefixProjection M X = g ≫ finitePrefixProjection M X)
    (hB : f ≫ finiteBandProjection M N X = g ≫ finiteBandProjection M N X) :
    f ≫ finitePrefixProjection N X = g ≫ finitePrefixProjection N X := by
  apply Pi.hom_ext
  intro n
  by_cases hn : n.val < M
  · have h := congrArg (fun t => t ≫ Pi.π (fun k : Fin M => X k.val) ⟨n.val, hn⟩) hM
    simpa only [finitePrefixProjection, Category.assoc, Pi.map'_comp_π,
      Category.comp_id] using h
  · have hm : M ≤ n.val := by omega
    have h := congrArg (fun t => t ≫
      Pi.π (fun k : finiteBandIndex M N => X k.1.val) ⟨n, hm⟩) hB
    simpa only [finitePrefixProjection, finiteBandProjection, Category.assoc,
      Pi.map'_comp_π, Category.comp_id] using h

/-- Vanishing of the smaller prefix and band forces vanishing of the larger prefix. -/
theorem finitePrefixProjection_zero_of_band {Z : C} (f : Z ⟶ ∏ᶜ X)
    (hM : f ≫ finitePrefixProjection M X = 0)
    (hB : f ≫ finiteBandProjection M N X = 0) :
    f ≫ finitePrefixProjection N X = 0 := by
  simpa only [zero_comp] using finitePrefixProjection_eq_of_band M N X f 0
    (by simpa only [zero_comp] using hM) (by simpa only [zero_comp] using hB)

end Prefix

section Restriction

variable (P : ℕ) (hNP : N ≤ P)
  [HasProduct (fun n : finiteBandIndex M P => X n.1.val)]

/-- Forget the original band coordinates beyond the smaller upper cutoff. -/
def finiteBandRestriction :
    (∏ᶜ (fun n : finiteBandIndex M P => X n.1.val)) ⟶
      ∏ᶜ (fun n : finiteBandIndex M N => X n.1.val) :=
  Pi.map' (fun n : finiteBandIndex M N =>
    (⟨⟨n.1.val, lt_of_lt_of_le n.1.isLt hNP⟩, n.2⟩ : finiteBandIndex M P))
    (fun _ => 𝟙 _)

/-- A band restriction preserves every retained original coordinate. -/
@[reassoc (attr := simp)]
theorem finiteBandRestriction_π (n : finiteBandIndex M N) :
    finiteBandRestriction M N X P hNP ≫ Pi.π _ n =
      Pi.π (fun k : finiteBandIndex M P => X k.1.val)
        ⟨⟨n.1.val, lt_of_lt_of_le n.1.isLt hNP⟩, n.2⟩ := by
  simp only [finiteBandRestriction, Pi.map'_comp_π, Category.comp_id]

/-- Restricting the larger band projection recovers the smaller original projection. -/
@[reassoc (attr := simp)]
theorem finiteBandProjection_restriction :
    finiteBandProjection M P X ≫ finiteBandRestriction M N X P hNP =
      finiteBandProjection M N X := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, finiteBandRestriction_π, finiteBandProjection_π]

end Restriction

end CategoryTheory.Limits.Pi

