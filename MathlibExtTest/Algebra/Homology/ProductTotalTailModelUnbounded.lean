/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalTailModelTotal
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# An unbounded native product-total model with both differentials

The nonnegative resolution cells are copies of the integer module, and
the first coordinate ranges over every integer. Alternating multiplication
by two gives nonzero differentials on both axes. The original total and
its actual kernel tails therefore exercise the full native model map
without a uniform upper support bound on either axis.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace MathlibExtTest.ProductTotalTailModelUnbounded

/-- Every nonnegative resolution degree retains the same nonzero integer module. -/
def cell (r : ℤ) : ModuleCat ℤ :=
  if 0 ≤ r then ModuleCat.of ℤ ℤ else 0

/-- The actual opposite-category resolution differential alternates two and zero. -/
def resolutionDifferential (r : ℤ) : Opposite.op (cell (r + 1)) ⟶ Opposite.op (cell r) :=
  if h : 0 ≤ r ∧ r % 2 = 0 then
    (2 : ℤ) • eqToHom (by
      have hr : 0 ≤ r + 1 := by omega
      simp only [cell, if_pos h.1, if_pos hr])
  else 0

/-- The nonnegative resolution complex has genuinely nonzero alternating maps. -/
def resolutionRow : ChainComplex (ModuleCat ℤ)ᵒᵖ ℤ :=
  ChainComplex.of (fun r => Opposite.op (cell r)) resolutionDifferential (by
    intro r
    by_cases h : 0 ≤ r ∧ r % 2 = 0
    · have h' : ¬ (0 ≤ r + 1 ∧ (r + 1) % 2 = 0) := by omega
      simp only [resolutionDifferential, dif_pos h, dif_neg h', zero_comp]
    · simp only [resolutionDifferential, dif_neg h, comp_zero])

/-- Multiplication by two on alternating first-coordinate arrows commutes
with the actual resolution differential. -/
def horizontalDifferential (i : ℤ) : resolutionRow ⟶ resolutionRow :=
  if i % 2 = 0 then (2 : ℤ) • 𝟙 resolutionRow else 0

/-- This is the actual bicomplex, with no omitted first-coordinate cells. -/
def bicomplex : HomologicalComplex₂ (ModuleCat ℤ)ᵒᵖ (.down ℤ) (.down ℤ) :=
  ChainComplex.of (fun _ => resolutionRow) horizontalDifferential (by
    intro i
    by_cases h : i % 2 = 0
    · have h' : (i + 1) % 2 ≠ 0 := by omega
      simp only [horizontalDifferential, if_pos h, if_neg h', zero_comp]
    · simp only [horizontalDifferential, if_neg h, comp_zero])

/-- Native products of integer modules supply the given opposite-category total. -/
instance bicomplex_hasTotal : bicomplex.HasTotal (.down ℤ) := by
  intro n
  infer_instance

/-- Only negative resolution degrees vanish in the actual bicomplex. -/
theorem negativeSupport (i r : ℤ) (hr : r < 0) : IsZero ((bicomplex.X i).X r) := by
  change IsZero (Opposite.op (cell r))
  dsimp only [cell]
  rw [if_neg (show ¬ 0 ≤ r by omega)]
  exact (isZero_zero (ModuleCat ℤ)).op

/-- Every nonnegative resolution cell remains nonzero. -/
theorem cell_not_isZero (r : ℤ) (hr : 0 ≤ r) : ¬ IsZero (cell r) := by
  intro h
  have h' : IsZero (ModuleCat.of ℤ ℤ) := by simpa only [cell, if_pos hr] using h
  letI : Subsingleton ℤ := ModuleCat.subsingleton_of_isZero h'
  have : (0 : ℤ) = 1 := Subsingleton.elim _ _
  exact (zero_ne_one : (0 : ℤ) ≠ 1) this

/-- The example has no uniform finite bound on the actual resolution coordinate. -/
theorem no_resolution_upper_bound :
    ¬ ∃ N : ℕ, ∀ i r : ℤ, (N : ℤ) ≤ r → IsZero ((bicomplex.X i).X r) := by
  rintro ⟨N, hN⟩
  have h := (hN 0 (N : ℤ) le_rfl).unop
  exact cell_not_isZero (N : ℤ) (by omega) h

/-- The first coordinate is also unbounded, while resolution degree zero stays nonzero. -/
theorem no_first_coordinate_upper_bound :
    ¬ ∃ N : ℤ, ∀ i r : ℤ, N ≤ i → IsZero ((bicomplex.X i).X r) := by
  rintro ⟨N, hN⟩
  have h := (hN N 0 le_rfl).unop
  exact cell_not_isZero 0 le_rfl h

/-- The original horizontal arrow at one to zero is multiplication by two. -/
theorem horizontal_two :
    (bicomplex.d 1 0).f 0 = (2 : ℤ) • 𝟙 (Opposite.op (cell 0)) := by
  change (ChainComplex.of.d (fun _ : ℤ => resolutionRow)
    horizontalDifferential (0 + 1) 0).f 0 = _
  rw [ChainComplex.of_d]
  simp only [horizontalDifferential, Int.zero_emod, if_pos rfl,
    HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f]

/-- The original resolution arrow at one to zero is multiplication by two. -/
theorem resolution_two :
    (bicomplex.X 0).d 1 0 =
      (2 : ℤ) • eqToHom (show Opposite.op (cell 1) = Opposite.op (cell 0) by
        simp only [cell, if_pos (show (0 : ℤ) ≤ 1 by omega), if_pos le_rfl]) := by
  change ChainComplex.of.d (fun r : ℤ => Opposite.op (cell r))
    resolutionDifferential (0 + 1) 0 = _
  rw [ChainComplex.of_d]
  simp only [resolutionDifferential, Int.zero_emod, dif_pos ⟨le_rfl, rfl⟩]

/-- The actual kernel-tail sequence, including every original native successor. -/
def kernelSequence :
    SpectralSequence (ModuleCat ℤ) (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 :=
  productTotalKernelSpectralSequence bicomplex negativeSupport

/-- The computed original-tail comparison is available for this genuinely unbounded bicomplex. -/
def modelIso : bicomplex.dualResolutionTailSpectralSequence ≅ kernelSequence :=
  productTotalSpectralSequenceModelIso bicomplex negativeSupport

example (p q : ℤ) :
    (modelIso.hom.hom 1 le_rfl).f (p, q) ≫
        (kernelSequence.page 1).d (p, q) (p + 1, q) =
      (bicomplex.dualResolutionTailSpectralSequence.page 1).d (p, q) (p + 1, q) ≫
        (modelIso.hom.hom 1 le_rfl).f (p + 1, q) :=
  productTotalSpectralSequenceModelIso_firstDifferential bicomplex negativeSupport p q

example (r r' : ℤ) (pq : ℤ × ℤ) (hrr' : r + 1 = r') (hr : 1 ≤ r) :
    homologyMap (modelIso.hom.hom r hr) pq ≫
        (kernelSequence.iso r r' pq hrr' hr).hom =
      (bicomplex.dualResolutionTailSpectralSequence.iso r r' pq hrr' hr).hom ≫
        (modelIso.hom.hom r' (by omega)).f pq :=
  productTotalSpectralSequenceModelIso_successor bicomplex negativeSupport r r' pq hrr' hr

example (n : ℤ) :
    ((productTotalSpectralObjectModelIso bicomplex negativeSupport).hom.hom n).app
        (CategoryTheory.ComposableArrows.mk₁
          (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≫
        (productTotalKernelFullHomologyIso bicomplex negativeSupport n).hom =
      (bicomplex.dualResolutionTailSpectralObjectFullIso n).hom :=
  productTotalSpectralObjectModelIso_full bicomplex negativeSupport n

end MathlibExtTest.ProductTotalTailModelUnbounded
