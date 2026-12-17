/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalFiniteResolutionNaturality
public import MathlibExt.Algebra.Homology.ProductTotalFiniteResolutionCutCoherence
public import MathlibExt.Algebra.Homology.SingleRowTotalComparison
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Tactic

/-!
# An integer-unbounded input with finite resolution width

Every input degree is the actual integer module. Its differential from $i$ to
$i-1$ is multiplication by two for even $i$ and zero for odd $i$. Consecutive
differentials compose to zero. The native resolution-degree-zero row has width
one but its input is nonzero in every negative degree. The finite-resolution
criterion therefore applies to this actual nonzero-differential unbounded input.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace FiniteResolutionWidthUnboundedInteger

abbrev C := ModuleCat ℤ
abbrev V : C := ModuleCat.of ℤ ℤ

/-- **The actual integer-unbounded differential.** Every even input degree
maps by multiplication by two to its predecessor; all other differential entries
are zero.

Source: derived here. -/
def differential (i j : ℤ) : V ⟶ V :=
  if j + 1 = i ∧ i % 2 = 0 then 2 • 𝟙 V else 0

/-- **The actual unbounded chain complex.** Every integer term is the integer
module; the original alternating predecessor differential squares to zero.
No lower-support assumption is introduced.

Source: derived here. -/
def A : ChainComplex C ℤ where
  X _ := V
  d i j := differential i j
  shape i j hij := by
    dsimp [differential]
    have h : ¬ (j + 1 = i ∧ i % 2 = 0) := by
      intro h
      exact hij h.1
    rw [if_neg h]
  d_comp_d' i j k hij hjk := by
    dsimp [differential]
    by_cases hi : i % 2 = 0
    · have hj : j % 2 ≠ 0 := by omega
      rw [if_pos ⟨hij, hi⟩, if_neg (by intro h; exact hj h.2), comp_zero]
    · rw [if_neg (by intro h; exact hi h.2), zero_comp]

/-- **A nonzero differential in the original input.** The map $A^0\to A^{-1}$
is actual multiplication by two on the integer module.

Source: derived here. -/
lemma differential_zero_neg_one : A.d 0 (-1) = 2 • 𝟙 V := by
  simp [A, differential]

/-- **The actual differential is not zero.** Evaluation at one distinguishes
multiplication by two from zero.

Source: derived here. -/
lemma differential_zero_neg_one_ne_zero : A.d 0 (-1) ≠ 0 := by
  rw [differential_zero_neg_one]
  intro h
  have h1 := congrArg (fun f : V ⟶ V => f.hom (1 : ℤ)) h
  norm_num at h1

/-- **The original terms are nonzero in every integer degree.** A zero-object
assumption would make the identity on the integer module zero, contrary to its
value at one.

Source: derived here. -/
lemma original_term_not_isZero (i : ℤ) : ¬ IsZero (A.X i) := by
  intro hi
  have h : (𝟙 V : V ⟶ V) = 0 := hi.eq_of_src _ _
  have h1 := congrArg (fun f : V ⟶ V => f.hom (1 : ℤ)) h
  norm_num at h1

/-- **No input lower-support bound exists.** Each proposed integer bound has a
nonzero predecessor term, so this input is not covered by the lower-input-bound
criterion.

Source: derived here. -/
lemma original_input_unbounded : ¬ ∃ b : ℤ, ∀ i : ℤ, i < b → IsZero (A.X i) := by
  rintro ⟨b, hb⟩
  exact original_term_not_isZero (b - 1) (hb (b - 1) (by omega))

/-- **The actual single-row double complex.** The original input occupies
resolution degree zero, with the native single-row construction.

Source: derived here. -/
abbrev M : HomologicalComplex₂ C (.down ℤ) (.down ℤ) := singleRow (.down ℤ) A

/-- **The two native resolution support conditions.** All nonzero resolution
coordinates of this original single-row complex vanish, including every
negative coordinate and every coordinate at least one.

Source: derived here. -/
lemma single_row_cell_isZero (p q : ℤ) (hq : q ≠ 0) : IsZero ((M.X p).X q) := by
  have h := HomologicalComplex.isZero_single_obj_X
    (V := ChainComplex C ℤ) (c := ComplexShape.down ℤ) 0 A q hq
  exact (HomologicalComplex.eval C (.down ℤ) p).map_isZero h

/-- **Negative resolution support.** The original single row is zero at every
negative resolution coordinate.

Source: derived here. -/
lemma negative_support : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q) := by
  intro p q hq
  exact single_row_cell_isZero p q (by omega)

/-- **Upper resolution support of width one.** The same original row is zero
at every resolution coordinate $q\ge1$.

Source: derived here. -/
lemma upper_support : ∀ p q : ℤ, (1 : ℤ) ≤ q → IsZero ((M.X p).X q) := by
  intro p q hq
  exact single_row_cell_isZero p q (by omega)

/-- **Earned total for the genuinely unbounded input.** The finite resolution
width supplies the same original total, despite the failure of every input
lower bound.

Source: derived here. -/
def originalHasTotal : M.HasTotal (.down ℤ) :=
  productTotalHasTotal_of_finite_resolution_width (C := Cᵒᵖ) M negative_support 1 upper_support

/-- **The actual wide-prefix projection is invertible.** Every width $L\ge1$
captures the same original total of this unbounded nonzero-differential input.

Source: derived here. -/
lemma original_prefix_isIso (L : ℕ) (hL : 1 ≤ L) :
    letI : M.HasTotal (.down ℤ) := originalHasTotal
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily (C := Cᵒᵖ) M i) :=
      fun i => productTotalNatHasProduct (C := Cᵒᵖ) M negative_support i
    IsIso (countableProductPrefixProjection (M.total (.down ℤ)).unop (productTotalNatFamily (C := Cᵒᵖ) M)
      (productTotalNatTermIso (C := Cᵒᵖ) M negative_support) (productTotalNatDiagonal (C := Cᵒᵖ) M)
      (productTotalNatEarlier (C := Cᵒᵖ) M) (productTotalNatDifferential_rows (C := Cᵒᵖ) M negative_support) L) := by
  letI : M.HasTotal (.down ℤ) := originalHasTotal
  exact productTotalFiniteResolutionPrefix_isIso (C := Cᵒᵖ) M negative_support 1 upper_support L hL

end FiniteResolutionWidthUnboundedInteger
