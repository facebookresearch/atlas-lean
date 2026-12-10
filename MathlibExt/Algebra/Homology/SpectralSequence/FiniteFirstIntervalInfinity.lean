/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.FiniteFirstInterval
public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageStableQuotient

/-!
# The genuine initial-page quotient of a finite first-coordinate strip

The support bound earns simultaneous stabilization of the actual recursive
cycle and boundary subobjects. Their intersection/union quotient is therefore
the original native page at `max r₀ (b-a+1)`. At one position the two local
differential bounds give a sharper comparison.

These are comparisons for the native initial-page quotient, formed from its
actual kernels and pullbacks. They do not assert a comparison to a filtration
on the cohomology of a total, or identify another spectral-sequence infinity
construction with this quotient.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CategoryTheory.SpectralSequence

/-- The first possible uniform stationary page allowed by the starting page and strip width. -/
def firstIntervalStablePage (r₀ a b : ℤ) : ℤ := max r₀ (b - a + 1)

/-- Its actual nonnegative offset in the initial-page cycle tower. -/
def firstIntervalStableOffset (r₀ a b : ℤ) : ℕ :=
  (firstIntervalStablePage r₀ a b - r₀).toNat

theorem firstIntervalStablePage_ge_start (r₀ a b : ℤ) :
    r₀ ≤ firstIntervalStablePage r₀ a b := le_max_left _ _

theorem firstIntervalStablePage_gt_width (r₀ a b : ℤ) :
    b - a < firstIntervalStablePage r₀ a b := by
  unfold firstIntervalStablePage
  omega

/-- The natural offset recovers that same integer page, including negative starting pages. -/
theorem firstIntervalStableOffset_page (r₀ a b : ℤ) :
    r₀ + (firstIntervalStableOffset r₀ a b : ℤ) = firstIntervalStablePage r₀ a b := by
  unfold firstIntervalStableOffset
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr (firstIntervalStablePage_ge_start r₀ a b))]
  omega

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C] {r₀ : ℤ}
  (S : CohomologicalSpectralSequence C r₀) (a b : ℤ)
  (hS : S.FirstIntervalSupported r₀ a b le_rfl) (i : ℤ × ℤ)

/-- The actual infinite cycles are the original finite stage once the strip bound is reached. -/
theorem firstIntervalCyclesInfinity_eq : initialPageCyclesInfinity S i =
    initialPageCycleSubobject S i (firstIntervalStableOffset r₀ a b) := by
  apply initialPageCyclesInfinity_eq_of_stableOffset
  intro k hk
  have hR := firstIntervalStableOffset_page r₀ a b
  have hw := firstIntervalStablePage_gt_width r₀ a b
  exact S.firstInterval_d_eq_zero a b hS (r₀ + k) (by omega) (by omega) _ _

/-- The actual infinite boundaries are the same finite-stage kernel at that bound. -/
theorem firstIntervalBoundariesInfinity_eq : initialPageBoundariesInfinity S i =
    initialPageBoundarySubobject S i (firstIntervalStableOffset r₀ a b) := by
  apply initialPageBoundariesInfinity_eq_of_stableOffset
  intro k hk
  have hR := firstIntervalStableOffset_page r₀ a b
  have hw := firstIntervalStablePage_gt_width r₀ a b
  exact S.firstInterval_d_eq_zero a b hS (r₀ + k) (by omega) (by omega) _ _

/-- Any chosen page beyond the uniform strip width computes the actual infinite quotient. -/
def firstIntervalInfinityIsoAt (R : ℤ) (hR : r₀ ≤ R) (hwidth : b - a < R) :
    initialPageInfinity S i ≅ (S.page R hR).X i :=
  initialPageInfinityIsoAtStableOffset S i (R - r₀).toNat
    (fun k hk => by
      have hpage : r₀ + (((R - r₀).toNat : ℕ) : ℤ) = R := by omega
      exact S.firstInterval_d_eq_zero a b hS (r₀ + k) (by omega) (by omega) _ _)
    (fun k hk => by
      have hpage : r₀ + (((R - r₀).toNat : ℕ) : ℤ) = R := by omega
      exact S.firstInterval_d_eq_zero a b hS (r₀ + k) (by omega) (by omega) _ _) ≪≫
    S.pageXIsoOfEq i (r₀ + (((R - r₀).toNat : ℕ) : ℤ)) R (by omega) (by omega)

/-- The strip itself earns a canonical uniform comparison, with no infinity-object premise. -/
def firstIntervalInfinityIso : initialPageInfinity S i ≅
    (S.page (firstIntervalStablePage r₀ a b)
      (firstIntervalStablePage_ge_start r₀ a b)).X i :=
  S.firstIntervalInfinityIsoAt a b hS i (firstIntervalStablePage r₀ a b)
    (firstIntervalStablePage_ge_start r₀ a b) (firstIntervalStablePage_gt_width r₀ a b)

/-- At one position, the original incoming and outgoing distances give the sharper infinity chart. -/
def firstIntervalSpotInfinityIsoAt (R : ℤ) (hR : r₀ ≤ R)
    (hin : i.1 - a < R) (hout : b - i.1 < R) :
    initialPageInfinity S i ≅ (S.page R hR).X i :=
  initialPageInfinityIsoAtStableOffset S i (R - r₀).toNat
    (fun k hk => by
      have hpage : r₀ + (((R - r₀).toNat : ℕ) : ℤ) = R := by omega
      exact S.firstInterval_incoming_eq_zero a b hS (r₀ + k) (by omega) i (by omega))
    (fun k hk => by
      have hpage : r₀ + (((R - r₀).toNat : ℕ) : ℤ) = R := by omega
      exact S.firstInterval_outgoing_eq_zero a b hS (r₀ + k) (by omega) i (by omega)) ≪≫
    S.pageXIsoOfEq i (r₀ + (((R - r₀).toNat : ℕ) : ℤ)) R (by omega) (by omega)

/-- The genuine native infinity quotient retains the same finite first-coordinate support. -/
theorem firstIntervalInfinity_isZero (p q : ℤ) (hp : p < a ∨ b < p) :
    IsZero (initialPageInfinity S (p, q)) :=
  (S.firstIntervalSupported_of_start a b hS (firstIntervalStablePage r₀ a b)
    (firstIntervalStablePage_ge_start r₀ a b) p q hp).of_iso
      (S.firstIntervalInfinityIso a b hS (p, q))

/-- Every infinite-page total-degree diagonal also has finite actual nonzero support. -/
theorem finite_nonzero_initialInfinity_diagonal (n : ℤ) :
    {pq : ℤ × ℤ | pq.1 + pq.2 = n ∧ ¬ IsZero (initialPageInfinity S pq)}.Finite := by
  classical
  apply ((Set.finite_Icc a b).image (fun p : ℤ => (p, n - p))).subset
  rintro ⟨p, q⟩ ⟨hn, hne⟩
  have hp : a ≤ p ∧ p ≤ b := by
    constructor
    · by_contra h
      exact hne (S.firstIntervalInfinity_isZero a b hS p q (Or.inl (by omega)))
    · by_contra h
      exact hne (S.firstIntervalInfinity_isZero a b hS p q (Or.inr (by omega)))
  refine ⟨p, hp, ?_⟩
  apply Prod.ext
  · rfl
  · dsimp
    omega

end CategoryTheory.SpectralSequence
