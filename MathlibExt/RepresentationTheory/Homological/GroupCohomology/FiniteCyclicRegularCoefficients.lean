/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicCoefficientQuotients

/-!
# Positive-degree vanishing for actual regular cyclic coefficients

The native group-ring coordinate exactness makes both regular coefficient
short complexes exact. Their positive-degree cohomology therefore vanishes
over every commutative ring. This concerns the actual nontrivial regular action
and the native group-cohomology maps of arbitrary coefficient morphisms.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace Rep.FiniteCyclicGroup

variable (k : Type u) {G : Type u} [CommRing k] [CommGroup G] [Fintype G]
variable (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g)

lemma regularCoefficientOdd_exact : (subCompNormHom (leftRegular k G) g).Exact := by
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  exact leftRegular.range_applyAsHom_sub_eq_ker_norm k g hg

lemma regularCoefficientEven_exact : (normHomCompSub (leftRegular k G) g).Exact := by
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  exact leftRegular.range_norm_eq_ker_applyAsHom_sub k g hg

/-- Odd vanishing is earned from actual generator-difference/norm exactness. -/
lemma isZero_regularCoefficient_odd (n : ℕ) (hn : Odd n) :
    IsZero (groupCohomology (leftRegular k G) n) := by
  have h := (ShortComplex.exact_iff_isZero_homology (subCompNormHom (leftRegular k G) g)).mp
    (regularCoefficientOdd_exact k g hg)
  exact h.of_iso (groupCohomologyIsoOdd (leftRegular k G) g hg n hn)

/-- Positive even vanishing is earned from actual norm/generator-difference exactness. -/
lemma isZero_regularCoefficient_even (n : ℕ) [NeZero n] (hn : Even n) :
    IsZero (groupCohomology (leftRegular k G) n) := by
  have h := (ShortComplex.exact_iff_isZero_homology (normHomCompSub (leftRegular k G) g)).mp
    (regularCoefficientEven_exact k g hg)
  exact h.of_iso (groupCohomologyIsoEven (leftRegular k G) g hg n hn)

/-- Every positive degree of actual regular cyclic cohomology vanishes. -/
lemma isZero_regularCoefficient_positive (n : ℕ) [NeZero n] :
    IsZero (groupCohomology (leftRegular k G) n) := by
  rcases n.even_or_odd with hn | hn
  · exact isZero_regularCoefficient_even k g hg n hn
  · exact isZero_regularCoefficient_odd k g hg n hn

/-- An actual coefficient morphism from the regular representation has zero positive cohomology map. -/
lemma regularCoefficient_map_positive_zero (B : Rep k G) (f : leftRegular k G ⟶ B)
    (n : ℕ) [NeZero n] : groupCohomology.map (MonoidHom.id G) f n = 0 :=
  (isZero_regularCoefficient_positive k g hg n).eq_of_src _ _

end Rep.FiniteCyclicGroup

namespace Rep.FiniteCyclicGroup.PositiveOrder

lemma isZero_positiveOrder_regular (k : Type u) [CommRing k]
    (n : ℕ) [NeZero n] (d : ℕ) [NeZero d] :
    IsZero (groupCohomology (Rep.leftRegular k (Group n)) d) :=
  isZero_regularCoefficient_positive k (generator n) (generator_generates n) d

end Rep.FiniteCyclicGroup.PositiveOrder
