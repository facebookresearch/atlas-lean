/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndHigherLiftBifunctor
public import MathlibExtTest.CategoryTheory.Abelian.ZModFourProjectiveSelfExtension

/-!
# Genuine positive higher Yoneda boundaries and noncommuting source coefficients

The published ZMod-four self-extension gives a nonzero native covariant
boundary in every degree: its original `n`-th power maps to the nonzero
`(n+1)`-st power. Its projection-lift quotient and adjacent injection kernel
retain that actual positive class. On the two-residue source, original upper
and lower shifts act noncommutatively on the positive Ext coefficient classes,
and their higher boundary values are actually zero and nonzero respectively.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext.SourceEnd
open MathlibExtTest.ZModFourPeriodic MathlibExtTest.ZModFourPositiveYoneda

namespace MathlibExtTest.SourceEndHigherPositiveYonedaZModFour

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives

/-- **The actual positive self-power has its original degree-raising native boundary.**
For `R=ZMod 4`, the published `residueSelfExtension` and every `n`, the native
source-End boundary sends the actual `selfPower n` to `selfPower (n+1)`.

Source: canonical positive self-extension and its published original Yoneda power composition.
-/
theorem positiveBoundary_value (n : ℕ) :
    (shortExactBoundary residue residueSelfExtension residueSelfExtension_shortExact n).hom
      (selfPower n) = selfPower (n + 1) := by
  change (selfPower n).comp selfClass rfl = selfPower (n + 1)
  simpa only [selfPower, Ext.degreeOneYonedaPower_one] using selfPower_comp n 1

/-- **The actual native positive higher boundary is nonzero in every degree.**
For the original ZMod-four self-extension and every `n`, the computed boundary
is the published nonzero positive Yoneda power of degree `n+1`.

Source: actual native positive boundary value and canonical positive-power nonzero theorem.
-/
theorem positiveBoundary_nonzero (n : ℕ) :
    (shortExactBoundary residue residueSelfExtension residueSelfExtension_shortExact n).hom
      (selfPower n) ≠ 0 := by
  rw [positiveBoundary_value]
  exact selfPower_positive_ne_zero n

/-- **The actual positive self-power gives its original projection-lift quotient class.**
For the original ZMod-four self-extension and every `n`, native quotient
projection retains `selfPower n` modulo the actual Ext image of `quotient`.

Source: canonical positive self-power and the earned native higher target-lift quotient.
-/
def positiveLiftQuotientClass (n : ℕ) : shortExactLiftQuotient residue residueSelfExtension n :=
  Submodule.Quotient.mk (selfPower n)

/-- **The actual original higher projection-lift quotient class is nonzero.**
For every `n`, its computed boundary is the canonical nonzero `(n+1)`-st power,
so the original self-power has no native Ext lift through the actual quotient map.

Source: actual higher quotient zero criterion and positive native boundary nonzero.
-/
theorem positiveLiftQuotientClass_nonzero (n : ℕ) : positiveLiftQuotientClass n ≠ 0 := by
  intro hz
  exact positiveBoundary_nonzero n
    ((shortExactLiftQuotient_zero_iff residue residueSelfExtension
      residueSelfExtension_shortExact n (selfPower n)).mp hz)

/-- **The actual positive self-power has no original Ext projection lift.**
For every `n`, there is no actual degree `n` class into the published regular
middle module whose right projection product is `selfPower n`.

Source: actual higher lift quotient nonzero and the native Ext lifting criterion.
-/
theorem positivePower_no_lift (n : ℕ) :
    ¬ ∃ β : Ext.{0} residue regular n, β.comp (Ext.mk₀ quotient) (add_zero n) = selfPower n := by
  intro hβ
  exact positiveLiftQuotientClass_nonzero n
    ((shortExactLiftQuotient_zero_iff_lift residue residueSelfExtension
      residueSelfExtension_shortExact n (selfPower n)).mpr hβ)

/-- **The actual adjacent injection kernel contains the original next positive self-power.**
For every `n`, the native target Ext map of the published injection kills
the actual computed degree `n+1` positive boundary value.

Source: native original boundary/injection normalization and the positive Yoneda boundary value.
-/
theorem positivePower_injection_zero (n : ℕ) :
    ((functor residue (n + 1)).map injection).hom (selfPower (n + 1)) = 0 := by
  rw [← positiveBoundary_value n]
  exact shortExactBoundary_injection_zero residue residueSelfExtension
    residueSelfExtension_shortExact n (selfPower n)

/-- **The original positive higher lift quotient chart retains the next native self-power.**
For every `n`, its actual adjacent-kernel value is `selfPower (n+1)`, with no
expected boundary or nonzero-output hypothesis supplied.

Source: earned higher quotient/kernel representatives and the actual positive boundary value.
-/
theorem positiveLiftQuotientClass_kernel_value (n : ℕ) :
    (shortExactLiftQuotientKernelEquiv residue residueSelfExtension
      residueSelfExtension_shortExact n (positiveLiftQuotientClass n)).val = selfPower (n + 1) := by
  rw [shortExactLiftQuotientKernelEquiv_mk]
  exact positiveBoundary_value n

/-- **The actual coefficient source is the original two-residue biproduct.**
For `R=ZMod 4`, both coordinates are the published residue module; the native
biproduct retains its original inclusions and projections.

Source: actual residue module and native ModuleCat biproduct.
-/
abbrev pairSource : ModuleCat.{0} R := residue ⊞ residue

/-- **The actual upper source shift sends the second coordinate to the first.**
On `pairSource=residue⊞residue`, the native morphism is `biprod.snd≫biprod.inl`.

Source: actual native two-residue source projections and inclusions.
-/
def upperShift : pairSource ⟶ pairSource := biprod.snd ≫ biprod.inl

/-- **The actual lower source shift sends the first coordinate to the second.**
On `pairSource=residue⊞residue`, the native morphism is `biprod.fst≫biprod.inr`.

Source: actual native two-residue source projections and inclusions.
-/
def lowerShift : pairSource ⟶ pairSource := biprod.fst ≫ biprod.inr

/-- **The original first source coordinate carries the actual positive self-power.**
For every `n`, this native Ext class is precomposition of `selfPower n` by the
actual first projection `pairSource→residue`.

Source: native degree-zero source projection and canonical original positive self-power.
-/
def firstClass (n : ℕ) : Ext.{0} pairSource residue n :=
  (Ext.mk₀ biprod.fst).comp (selfPower n) (zero_add n)

/-- **The original second source coordinate carries the actual positive self-power.**
For every `n`, this native Ext class is precomposition of `selfPower n` by the
actual second projection `pairSource→residue`.

Source: native degree-zero source projection and canonical original positive self-power.
-/
def secondClass (n : ℕ) : Ext.{0} pairSource residue n :=
  (Ext.mk₀ biprod.snd).comp (selfPower n) (zero_add n)

/-- **The actual first positive source class has the next original higher boundary value.**
For every `n`, native source precomposition commutes with the actual positive
boundary, so the first-coordinate class maps to `firstClass (n+1)`.

Source: actual source-coefficient boundary naturality and canonical positive boundary value.
-/
theorem firstClass_boundary (n : ℕ) :
    (shortExactBoundary pairSource residueSelfExtension residueSelfExtension_shortExact n).hom
      (firstClass n) = firstClass (n + 1) := by
  rw [shortExactBoundary_precomp residue residueSelfExtension
    residueSelfExtension_shortExact n biprod.fst (selfPower n), positiveBoundary_value]

/-- **The actual first-coordinate positive source class is nonzero.**
For every `n`, precomposition by the actual first inclusion reads its
published nonzero `(n+1)`-st self-power back unchanged.

Source: native first inclusion/projection identity and canonical positive Yoneda power nonzero.
-/
theorem firstClass_positive_nonzero (n : ℕ) : firstClass (n + 1) ≠ 0 := by
  intro hz
  have h := congrArg (fun α : Ext.{0} pairSource residue (n + 1) =>
    (Ext.mk₀ biprod.inl).comp α (zero_add (n + 1))) hz
  change (Ext.mk₀ biprod.inl).comp ((Ext.mk₀ biprod.fst).comp (selfPower (n + 1))
    (zero_add (n + 1))) (zero_add (n + 1)) = _ at h
  rw [Ext.mk₀_comp_mk₀_assoc, biprod.inl_fst, Ext.mk₀_id_comp, Ext.comp_zero] at h
  exact selfPower_positive_ne_zero n h

/-- **The actual upper source coefficient sends the first class to the second.**
For every `n`, the canonical opposite source-End action of `End.of upperShift`
on the actual first coordinate has the original second-coordinate Ext value.

Source: native original source action and actual biproduct coefficient identities.
-/
theorem upper_firstClass (n : ℕ) :
    act pairSource residue n (MulOpposite.op (End.of upperShift)) (firstClass n) =
      secondClass n := by
  change (Ext.mk₀ upperShift).comp ((Ext.mk₀ biprod.fst).comp (selfPower n) (zero_add n))
    (zero_add n) = (Ext.mk₀ biprod.snd).comp (selfPower n) (zero_add n)
  rw [Ext.mk₀_comp_mk₀_assoc]
  simp only [upperShift, Category.assoc, biprod.inl_fst, Category.comp_id]

/-- **The actual lower source coefficient kills the first class.**
For every `n`, the canonical opposite source-End action of `End.of lowerShift`
has zero original first-coordinate readout.

Source: native original source action and actual off-diagonal biproduct zero identities.
-/
theorem lower_firstClass_zero (n : ℕ) :
    act pairSource residue n (MulOpposite.op (End.of lowerShift)) (firstClass n) = 0 := by
  change (Ext.mk₀ lowerShift).comp ((Ext.mk₀ biprod.fst).comp (selfPower n) (zero_add n))
    (zero_add n) = 0
  rw [Ext.mk₀_comp_mk₀_assoc]
  simp only [lowerShift, Category.assoc, biprod.inr_fst, Limits.comp_zero,
    Ext.mk₀_zero, Ext.zero_comp]

/-- **The actual upper-then-lower source product kills the first positive class.**
For every `n`, the original product `upperShift≫lowerShift` has zero first
projection, so its canonical source action has zero Ext value.

Source: actual original source-product order and native biproduct coefficient identities.
-/
theorem upper_lower_firstClass_zero (n : ℕ) :
    act pairSource residue n (MulOpposite.op (End.of (upperShift ≫ lowerShift))) (firstClass n) =
      0 := by
  change (Ext.mk₀ (upperShift ≫ lowerShift)).comp
    ((Ext.mk₀ biprod.fst).comp (selfPower n) (zero_add n)) (zero_add n) = 0
  rw [Ext.mk₀_comp_mk₀_assoc]
  simp only [upperShift, lowerShift, Category.assoc, biprod.inr_fst, Limits.comp_zero,
    Ext.mk₀_zero, Ext.zero_comp]

/-- **The actual lower-then-upper source product preserves the first positive class.**
For every `n`, the original product `lowerShift≫upperShift` retains the first
projection, so its canonical source action returns the actual first-coordinate Ext class.

Source: actual original source-product order and native biproduct coefficient identities.
-/
theorem lower_upper_firstClass (n : ℕ) :
    act pairSource residue n (MulOpposite.op (End.of (lowerShift ≫ upperShift))) (firstClass n) =
      firstClass n := by
  change (Ext.mk₀ (lowerShift ≫ upperShift)).comp
    ((Ext.mk₀ biprod.fst).comp (selfPower n) (zero_add n)) (zero_add n) =
      (Ext.mk₀ biprod.fst).comp (selfPower n) (zero_add n)
  rw [Ext.mk₀_comp_mk₀_assoc]
  simp only [upperShift, lowerShift, Category.assoc, biprod.inr_snd, biprod.inl_fst,
    Category.comp_id]

/-- **The actual lower-then-upper product has nonzero original higher boundary.**
For every `n`, the retained first source class maps to the original nonzero
first-coordinate positive self-power of degree `n+1`.

Source: actual noncommuting source-product readout and canonical positive higher boundary.
-/
theorem lower_upper_boundary_nonzero (n : ℕ) :
    (shortExactBoundary pairSource residueSelfExtension residueSelfExtension_shortExact n).hom
      (act pairSource residue n (MulOpposite.op (End.of (lowerShift ≫ upperShift)))
        (firstClass n)) ≠ 0 := by
  rw [lower_upper_firstClass, firstClass_boundary]
  exact firstClass_positive_nonzero n

/-- **The actual upper-then-lower product has zero original higher boundary.**
For every `n`, its actual source Ext readout is zero, and the canonical native
boundary module morphism preserves that original zero value.

Source: actual noncommuting source-product readout and native boundary zero preservation.
-/
theorem upper_lower_boundary_zero (n : ℕ) :
    (shortExactBoundary pairSource residueSelfExtension residueSelfExtension_shortExact n).hom
      (act pairSource residue n (MulOpposite.op (End.of (upperShift ≫ lowerShift)))
        (firstClass n)) = 0 := by
  rw [upper_lower_firstClass_zero, map_zero]

/-- **The actual first positive source class gives its original higher lift quotient coordinate.**
For every `n`, native quotient projection retains `firstClass n` in the
actual two-residue source-End coefficient module modulo the projection lift image.

Source: actual first positive source class and earned higher lift quotient module.
-/
def firstLiftQuotientClass (n : ℕ) : shortExactLiftQuotient pairSource residueSelfExtension n :=
  Submodule.Quotient.mk (firstClass n)

/-- **The actual first-coordinate higher lift quotient class is nonzero.**
For every `n`, its native boundary is the original nonzero first-coordinate
positive self-power of degree `n+1`.

Source: actual first positive boundary and the earned higher quotient zero criterion.
-/
theorem firstLiftQuotientClass_nonzero (n : ℕ) : firstLiftQuotientClass n ≠ 0 := by
  intro hz
  have hb := (shortExactLiftQuotient_zero_iff pairSource residueSelfExtension
    residueSelfExtension_shortExact n (firstClass n)).mp hz
  rw [firstClass_boundary] at hb
  exact firstClass_positive_nonzero n hb

/-- **The actual upper-then-lower coefficient kills the original higher lift quotient class.**
For every `n`, its noncommuting source product has zero native boundary,
so the earned canonical source-End coefficient lifting criterion kills the quotient class.

Source: actual upper/lower native boundary readout and higher coefficient zero criterion.
-/
theorem upper_lower_quotient_zero (n : ℕ) :
    MulOpposite.op (End.of (upperShift ≫ lowerShift)) • firstLiftQuotientClass n = 0 := by
  apply (shortExactLiftQuotient_scalar_zero_iff pairSource residueSelfExtension
    residueSelfExtension_shortExact n (MulOpposite.op (End.of (upperShift ≫ lowerShift)))
      (firstClass n)).mpr
  rw [← (shortExactBoundary pairSource residueSelfExtension
    residueSelfExtension_shortExact n).hom.map_smul]
  exact upper_lower_boundary_zero n

/-- **The actual lower-then-upper coefficient preserves a nonzero original higher quotient action.**
For every `n`, its noncommuting source product has the original nonzero
first-coordinate native boundary, so its higher quotient action cannot vanish.

Source: actual lower/upper native boundary and the higher coefficient zero criterion.
-/
theorem lower_upper_quotient_nonzero (n : ℕ) :
    MulOpposite.op (End.of (lowerShift ≫ upperShift)) • firstLiftQuotientClass n ≠ 0 := by
  intro hz
  have hb := (shortExactLiftQuotient_scalar_zero_iff pairSource residueSelfExtension
    residueSelfExtension_shortExact n (MulOpposite.op (End.of (lowerShift ≫ upperShift)))
      (firstClass n)).mp hz
  rw [← (shortExactBoundary pairSource residueSelfExtension
    residueSelfExtension_shortExact n).hom.map_smul] at hb
  exact lower_upper_boundary_nonzero n hb

end MathlibExtTest.SourceEndHigherPositiveYonedaZModFour
