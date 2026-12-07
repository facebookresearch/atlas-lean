/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicBoundaryCoordinates

/-!
# Degree-independent connecting operators on cyclic coefficient quotients

The native connecting homomorphisms act on the actual coefficient kernel
quotients. Their values are earned from norm and generator-difference lifts
through the original short-exact sequence. These formulas prove independence
of the positive degree within either parity and naturality for every actual
diagram of coefficient sequences.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace Rep.FiniteCyclicGroup

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
variable (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g)
variable {X Y : ShortComplex (Rep k G)}

lemma oddCoefficient_transportMap {A B : Rep k G} (f : A ⟶ B) (i : ℕ) (hi : Odd i) :
    (oddCoefficientCohomologyIso g hg A i hi).inv ≫ groupCohomology.map (MonoidHom.id G) f i ≫
      (oddCoefficientCohomologyIso g hg B i hi).hom = oddCoefficientQuotientMap g f := by
  rw [← Category.assoc, oddCoefficientCohomologyIso_inv_naturality, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

lemma evenCoefficient_transportMap {A B : Rep k G} (f : A ⟶ B)
    (i : ℕ) [NeZero i] (hi : Even i) :
    (evenCoefficientCohomologyIso g hg A i hi).inv ≫ groupCohomology.map (MonoidHom.id G) f i ≫
      (evenCoefficientCohomologyIso g hg B i hi).hom = evenCoefficientQuotientMap g f := by
  rw [← Category.assoc, evenCoefficientCohomologyIso_inv_naturality, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

def oddEvenConnectingQuotientMap (hX : X.ShortExact) (i : ℕ) (hi : Odd i) :
    oddCoefficientQuotient g X.X₃ ⟶ evenCoefficientQuotient g X.X₁ :=
  (oddCoefficientCohomologyIso g hg X.X₃ i hi).inv ≫ groupCohomology.δ hX i (i + 1) rfl ≫
    (evenCoefficientCohomologyIso g hg X.X₁ (i + 1)
      (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hi))).hom

def evenOddConnectingQuotientMap (hX : X.ShortExact) (i : ℕ) [NeZero i] (hi : Even i) :
    evenCoefficientQuotient g X.X₃ ⟶ oddCoefficientQuotient g X.X₁ :=
  (evenCoefficientCohomologyIso g hg X.X₃ i hi).inv ≫ groupCohomology.δ hX i (i + 1) rfl ≫
    (oddCoefficientCohomologyIso g hg X.X₁ (i + 1)
      (Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hi))).hom

lemma oddEvenConnectingQuotientMap_mkQ (hX : X.ShortExact) (i : ℕ) (hi : Odd i)
    (z : oddCoefficientCycles X.X₃) (y : X.X₂) (hy : X.g.hom y = z.val)
    (a : X.X₁) (ha : X.f.hom a = (coefficientNorm X.X₂).hom y) :
    (oddEvenConnectingQuotientMap g hg hX i hi).hom ((oddCoefficientBoundary g X.X₃).range.mkQ z) =
      (evenCoefficientBoundary g X.X₁).range.mkQ (normConnectingCycle g hX y a ha) := by
  have h := congrArg
    (evenCoefficientCohomologyIso g hg X.X₁ (i + 1)
      (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hi))).hom.hom
    (nativeConnecting_odd_class g hg hX i hi z y hy a ha)
  simpa only [oddEvenConnectingQuotientMap, ModuleCat.hom_comp, LinearMap.comp_apply,
    oddClassProjection, evenClassProjection_chart_apply] using h

lemma evenOddConnectingQuotientMap_mkQ (hX : X.ShortExact)
    (i : ℕ) [NeZero i] (hi : Even i) (z : evenCoefficientCycles g X.X₃)
    (y : X.X₂) (hy : X.g.hom y = z.val)
    (a : X.X₁) (ha : X.f.hom a = (coefficientDifference g X.X₂).hom y) :
    (evenOddConnectingQuotientMap g hg hX i hi).hom ((evenCoefficientBoundary g X.X₃).range.mkQ z) =
      (oddCoefficientBoundary g X.X₁).range.mkQ (differenceConnectingCycle g hX y a ha) := by
  have h := congrArg
    (oddCoefficientCohomologyIso g hg X.X₁ (i + 1)
      (Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hi))).hom.hom
    (nativeConnecting_even_class g hg hX i hi z y hy a ha)
  simpa only [evenOddConnectingQuotientMap, ModuleCat.hom_comp, LinearMap.comp_apply,
    evenClassProjection, oddClassProjection_chart_apply] using h

/-- Actual norm lifting makes the connecting operator independent of the odd degree. -/
lemma oddEvenConnectingQuotientMap_degree_independent (hX : X.ShortExact)
    (i j : ℕ) (hi : Odd i) (hj : Odd j) :
    oddEvenConnectingQuotientMap g hg hX i hi = oddEvenConnectingQuotientMap g hg hX j hj := by
  letI : Epi (ModuleCat.ofHom (oddCoefficientBoundary g X.X₃).range.mkQ) :=
    (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
  apply (cancel_epi (ModuleCat.ofHom (oddCoefficientBoundary g X.X₃).range.mkQ)).1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨y, a, hy, ha⟩ := normConnectingLift_exists g hX z
  change (oddEvenConnectingQuotientMap g hg hX i hi).hom
      ((oddCoefficientBoundary g X.X₃).range.mkQ z) =
    (oddEvenConnectingQuotientMap g hg hX j hj).hom
      ((oddCoefficientBoundary g X.X₃).range.mkQ z)
  rw [oddEvenConnectingQuotientMap_mkQ g hg hX i hi z y hy a ha,
    oddEvenConnectingQuotientMap_mkQ g hg hX j hj z y hy a ha]

/-- Actual difference lifting makes the connecting operator independent of positive even degree. -/
lemma evenOddConnectingQuotientMap_degree_independent (hX : X.ShortExact)
    (i j : ℕ) [NeZero i] [NeZero j] (hi : Even i) (hj : Even j) :
    evenOddConnectingQuotientMap g hg hX i hi = evenOddConnectingQuotientMap g hg hX j hj := by
  letI : Epi (ModuleCat.ofHom (evenCoefficientBoundary g X.X₃).range.mkQ) :=
    (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
  apply (cancel_epi (ModuleCat.ofHom (evenCoefficientBoundary g X.X₃).range.mkQ)).1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨y, a, hy, ha⟩ := differenceConnectingLift_exists g hX z
  change (evenOddConnectingQuotientMap g hg hX i hi).hom
      ((evenCoefficientBoundary g X.X₃).range.mkQ z) =
    (evenOddConnectingQuotientMap g hg hX j hj).hom
      ((evenCoefficientBoundary g X.X₃).range.mkQ z)
  rw [evenOddConnectingQuotientMap_mkQ g hg hX i hi z y hy a ha,
    evenOddConnectingQuotientMap_mkQ g hg hX j hj z y hy a ha]

abbrev normCoefficientConnecting (hX : X.ShortExact) :
    oddCoefficientQuotient g X.X₃ ⟶ evenCoefficientQuotient g X.X₁ :=
  oddEvenConnectingQuotientMap g hg hX 1 (by decide)

abbrev differenceCoefficientConnecting (hX : X.ShortExact) :
    evenCoefficientQuotient g X.X₃ ⟶ oddCoefficientQuotient g X.X₁ :=
  evenOddConnectingQuotientMap g hg hX 2 (by decide)

@[reassoc]
lemma oddEvenConnectingQuotientMap_naturality (F : X ⟶ Y)
    (hX : X.ShortExact) (hY : Y.ShortExact) (i : ℕ) (hi : Odd i) :
    oddEvenConnectingQuotientMap g hg hX i hi ≫ evenCoefficientQuotientMap g F.τ₁ =
      oddCoefficientQuotientMap g F.τ₃ ≫ oddEvenConnectingQuotientMap g hg hY i hi := by
  rw [← evenCoefficient_transportMap g hg F.τ₁ (i + 1)
    (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hi)),
    ← oddCoefficient_transportMap g hg F.τ₃ i hi]
  have h := congrArg
    (fun f => (oddCoefficientCohomologyIso g hg X.X₃ i hi).inv ≫ f ≫
      (evenCoefficientCohomologyIso g hg Y.X₁ (i + 1)
        (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hi))).hom)
    (groupCohomology.δ_naturality hX hY F i (i + 1) rfl)
  simpa only [oddEvenConnectingQuotientMap, Category.assoc, Iso.hom_inv_id_assoc] using h

@[reassoc]
lemma evenOddConnectingQuotientMap_naturality (F : X ⟶ Y)
    (hX : X.ShortExact) (hY : Y.ShortExact) (i : ℕ) [NeZero i] (hi : Even i) :
    evenOddConnectingQuotientMap g hg hX i hi ≫ oddCoefficientQuotientMap g F.τ₁ =
      evenCoefficientQuotientMap g F.τ₃ ≫ evenOddConnectingQuotientMap g hg hY i hi := by
  rw [← oddCoefficient_transportMap g hg F.τ₁ (i + 1)
    (Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hi)),
    ← evenCoefficient_transportMap g hg F.τ₃ i hi]
  have h := congrArg
    (fun f => (evenCoefficientCohomologyIso g hg X.X₃ i hi).inv ≫ f ≫
      (oddCoefficientCohomologyIso g hg Y.X₁ (i + 1)
        (Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hi))).hom)
    (groupCohomology.δ_naturality hX hY F i (i + 1) rfl)
  simpa only [evenOddConnectingQuotientMap, Category.assoc, Iso.hom_inv_id_assoc] using h

end Rep.FiniteCyclicGroup
