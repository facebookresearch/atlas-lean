/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicCochainComparison
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Genuine short-exact coefficient sequences in the cyclic periodic complex

A short-exact sequence of representations is short exact on its actual
coefficient modules and in every periodic cochain degree. The native snake
construction then gives its periodic connecting homomorphism and exactness.
The actual cochain comparison proves compatibility with native group cohomology.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace Rep.FiniteCyclicGroup

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
variable (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g)
variable {X Y : ShortComplex (Rep k G)}

/-- The original short-exact coefficient sequence on actual underlying modules. -/
def coefficientModulesShortExact (hX : X.ShortExact) :
    (X.map (forget₂ (Rep k G) (ModuleCat k))).ShortExact where
  exact := hX.exact.map (forget₂ (Rep k G) (ModuleCat k))
  mono_f := (ModuleCat.mono_iff_injective _).mpr ((Rep.mono_iff_injective X.f).mp hX.mono_f)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr ((Rep.epi_iff_surjective X.g).mp hX.epi_g)

/-- Periodic cochains retain the genuine short-exact coefficient sequence in every degree. -/
def periodicCoefficientsShortExact (hX : X.ShortExact) :
    (X.map (periodicCochainsFunctor (k := k) g)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  change (X.map (forget₂ (Rep k G) (ModuleCat k))).ShortExact
  exact coefficientModulesShortExact hX

/-- The actual map of short complexes supplied by the cochain comparison. -/
def periodicCoefficientSequenceComparison (X : ShortComplex (Rep k G)) :
    X.map (groupCohomology.cochainsFunctor k G) ⟶ X.map (periodicCochainsFunctor (k := k) g) where
  τ₁ := periodicCochainsComparison g hg X.X₁
  τ₂ := periodicCochainsComparison g hg X.X₂
  τ₃ := periodicCochainsComparison g hg X.X₃
  comm₁₂ := periodicCochainsComparison_naturality g hg X.f
  comm₂₃ := periodicCochainsComparison_naturality g hg X.g

/-- The periodic connecting homomorphism is earned from the genuine periodic short-exact sequence. -/
abbrev periodicCoefficientConnecting (hX : X.ShortExact) (i j : ℕ) (hij : i + 1 = j) :
    (moduleCatCochainComplex X.X₃ g).homology i ⟶ (moduleCatCochainComplex X.X₁ g).homology j :=
  (periodicCoefficientsShortExact g hX).δ i j hij

/-- The native group-cohomology connecting map and the actual periodic snake map agree under the chart. -/
@[reassoc]
lemma nativeConnecting_periodic (hX : X.ShortExact) (i j : ℕ) (hij : i + 1 = j) :
    groupCohomology.δ hX i j hij ≫ (periodicCohomologyIso g hg X.X₁ j).hom =
      (periodicCohomologyIso g hg X.X₃ i).hom ≫ periodicCoefficientConnecting g hX i j hij := by
  have h := HomologicalComplex.HomologySequence.δ_naturality
    (periodicCoefficientSequenceComparison g hg X)
    (groupCohomology.map_cochainsFunctor_shortExact hX)
    (periodicCoefficientsShortExact g hX) i j hij
  simpa only [periodicCoefficientSequenceComparison, periodicCochainsComparison_homologyMap] using h

@[reassoc]
lemma nativeConnecting_periodic_inv (hX : X.ShortExact) (i j : ℕ) (hij : i + 1 = j) :
    (periodicCohomologyIso g hg X.X₃ i).inv ≫ groupCohomology.δ hX i j hij =
      periodicCoefficientConnecting g hX i j hij ≫ (periodicCohomologyIso g hg X.X₁ j).inv := by
  apply (cancel_mono (periodicCohomologyIso g hg X.X₁ j).hom).1
  rw [Category.assoc, nativeConnecting_periodic]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Naturality of the actual periodic connecting homomorphism for a coefficient diagram. -/
@[reassoc]
lemma periodicCoefficientConnecting_naturality (F : X ⟶ Y)
    (hX : X.ShortExact) (hY : Y.ShortExact) (i j : ℕ) (hij : i + 1 = j) :
    periodicCoefficientConnecting g hX i j hij ≫
        HomologicalComplex.homologyMap (periodicCochainsMap g F.τ₁) j =
      HomologicalComplex.homologyMap (periodicCochainsMap g F.τ₃) i ≫
        periodicCoefficientConnecting g hY i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality
    ((periodicCochainsFunctor (k := k) g).mapShortComplex.map F)
    (periodicCoefficientsShortExact g hX) (periodicCoefficientsShortExact g hY) i j hij

@[reassoc]
lemma periodicCoefficientConnecting_comp (hX : X.ShortExact) (i j : ℕ) (hij : i + 1 = j) :
    periodicCoefficientConnecting g hX i j hij ≫
      HomologicalComplex.homologyMap (periodicCochainsMap g X.f) j = 0 :=
  (periodicCoefficientsShortExact g hX).δ_comp i j hij

@[reassoc]
lemma comp_periodicCoefficientConnecting (hX : X.ShortExact) (i j : ℕ) (hij : i + 1 = j) :
    HomologicalComplex.homologyMap (periodicCochainsMap g X.g) i ≫
      periodicCoefficientConnecting g hX i j hij = 0 :=
  (periodicCoefficientsShortExact g hX).comp_δ i j hij

/-- The left connecting segment is exact by the native snake construction. -/
lemma periodicCoefficientConnecting_exact_left (hX : X.ShortExact)
    (i j : ℕ) (hij : i + 1 = j) :
    (ShortComplex.mk _ _ (periodicCoefficientConnecting_comp g hX i j hij)).Exact :=
  (periodicCoefficientsShortExact g hX).homology_exact₁ i j hij

/-- The middle coefficient segment is exact in every degree. -/
lemma periodicCoefficientConnecting_exact_middle (hX : X.ShortExact) (i : ℕ) :
    ((X.map (periodicCochainsFunctor (k := k) g)).map
      (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) i)).Exact :=
  (periodicCoefficientsShortExact g hX).homology_exact₂ i

/-- The right connecting segment is exact by the native snake construction. -/
lemma periodicCoefficientConnecting_exact_right (hX : X.ShortExact)
    (i j : ℕ) (hij : i + 1 = j) :
    (ShortComplex.mk _ _ (comp_periodicCoefficientConnecting g hX i j hij)).Exact :=
  (periodicCoefficientsShortExact g hX).homology_exact₃ i j hij

/-- An actual lift through the coefficient injection is automatically a target cocycle. -/
lemma periodicCoefficient_lift_is_cycle (hX : X.ShortExact) (i j : ℕ)
    (y : X.X₂) (a : X.X₁)
    (ha : X.f.hom a = ((moduleCatCochainComplex X.X₂ g).d i j).hom y) (l : ℕ) :
    ((moduleCatCochainComplex X.X₁ g).d j l).hom a = 0 := by
  exact (periodicCoefficientsShortExact g hX).d_eq_zero_of_f_eq_d_apply i j y a ha l

/-- Exactness gives an actual coefficient preimage of the lifted differential. -/
lemma periodicCoefficient_boundary_lift_exists (hX : X.ShortExact) (i j : ℕ)
    (z : X.X₃) (hz : ((moduleCatCochainComplex X.X₃ g).d i j).hom z = 0)
    (y : X.X₂) (hy : X.g.hom y = z) :
    ∃ a : X.X₁, X.f.hom a = ((moduleCatCochainComplex X.X₂ g).d i j).hom y := by
  have hd : X.g.hom (((moduleCatCochainComplex X.X₂ g).d i j).hom y) = 0 := by
    have h := congrArg
      (fun f : (moduleCatCochainComplex X.X₂ g).X i ⟶
        (moduleCatCochainComplex X.X₃ g).X j => f.hom y)
      ((periodicCochainsMap g X.g).comm i j)
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, periodicCochainsMap_apply, hy, hz] using h
  exact (ShortComplex.moduleCat_exact_iff (X.map (forget₂ (Rep k G) (ModuleCat k)))).mp
    (coefficientModulesShortExact hX).exact _ hd

end Rep.FiniteCyclicGroup
