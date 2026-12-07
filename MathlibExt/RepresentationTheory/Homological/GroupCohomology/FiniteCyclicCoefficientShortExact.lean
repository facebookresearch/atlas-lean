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
# Short exact coefficient sequences in the cyclic cochain complex

A short exact sequence of representations remains short exact after passing
to the underlying modules and in each degree of the periodic cochain complex.
Its cohomology sequence has a connecting homomorphism. Naturality of the
cochain comparison identifies this map with the connecting homomorphism in
group cohomology and transfers the three exactness statements.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace Rep.FiniteCyclicGroup

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
variable (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g)
variable {X Y : ShortComplex (Rep k G)}

/-- Forgetting the group action preserves a short exact coefficient sequence. -/
def coefficientModulesShortExact (hX : X.ShortExact) :
    (X.map (forget₂ (Rep k G) (ModuleCat k))).ShortExact where
  exact := hX.exact.map (forget₂ (Rep k G) (ModuleCat k))
  mono_f := (ModuleCat.mono_iff_injective _).mpr ((Rep.mono_iff_injective X.f).mp hX.mono_f)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr ((Rep.epi_iff_surjective X.g).mp hX.epi_g)

/-- A short exact coefficient sequence is short exact in every periodic cochain degree. -/
def periodicCoefficientsShortExact (hX : X.ShortExact) :
    (X.map (periodicCochainsFunctor (k := k) g)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  change (X.map (forget₂ (Rep k G) (ModuleCat k))).ShortExact
  exact coefficientModulesShortExact hX

/-- The cochain comparison induces a morphism of coefficient short complexes. -/
def periodicCoefficientSequenceComparison (X : ShortComplex (Rep k G)) :
    X.map (groupCohomology.cochainsFunctor k G) ⟶ X.map (periodicCochainsFunctor (k := k) g) where
  τ₁ := periodicCochainsComparison g hg X.X₁
  τ₂ := periodicCochainsComparison g hg X.X₂
  τ₃ := periodicCochainsComparison g hg X.X₃
  comm₁₂ := periodicCochainsComparison_naturality g hg X.f
  comm₂₃ := periodicCochainsComparison_naturality g hg X.g

/-- The connecting map of the periodic cochain coefficient sequence. -/
abbrev periodicCoefficientConnecting (hX : X.ShortExact) (i j : ℕ) (hij : i + 1 = j) :
    (moduleCatCochainComplex X.X₃ g).homology i ⟶ (moduleCatCochainComplex X.X₁ g).homology j :=
  (periodicCoefficientsShortExact g hX).δ i j hij

/-- The cyclic comparison intertwines group-cohomology and periodic connecting maps. -/
@[reassoc]
lemma nativeConnecting_periodic (hX : X.ShortExact) (i j : ℕ) (hij : i + 1 = j) :
    groupCohomology.δ hX i j hij ≫ (periodicCohomologyIso g hg X.X₁ j).hom =
      (periodicCohomologyIso g hg X.X₃ i).hom ≫ periodicCoefficientConnecting g hX i j hij := by
  have h := HomologicalComplex.HomologySequence.δ_naturality
    (periodicCoefficientSequenceComparison g hg X)
    (groupCohomology.map_cochainsFunctor_shortExact hX)
    (periodicCoefficientsShortExact g hX) i j hij
  simpa only [periodicCoefficientSequenceComparison, periodicCochainsComparison_homologyMap] using h

/-- The inverse cyclic comparison intertwines the two connecting maps. -/
@[reassoc]
lemma nativeConnecting_periodic_inv (hX : X.ShortExact) (i j : ℕ) (hij : i + 1 = j) :
    (periodicCohomologyIso g hg X.X₃ i).inv ≫ groupCohomology.δ hX i j hij =
      periodicCoefficientConnecting g hX i j hij ≫ (periodicCohomologyIso g hg X.X₁ j).inv := by
  apply (cancel_mono (periodicCohomologyIso g hg X.X₁ j).hom).1
  rw [Category.assoc, nativeConnecting_periodic]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Periodic connecting maps are natural in coefficient diagrams. -/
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

/-- A periodic connecting map followed by the coefficient injection is zero. -/
@[reassoc]
lemma periodicCoefficientConnecting_comp (hX : X.ShortExact) (i j : ℕ) (hij : i + 1 = j) :
    periodicCoefficientConnecting g hX i j hij ≫
      HomologicalComplex.homologyMap (periodicCochainsMap g X.f) j = 0 :=
  (periodicCoefficientsShortExact g hX).δ_comp i j hij

/-- The coefficient quotient map followed by a periodic connecting map is zero. -/
@[reassoc]
lemma comp_periodicCoefficientConnecting (hX : X.ShortExact) (i j : ℕ) (hij : i + 1 = j) :
    HomologicalComplex.homologyMap (periodicCochainsMap g X.g) i ≫
      periodicCoefficientConnecting g hX i j hij = 0 :=
  (periodicCoefficientsShortExact g hX).comp_δ i j hij

/-- The periodic cohomology sequence is exact after a connecting map. -/
lemma periodicCoefficientConnecting_exact_left (hX : X.ShortExact)
    (i j : ℕ) (hij : i + 1 = j) :
    (ShortComplex.mk _ _ (periodicCoefficientConnecting_comp g hX i j hij)).Exact :=
  (periodicCoefficientsShortExact g hX).homology_exact₁ i j hij

/-- The periodic cohomology sequence is exact at the middle coefficient. -/
lemma periodicCoefficientConnecting_exact_middle (hX : X.ShortExact) (i : ℕ) :
    ((X.map (periodicCochainsFunctor (k := k) g)).map
      (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) i)).Exact :=
  (periodicCoefficientsShortExact g hX).homology_exact₂ i

/-- The periodic cohomology sequence is exact before a connecting map. -/
lemma periodicCoefficientConnecting_exact_right (hX : X.ShortExact)
    (i j : ℕ) (hij : i + 1 = j) :
    (ShortComplex.mk _ _ (comp_periodicCoefficientConnecting g hX i j hij)).Exact :=
  (periodicCoefficientsShortExact g hX).homology_exact₃ i j hij

/-- A lift of a differential through the coefficient injection is a cocycle. -/
lemma periodicCoefficient_lift_is_cycle (hX : X.ShortExact) (i j : ℕ)
    (y : X.X₂) (a : X.X₁)
    (ha : X.f.hom a = ((moduleCatCochainComplex X.X₂ g).d i j).hom y) (l : ℕ) :
    ((moduleCatCochainComplex X.X₁ g).d j l).hom a = 0 := by
  exact (periodicCoefficientsShortExact g hX).d_eq_zero_of_f_eq_d_apply i j y a ha l

/-- A quotient cocycle has a lifted differential in the coefficient injection's image. -/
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
