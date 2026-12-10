/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveCoefficientSequence

/-!
# Native projective CE coefficient sequences in Ext coordinates

For a projective underlying Lie module, short exact left coefficient
sequences give the native exterior-cohomology long exact sequence. Its
coefficient-natural Ext comparison carries that sequence to linear Ext
from the lifted trivial enveloping module.

The connecting map is explicitly the native cohomology connecting map
conjugated by the proved comparisons. The two adjacent zero-composite laws
and all three exactness positions follow from the actual native sequence.
Derived-category Ext and right-derived linear Hom have corresponding
connecting maps through their existing coefficient-natural comparisons.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory Opposite
open scoped ModuleCat.Algebra

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L] [Module.Projective R L]

local notation "U" => UniversalEnvelopingAlgebra R L

/-- Inverse coefficient naturality of the proved Ext comparison. -/
@[reassoc]
theorem leftCoefficientHomologyIsoExtOfProjective_inv_naturality
    {M N : ModuleCat.{w} U} (g : M ⟶ N) (n : ℕ) :
    (projectiveLeftExtFunctor R L n).map g ≫
        (leftCoefficientHomologyIsoExtOfProjective R L N n).inv =
      (leftCoefficientHomologyIsoExtOfProjective R L M n).inv ≫
        HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R L g) n :=
  (projectiveLeftCohomologyIsoExt R L n).inv.naturality g

/-- The native coefficient connecting map in linear Ext coordinates. -/
def projectiveCoefficientExtConnecting (S : ShortComplex (ModuleCat.{w} U))
    (hS : S.ShortExact) (n : ℕ) :
    leftEnvelopingExt R L S.X₃ n ⟶ leftEnvelopingExt R L S.X₁ (n + 1) :=
  (leftCoefficientHomologyIsoExtOfProjective R L S.X₃ n).inv ≫
    projectiveCoefficientConnecting R L S hS n ≫
      (leftCoefficientHomologyIsoExtOfProjective R L S.X₁ (n + 1)).hom

/-- The connecting maps commute with the proved exterior-cohomology to
Ext comparisons. -/
@[reassoc]
theorem projectiveCoefficientExtConnecting_comparison
    (S : ShortComplex (ModuleCat.{w} U)) (hS : S.ShortExact) (n : ℕ) :
    projectiveCoefficientConnecting R L S hS n ≫
        (leftCoefficientHomologyIsoExtOfProjective R L S.X₁ (n + 1)).hom =
      (leftCoefficientHomologyIsoExtOfProjective R L S.X₃ n).hom ≫
        projectiveCoefficientExtConnecting R L S hS n := by
  simp only [projectiveCoefficientExtConnecting, Category.assoc, Iso.hom_inv_id_assoc]

/-- The incoming linear Ext coefficient map is killed by the connecting
map. -/
@[reassoc]
theorem projectiveCoefficientExtConnecting_comp_incoming
    (S : ShortComplex (ModuleCat.{w} U)) (hS : S.ShortExact) (n : ℕ) :
    (projectiveLeftExtFunctor R L n).map S.g ≫
      projectiveCoefficientExtConnecting R L S hS n = 0 := by
  rw [projectiveCoefficientExtConnecting, ← Category.assoc,
    leftCoefficientHomologyIsoExtOfProjective_inv_naturality, Category.assoc,
    ← Category.assoc, projectiveCoefficientConnecting_comp_incoming]
  simp

/-- The outgoing linear Ext coefficient map kills the connecting image. -/
@[reassoc]
theorem projectiveCoefficientExtConnecting_comp_outgoing
    (S : ShortComplex (ModuleCat.{w} U)) (hS : S.ShortExact) (n : ℕ) :
    projectiveCoefficientExtConnecting R L S hS n ≫
      (projectiveLeftExtFunctor R L (n + 1)).map S.f = 0 := by
  rw [projectiveCoefficientExtConnecting, Category.assoc,
    ← leftCoefficientHomologyIsoExtOfProjective_naturality, ← Category.assoc,
    projectiveCoefficientConnecting_comp_outgoing]
  simp

/-- Exactness at middle linear Ext in every degree. -/
theorem projectiveCoefficientExt_exact_middle
    (S : ShortComplex (ModuleCat.{w} U)) (hS : S.ShortExact) (n : ℕ) :
    (S.map (projectiveLeftExtFunctor R L n)).Exact := by
  let e : S.map (projectiveLeftCohomologyFunctor R L n) ≅
      S.map (projectiveLeftExtFunctor R L n) :=
    ShortComplex.isoMk
      (leftCoefficientHomologyIsoExtOfProjective R L S.X₁ n)
      (leftCoefficientHomologyIsoExtOfProjective R L S.X₂ n)
      (leftCoefficientHomologyIsoExtOfProjective R L S.X₃ n)
      (leftCoefficientHomologyIsoExtOfProjective_naturality R L S.f n).symm
      (leftCoefficientHomologyIsoExtOfProjective_naturality R L S.g n).symm
  exact ShortComplex.exact_of_iso e (projectiveCoefficientCohomology_exact_middle R L S hS n)

/-- Exactness at quotient-coefficient linear Ext before the connecting
map. -/
theorem projectiveCoefficientExt_exact_quotient
    (S : ShortComplex (ModuleCat.{w} U)) (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk
      ((projectiveLeftExtFunctor R L n).map S.g)
      (projectiveCoefficientExtConnecting R L S hS n)
      (projectiveCoefficientExtConnecting_comp_incoming R L S hS n)).Exact := by
  let e := ShortComplex.isoMk
    (leftCoefficientHomologyIsoExtOfProjective R L S.X₂ n)
    (leftCoefficientHomologyIsoExtOfProjective R L S.X₃ n)
    (leftCoefficientHomologyIsoExtOfProjective R L S.X₁ (n + 1))
    (leftCoefficientHomologyIsoExtOfProjective_naturality R L S.g n).symm
    (projectiveCoefficientExtConnecting_comparison R L S hS n).symm
  exact ShortComplex.exact_of_iso e
    (projectiveCoefficientCohomology_exact_quotient R L S hS n)

/-- Exactness at submodule-coefficient linear Ext after the connecting
map. -/
theorem projectiveCoefficientExt_exact_submodule
    (S : ShortComplex (ModuleCat.{w} U)) (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk
      (projectiveCoefficientExtConnecting R L S hS n)
      ((projectiveLeftExtFunctor R L (n + 1)).map S.f)
      (projectiveCoefficientExtConnecting_comp_outgoing R L S hS n)).Exact := by
  let e := ShortComplex.isoMk
    (leftCoefficientHomologyIsoExtOfProjective R L S.X₃ n)
    (leftCoefficientHomologyIsoExtOfProjective R L S.X₁ (n + 1))
    (leftCoefficientHomologyIsoExtOfProjective R L S.X₂ (n + 1))
    (projectiveCoefficientExtConnecting_comparison R L S hS n).symm
    (leftCoefficientHomologyIsoExtOfProjective_naturality R L S.f (n + 1)).symm
  exact ShortComplex.exact_of_iso e
    (projectiveCoefficientCohomology_exact_submodule R L S hS n)

/-- The same native coefficient connecting map in derived-category Ext
coordinates, retaining the independently lifted coefficient objects. -/
def projectiveCoefficientDerivedExtConnecting (S : ShortComplex (ModuleCat.{w} U))
    (hS : S.ShortExact) (n : ℕ) :
    (projectiveLeftDerivedExtFunctor R L n).obj S.X₃ ⟶
      (projectiveLeftDerivedExtFunctor R L (n + 1)).obj S.X₁ :=
  (leftCoefficientHomologyIsoDerivedExtOfProjective R L S.X₃ n).inv ≫
    projectiveCoefficientConnecting R L S hS n ≫
      (leftCoefficientHomologyIsoDerivedExtOfProjective R L S.X₁ (n + 1)).hom

/-- The same native coefficient connecting map in right-derived linear
Hom coordinates. -/
def projectiveCoefficientRightDerivedConnecting (S : ShortComplex (ModuleCat.{w} U))
    (hS : S.ShortExact) (n : ℕ) :
    (projectiveLeftRightDerivedFunctor R L n).obj S.X₃ ⟶
      (projectiveLeftRightDerivedFunctor R L (n + 1)).obj S.X₁ :=
  (leftCoefficientHomologyIsoRightDerivedOfProjective R L S.X₃ n).inv ≫
    projectiveCoefficientConnecting R L S hS n ≫
      (leftCoefficientHomologyIsoRightDerivedOfProjective R L S.X₁ (n + 1)).hom

end ChevalleyEilenberg
