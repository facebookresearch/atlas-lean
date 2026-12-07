/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicCoefficientQuotients

/-!
# Natural positive-degree periodicity of finite cyclic cohomology

The two coefficient quotient functors are independent of degree within a
parity. Their earned native cohomology charts therefore supply periodicity
in every positive degree, with all actual coefficient maps preserved.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory

namespace Rep.FiniteCyclicGroup

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
variable (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g)

/-- Odd-degree periodicity as a natural isomorphism of actual coefficient functors. -/
def oddCoefficientPeriodicityNatIso (n : ℕ) (hn : Odd n) :
    groupCohomology.functor k G (n + 2) ≅ groupCohomology.functor k G n :=
  oddCoefficientCohomologyNatIso g hg (n + 2) (hn.add_even (by decide)) ≪≫
    (oddCoefficientCohomologyNatIso g hg n hn).symm

/-- Positive even-degree periodicity as a natural isomorphism of coefficient functors. -/
def evenCoefficientPeriodicityNatIso (n : ℕ) [NeZero n] (hn : Even n) :
    groupCohomology.functor k G (n + 2) ≅ groupCohomology.functor k G n :=
  evenCoefficientCohomologyNatIso g hg (n + 2) (hn.add (by decide)) ≪≫
    (evenCoefficientCohomologyNatIso g hg n hn).symm

abbrev oddCoefficientPeriodicityIso (A : Rep k G) (n : ℕ) (hn : Odd n) :
    groupCohomology A (n + 2) ≅ groupCohomology A n :=
  (oddCoefficientPeriodicityNatIso g hg n hn).app A

abbrev evenCoefficientPeriodicityIso (A : Rep k G) (n : ℕ) [NeZero n] (hn : Even n) :
    groupCohomology A (n + 2) ≅ groupCohomology A n :=
  (evenCoefficientPeriodicityNatIso g hg n hn).app A

@[reassoc]
lemma oddCoefficientPeriodicity_naturality {A B : Rep k G} (f : A ⟶ B) (n : ℕ) (hn : Odd n) :
    groupCohomology.map (MonoidHom.id G) f (n + 2) ≫ (oddCoefficientPeriodicityIso g hg B n hn).hom =
      (oddCoefficientPeriodicityIso g hg A n hn).hom ≫ groupCohomology.map (MonoidHom.id G) f n :=
  (oddCoefficientPeriodicityNatIso g hg n hn).hom.naturality f

@[reassoc]
lemma evenCoefficientPeriodicity_naturality {A B : Rep k G} (f : A ⟶ B)
    (n : ℕ) [NeZero n] (hn : Even n) :
    groupCohomology.map (MonoidHom.id G) f (n + 2) ≫ (evenCoefficientPeriodicityIso g hg B n hn).hom =
      (evenCoefficientPeriodicityIso g hg A n hn).hom ≫ groupCohomology.map (MonoidHom.id G) f n :=
  (evenCoefficientPeriodicityNatIso g hg n hn).hom.naturality f

/-- Odd periodicity preserves the class of the original norm-kernel coefficient. -/
lemma oddCoefficientPeriodicity_class (A : Rep k G) (n : ℕ) (hn : Odd n)
    (x : oddCoefficientCycles A) :
    (oddCoefficientPeriodicityIso g hg A n hn).hom.hom
        ((oddClassProjection g hg A (n + 2) (hn.add_even (by decide))).hom x) =
      (oddClassProjection g hg A n hn).hom x := by
  change (oddCoefficientCohomologyIso g hg A n hn).inv.hom
      ((oddCoefficientCohomologyIso g hg A (n + 2) (hn.add_even (by decide))).hom.hom
        ((oddClassProjection g hg A (n + 2) (hn.add_even (by decide))).hom x)) = _
  rw [oddClassProjection_chart_apply]
  rfl

/-- Positive even periodicity preserves the original coefficient modulo actual norms. -/
lemma evenCoefficientPeriodicity_class (A : Rep k G) (n : ℕ) [NeZero n] (hn : Even n)
    (x : evenCoefficientCycles g A) :
    (evenCoefficientPeriodicityIso g hg A n hn).hom.hom
        ((evenClassProjection g hg A (n + 2) (hn.add (by decide))).hom x) =
      (evenClassProjection g hg A n hn).hom x := by
  change (evenCoefficientCohomologyIso g hg A n hn).inv.hom
      ((evenCoefficientCohomologyIso g hg A (n + 2) (hn.add (by decide))).hom.hom
        ((evenClassProjection g hg A (n + 2) (hn.add (by decide))).hom x)) = _
  rw [evenClassProjection_chart_apply]
  rfl

end Rep.FiniteCyclicGroup
