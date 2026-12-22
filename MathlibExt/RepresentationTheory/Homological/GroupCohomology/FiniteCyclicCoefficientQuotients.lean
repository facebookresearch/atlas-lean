/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ConcreteCoefficientMaps
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicCoefficientComparison

/-!
# Natural kernel and quotient formulas for finite cyclic cohomology

Odd cohomology is the kernel of the actual norm modulo generator differences.
Positive even cohomology is the generator-difference kernel modulo actual
norms. The boundaries are regarded as submodules of the corresponding kernels.
The charts and projections are derived from the native periodic resolution,
and their coefficient squares use the actual native group-cohomology maps.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace Rep.FiniteCyclicGroup

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
variable (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g) {A B : Rep k G}

abbrev oddCoefficientCycles (A : Rep k G) : ModuleCat k :=
  ModuleCat.of k (coefficientNorm A).hom.ker

abbrev evenCoefficientCycles (A : Rep k G) : ModuleCat k :=
  ModuleCat.of k (coefficientDifference g A).hom.ker

/-- The actual generator difference with its target restricted to the norm kernel. -/
abbrev oddCoefficientBoundary (A : Rep k G) : A →ₗ[k] oddCoefficientCycles A :=
  (subCompNormHom A g).moduleCatToCycles

/-- The actual norm with its target restricted to the generator-difference kernel. -/
abbrev evenCoefficientBoundary (A : Rep k G) : A →ₗ[k] evenCoefficientCycles g A :=
  (normHomCompSub A g).moduleCatToCycles

/-- The honest odd-degree coefficient quotient. -/
abbrev oddCoefficientQuotient (A : Rep k G) : ModuleCat k :=
  ModuleCat.of k (oddCoefficientCycles A ⧸ (oddCoefficientBoundary g A).range)

/-- The honest positive even-degree coefficient quotient. -/
abbrev evenCoefficientQuotient (A : Rep k G) : ModuleCat k :=
  ModuleCat.of k (evenCoefficientCycles g A ⧸ (evenCoefficientBoundary g A).range)

abbrev oddCoefficientCyclesMap (f : A ⟶ B) : oddCoefficientCycles A ⟶ oddCoefficientCycles B :=
  ShortComplex.moduleCatConcreteKernelMap (oddCoefficientShortComplexMap g f)

abbrev evenCoefficientCyclesMap (f : A ⟶ B) :
    evenCoefficientCycles g A ⟶ evenCoefficientCycles g B :=
  ShortComplex.moduleCatConcreteKernelMap (evenCoefficientShortComplexMap g f)

@[simp]
lemma oddCoefficientCyclesMap_apply (f : A ⟶ B) (x : oddCoefficientCycles A) :
    ((oddCoefficientCyclesMap g f).hom x).val = f.hom x.val :=
  ShortComplex.moduleCatConcreteKernelMap_apply _ _

@[simp]
lemma evenCoefficientCyclesMap_apply (f : A ⟶ B) (x : evenCoefficientCycles g A) :
    ((evenCoefficientCyclesMap g f).hom x).val = f.hom x.val :=
  ShortComplex.moduleCatConcreteKernelMap_apply _ _

abbrev oddCoefficientQuotientMap (f : A ⟶ B) :
    oddCoefficientQuotient g A ⟶ oddCoefficientQuotient g B :=
  ShortComplex.moduleCatConcreteHomologyMap (oddCoefficientShortComplexMap g f)

abbrev evenCoefficientQuotientMap (f : A ⟶ B) :
    evenCoefficientQuotient g A ⟶ evenCoefficientQuotient g B :=
  ShortComplex.moduleCatConcreteHomologyMap (evenCoefficientShortComplexMap g f)

@[reassoc]
lemma oddCoefficientQuotientMap_π (f : A ⟶ B) :
    ModuleCat.ofHom (oddCoefficientBoundary g A).range.mkQ ≫ oddCoefficientQuotientMap g f =
      oddCoefficientCyclesMap g f ≫ ModuleCat.ofHom (oddCoefficientBoundary g B).range.mkQ :=
  ShortComplex.moduleCatConcreteHomologyMap_π _

@[reassoc]
lemma evenCoefficientQuotientMap_π (f : A ⟶ B) :
    ModuleCat.ofHom (evenCoefficientBoundary g A).range.mkQ ≫ evenCoefficientQuotientMap g f =
      evenCoefficientCyclesMap g f ≫ ModuleCat.ofHom (evenCoefficientBoundary g B).range.mkQ :=
  ShortComplex.moduleCatConcreteHomologyMap_π _

abbrev oddCoefficientQuotientFunctor : Rep k G ⥤ ModuleCat k :=
  oddCoefficientShortComplexFunctor (k := k) g ⋙
    ShortComplex.moduleCatConcreteHomologyFunctor (R := k)

abbrev evenCoefficientQuotientFunctor : Rep k G ⥤ ModuleCat k :=
  evenCoefficientShortComplexFunctor (k := k) g ⋙
    ShortComplex.moduleCatConcreteHomologyFunctor (R := k)

/-- The all-degree odd kernel/quotient formula, including every coefficient square. -/
def oddCoefficientCohomologyNatIso (n : ℕ) (hn : Odd n) :
    groupCohomology.functor k G n ≅ oddCoefficientQuotientFunctor (k := k) g :=
  periodicCohomologyNatIso g hg n ≪≫ oddPeriodicHomologyNatIso g n hn ≪≫
    isoWhiskerLeft (oddCoefficientShortComplexFunctor (k := k) g)
      (ShortComplex.moduleCatHomologyNatIso (R := k))

/-- The all-degree positive even kernel/quotient formula. -/
def evenCoefficientCohomologyNatIso (n : ℕ) [NeZero n] (hn : Even n) :
    groupCohomology.functor k G n ≅ evenCoefficientQuotientFunctor (k := k) g :=
  periodicCohomologyNatIso g hg n ≪≫ evenPeriodicHomologyNatIso g n hn ≪≫
    isoWhiskerLeft (evenCoefficientShortComplexFunctor (k := k) g)
      (ShortComplex.moduleCatHomologyNatIso (R := k))

abbrev oddCoefficientCohomologyIso (A : Rep k G) (n : ℕ) (hn : Odd n) :
    groupCohomology A n ≅ oddCoefficientQuotient g A :=
  (oddCoefficientCohomologyNatIso g hg n hn).app A

abbrev evenCoefficientCohomologyIso (A : Rep k G) (n : ℕ) [NeZero n] (hn : Even n) :
    groupCohomology A n ≅ evenCoefficientQuotient g A :=
  (evenCoefficientCohomologyNatIso g hg n hn).app A

@[reassoc]
lemma oddCoefficientCohomologyIso_naturality (f : A ⟶ B) (n : ℕ) (hn : Odd n) :
    groupCohomology.map (MonoidHom.id G) f n ≫ (oddCoefficientCohomologyIso g hg B n hn).hom =
      (oddCoefficientCohomologyIso g hg A n hn).hom ≫ oddCoefficientQuotientMap g f :=
  (oddCoefficientCohomologyNatIso g hg n hn).hom.naturality f

@[reassoc]
lemma evenCoefficientCohomologyIso_naturality (f : A ⟶ B)
    (n : ℕ) [NeZero n] (hn : Even n) :
    groupCohomology.map (MonoidHom.id G) f n ≫ (evenCoefficientCohomologyIso g hg B n hn).hom =
      (evenCoefficientCohomologyIso g hg A n hn).hom ≫ evenCoefficientQuotientMap g f :=
  (evenCoefficientCohomologyNatIso g hg n hn).hom.naturality f

@[reassoc]
lemma oddCoefficientCohomologyIso_inv_naturality (f : A ⟶ B) (n : ℕ) (hn : Odd n) :
    (oddCoefficientCohomologyIso g hg A n hn).inv ≫ groupCohomology.map (MonoidHom.id G) f n =
      oddCoefficientQuotientMap g f ≫ (oddCoefficientCohomologyIso g hg B n hn).inv :=
  ((oddCoefficientCohomologyNatIso g hg n hn).inv.naturality f).symm

@[reassoc]
lemma evenCoefficientCohomologyIso_inv_naturality (f : A ⟶ B)
    (n : ℕ) [NeZero n] (hn : Even n) :
    (evenCoefficientCohomologyIso g hg A n hn).inv ≫ groupCohomology.map (MonoidHom.id G) f n =
      evenCoefficientQuotientMap g f ≫ (evenCoefficientCohomologyIso g hg B n hn).inv :=
  ((evenCoefficientCohomologyNatIso g hg n hn).inv.naturality f).symm

/-- An actual norm-kernel coefficient determines its native odd cohomology class. -/
def oddClassProjection (A : Rep k G) (n : ℕ) (hn : Odd n) :
    oddCoefficientCycles A ⟶ groupCohomology A n :=
  ModuleCat.ofHom (oddCoefficientBoundary g A).range.mkQ ≫
    (oddCoefficientCohomologyIso g hg A n hn).inv

/-- An actual generator-fixed coefficient determines its native positive even class. -/
def evenClassProjection (A : Rep k G) (n : ℕ) [NeZero n] (hn : Even n) :
    evenCoefficientCycles g A ⟶ groupCohomology A n :=
  ModuleCat.ofHom (evenCoefficientBoundary g A).range.mkQ ≫
    (evenCoefficientCohomologyIso g hg A n hn).inv

@[reassoc]
lemma oddClassProjection_chart (A : Rep k G) (n : ℕ) (hn : Odd n) :
    oddClassProjection g hg A n hn ≫ (oddCoefficientCohomologyIso g hg A n hn).hom =
      ModuleCat.ofHom (oddCoefficientBoundary g A).range.mkQ := by
  simp only [oddClassProjection, Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc]
lemma evenClassProjection_chart (A : Rep k G) (n : ℕ) [NeZero n] (hn : Even n) :
    evenClassProjection g hg A n hn ≫ (evenCoefficientCohomologyIso g hg A n hn).hom =
      ModuleCat.ofHom (evenCoefficientBoundary g A).range.mkQ := by
  simp only [evenClassProjection, Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[simp]
lemma oddClassProjection_chart_apply (A : Rep k G) (n : ℕ) (hn : Odd n)
    (x : oddCoefficientCycles A) :
    (oddCoefficientCohomologyIso g hg A n hn).hom.hom ((oddClassProjection g hg A n hn).hom x) =
      (oddCoefficientBoundary g A).range.mkQ x := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg (fun f : oddCoefficientCycles A ⟶ oddCoefficientQuotient g A => f.hom x)
      (oddClassProjection_chart g hg A n hn)

@[simp]
lemma evenClassProjection_chart_apply (A : Rep k G) (n : ℕ) [NeZero n] (hn : Even n)
    (x : evenCoefficientCycles g A) :
    (evenCoefficientCohomologyIso g hg A n hn).hom.hom ((evenClassProjection g hg A n hn).hom x) =
      (evenCoefficientBoundary g A).range.mkQ x := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg (fun f : evenCoefficientCycles g A ⟶ evenCoefficientQuotient g A => f.hom x)
      (evenClassProjection_chart g hg A n hn)

/-- The odd class is zero exactly when its coefficient is an actual generator difference. -/
lemma oddClassProjection_eq_zero_iff (A : Rep k G) (n : ℕ) (hn : Odd n)
    (x : oddCoefficientCycles A) :
    (oddClassProjection g hg A n hn).hom x = 0 ↔ x.val ∈ (coefficientDifference g A).hom.range := by
  rw [← map_eq_zero_iff (oddCoefficientCohomologyIso g hg A n hn).hom.hom
    ((ModuleCat.mono_iff_injective (oddCoefficientCohomologyIso g hg A n hn).hom).1 inferInstance),
    oddClassProjection_chart_apply]
  exact ShortComplex.moduleCatConcreteClass_eq_zero_iff (subCompNormHom A g) x

/-- The positive even class is zero exactly when its coefficient is an actual norm. -/
lemma evenClassProjection_eq_zero_iff (A : Rep k G) (n : ℕ) [NeZero n] (hn : Even n)
    (x : evenCoefficientCycles g A) :
    (evenClassProjection g hg A n hn).hom x = 0 ↔ x.val ∈ (coefficientNorm A).hom.range := by
  rw [← map_eq_zero_iff (evenCoefficientCohomologyIso g hg A n hn).hom.hom
    ((ModuleCat.mono_iff_injective (evenCoefficientCohomologyIso g hg A n hn).hom).1 inferInstance),
    evenClassProjection_chart_apply]
  exact ShortComplex.moduleCatConcreteClass_eq_zero_iff (normHomCompSub A g) x

lemma oddClassProjection_eq_iff (A : Rep k G) (n : ℕ) (hn : Odd n)
    (x y : oddCoefficientCycles A) :
    (oddClassProjection g hg A n hn).hom x = (oddClassProjection g hg A n hn).hom y ↔
      x.val - y.val ∈ (coefficientDifference g A).hom.range := by
  rw [← sub_eq_zero, ← map_sub, oddClassProjection_eq_zero_iff]
  rfl

lemma evenClassProjection_eq_iff (A : Rep k G) (n : ℕ) [NeZero n] (hn : Even n)
    (x y : evenCoefficientCycles g A) :
    (evenClassProjection g hg A n hn).hom x = (evenClassProjection g hg A n hn).hom y ↔
      x.val - y.val ∈ (coefficientNorm A).hom.range := by
  rw [← sub_eq_zero, ← map_sub, evenClassProjection_eq_zero_iff]
  rfl

@[reassoc]
lemma oddClassProjection_naturality (f : A ⟶ B) (n : ℕ) (hn : Odd n) :
    oddClassProjection g hg A n hn ≫ groupCohomology.map (MonoidHom.id G) f n =
      oddCoefficientCyclesMap g f ≫ oddClassProjection g hg B n hn := by
  dsimp only [oddClassProjection]
  rw [Category.assoc, oddCoefficientCohomologyIso_inv_naturality,
    ← Category.assoc, oddCoefficientQuotientMap_π, Category.assoc]

@[reassoc]
lemma evenClassProjection_naturality (f : A ⟶ B) (n : ℕ) [NeZero n] (hn : Even n) :
    evenClassProjection g hg A n hn ≫ groupCohomology.map (MonoidHom.id G) f n =
      evenCoefficientCyclesMap g f ≫ evenClassProjection g hg B n hn := by
  dsimp only [evenClassProjection]
  rw [Category.assoc, evenCoefficientCohomologyIso_inv_naturality,
    ← Category.assoc, evenCoefficientQuotientMap_π, Category.assoc]

instance oddClassProjection_epi (A : Rep k G) (n : ℕ) (hn : Odd n) :
    Epi (oddClassProjection g hg A n hn) := by
  letI : Epi (ModuleCat.ofHom (oddCoefficientBoundary g A).range.mkQ) :=
    (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
  dsimp only [oddClassProjection]
  infer_instance

instance evenClassProjection_epi (A : Rep k G) (n : ℕ) [NeZero n] (hn : Even n) :
    Epi (evenClassProjection g hg A n hn) := by
  letI : Epi (ModuleCat.ofHom (evenCoefficientBoundary g A).range.mkQ) :=
    (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
  dsimp only [evenClassProjection]
  infer_instance

end Rep.FiniteCyclicGroup
