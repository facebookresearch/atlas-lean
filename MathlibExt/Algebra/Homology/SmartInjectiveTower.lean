/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SmartTruncationTower
public import MathlibExt.Algebra.Homology.SequentialMilnorSplit
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.CategoryTheory.MorphismProperty.Factorization

/-!
# A strict tower of actual bounded injective models of smart truncations

Begin with the native bounded injective right resolution of τ≥0 I. At the
next cut, factor the actual map τ≥−(n+1) I→Jₙ as a native trivial cofibration
followed by a fibration. The factorization's original equality makes the new
unit square commute literally. Its target is fibrant, so the new intermediate
complex is fibrant and consists of injective objects in bounded degrees.

Native sequence constructors turn these actual bonding maps into a strict
tower. Each model is K-injective by the native bounded theorem. Fibration
kernels are injective, so native short-exact splitting gives degreewise
sections and the existing split-difference API earns epimorphy of the actual
complex product difference. No homotopy-commuting square is used as a literal one.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite HomotopicalAlgebra
open scoped CochainComplex.Plus.modelCategoryQuillen

namespace CochainComplex.SmartInjectiveTower

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]

structure Stage (I : CochainComplex C ℤ) (n : ℕ) where
  model : CochainComplex.Plus C
  unit : SmartTruncationTower.object I n ⟶ model
  quasiIso : QuasiIso unit.hom
  fibrant : IsFibrant model

/-- The first model is an actual native bounded injective right resolution. -/
def initial (I : CochainComplex C ℤ) : Stage I 0 := by
  let r : (CochainComplex.Plus.localizerMorphism C).RightResolution
      (SmartTruncationTower.object I 0) := Classical.arbitrary _
  let M := (InjectiveObject.ι C).mapCochainComplexPlus.obj r.X₁
  have hinj (i : ℤ) : Injective (M.obj.X i) := by dsimp [M]; infer_instance
  exact
    { model := M
      unit := r.w
      quasiIso := r.hw
      fibrant := (CochainComplex.Plus.modelCategoryQuillen.isFibrant_iff M).mpr hinj }

/-- Factor the actual next-cut map into the current model with the native
bounded trivial-cofibration/fibration factorization. -/
def factor (I : CochainComplex C ℤ) (n : ℕ) (s : Stage I n) :
    MorphismProperty.MapFactorizationData (trivialCofibrations (CochainComplex.Plus C))
      (fibrations (CochainComplex.Plus C)) (SmartTruncationTower.bond I n ≫ s.unit) :=
  MorphismProperty.factorizationData _ _ _

def next (I : CochainComplex C ℤ) (n : ℕ) (s : Stage I n) : Stage I (n + 1) := by
  let f := factor I n s
  haveI : Fibration f.p := (HomotopicalAlgebra.fibration_iff f.p).mpr f.hp
  haveI : IsFibrant s.model := s.fibrant
  exact
    { model := f.Z
      unit := f.i
      quasiIso := f.hi.2
      fibrant := HomotopicalAlgebra.isFibrant_of_fibration f.p }

def stages (I : CochainComplex C ℤ) : ∀ n : ℕ, Stage I n
  | 0 => initial I
  | n + 1 => next I n (stages I n)

def bond (I : CochainComplex C ℤ) (n : ℕ) : (stages I (n + 1)).model ⟶ (stages I n).model :=
  (factor I n (stages I n)).p

/-- This is the original native factor equation, with the actual target fixed. -/
@[reassoc]
theorem unit_bond (I : CochainComplex C ℤ) (n : ℕ) :
    (stages I (n + 1)).unit ≫ bond I n = SmartTruncationTower.bond I n ≫ (stages I n).unit :=
  (factor I n (stages I n)).fac

@[reassoc]
theorem unit_bond_hom (I : CochainComplex C ℤ) (n : ℕ) :
    (stages I (n + 1)).unit.hom ≫ (bond I n).hom =
      (SmartTruncationTower.bond I n).hom ≫ (stages I n).unit.hom :=
  congrArg (fun f => f.hom) (unit_bond I n)

instance stage_quasiIso (I : CochainComplex C ℤ) (n : ℕ) : QuasiIso (stages I n).unit.hom :=
  (stages I n).quasiIso

/-- Every successor unit is the actual native trivial cofibration and hence mono. -/
theorem successor_unit_mono (I : CochainComplex C ℤ) (n : ℕ) : Mono (stages I (n + 1)).unit.hom := by
  let f := factor I n (stages I n)
  have hm : Mono f.i := f.hi.1
  exact (CochainComplex.Plus.mono_iff f.i).mp hm

instance stage_injective (I : CochainComplex C ℤ) (n : ℕ) (i : ℤ) : Injective ((stages I n).model.obj.X i) :=
  (CochainComplex.Plus.modelCategoryQuillen.isFibrant_iff (stages I n).model).mp (stages I n).fibrant i

instance stage_isKInjective (I : CochainComplex C ℤ) (n : ℕ) : (stages I n).model.obj.IsKInjective := by
  obtain ⟨d, hd⟩ := (stages I n).model.property
  haveI := hd
  exact CochainComplex.isKInjective_of_injective (stages I n).model.obj d

instance bond_fibration (I : CochainComplex C ℤ) (n : ℕ) : Fibration (bond I n) :=
  (HomotopicalAlgebra.fibration_iff (bond I n)).mpr (factor I n (stages I n)).hp

theorem bond_degree_property (I : CochainComplex C ℤ) (n : ℕ) (i : ℤ) :
    CategoryTheory.Abelian.epiWithInjectiveKernel ((bond I n).hom.f i) :=
  (CochainComplex.Plus.modelCategoryQuillen.fibration_iff (bond I n)).mp inferInstance i

/-- Native injective-kernel splitting supplies actual degreewise transition sections. -/
instance bond_degree_split (I : CochainComplex C ℤ) (n : ℕ) (i : ℤ) :
    IsSplitEpi ((bond I n).hom.f i) := by
  obtain ⟨K, _, k, hk, ⟨s⟩⟩ :=
    (CategoryTheory.Abelian.epiWithInjectiveKernel_iff ((bond I n).hom.f i)).mp
      (bond_degree_property I n i)
  exact ⟨s.s, s.s_g⟩

def towerPlus (I : CochainComplex C ℤ) : ℕᵒᵖ ⥤ CochainComplex.Plus C := Functor.ofOpSequence (bond I)

def tower (I : CochainComplex C ℤ) : ℕᵒᵖ ⥤ CochainComplex C ℤ := towerPlus I ⋙ CochainComplex.Plus.ι C

@[simp]
theorem tower_bond (I : CochainComplex C ℤ) (n : ℕ) :
    (tower I).map (homOfLE (Nat.le_succ n)).op = (bond I n).hom := by
  simp only [tower, towerPlus, Functor.comp_map, Functor.ofOpSequence_map_homOfLE_succ]

abbrev unitStage (I : CochainComplex C ℤ) (n : ℕ) : I ⟶ (tower I).obj (op n) :=
  SmartTruncationTower.projection I n ≫ (stages I n).unit.hom

@[reassoc]
theorem unitStage_bond (I : CochainComplex C ℤ) (n : ℕ) :
    unitStage I (n + 1) ≫ (tower I).map (homOfLE (Nat.le_succ n)).op = unitStage I n := by
  rw [tower_bond]
  dsimp only [unitStage]
  rw [Category.assoc, unit_bond_hom, ← Category.assoc, SmartTruncationTower.projection_bond]

/-- The original complex maps into the literal model tower through its actual units. -/
def cone (I : CochainComplex C ℤ) : Cone (tower I) :=
  Cone.mk I (NatTrans.ofOpSequence (unitStage I) (fun n => by
    simp only [Functor.const_map, Category.id_comp]
    exact (unitStage_bond I n).symm))

section Products

variable [HasCountableProducts C]

def degreeSections (I : CochainComplex C ℤ) : SequentialDegreeSections (tower I) :=
  fun i n => CategoryTheory.section_ ((bond I n).hom.f i)

theorem degreeSections_id (I : CochainComplex C ℤ) (i : ℤ) (n : ℕ) :
    degreeSections I i n ≫ ((tower I).map (homOfLE (Nat.le_succ n)).op).f i = 𝟙 _ := by
  rw [tower_bond]
  exact IsSplitEpi.id ((bond I n).hom.f i)

/-- The existing finite-recursion difference engine gives the actual complex epimorphism. -/
theorem difference_epi (I : CochainComplex C ℤ) : Epi (sequentialDifference (tower I)) :=
  epi_sequentialDifference_of_degree_sections (tower I) (degreeSections I) (degreeSections_id I)

end Products

end CochainComplex.SmartInjectiveTower
