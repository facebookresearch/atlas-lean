/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.InverseSystemInjectiveModels
public import MathlibExt.Algebra.Homology.SequentialHolimDerivedMilnor
public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialConnecting
public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

/-!
# Native holim of bounded below complexes of inverse systems

The native product and shifted-cone degree charts retain a lower bound of a
complex of inverse systems. Thus actual native holim gives a functor on the
bounded below cochain categories.

Exact countable products identify product homology with products of homology.
Pointwise quasi-isomorphisms therefore give product quasi-isomorphisms; the
actual native five-object homology sequence then earns quasi-isomorphy of the
native holim map. Evaluation turns actual quasi-isomorphisms of complexes of
systems into these pointwise quasi-isomorphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows HomologicalComplex Opposite

namespace CochainComplex.InverseSystemHolimPlus

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)]
  [HasCountableProducts (CochainComplex C ℤ)] [HasLimitsOfShape ℕᵒᵖ (CochainComplex C ℤ)]

theorem homologyTowerMap_isIso {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L)
    (ha : ∀ n, QuasiIso (a.app n)) (i : ℤ) : IsIso (sequentialHomologyTowerMap a i) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  haveI := ha n
  change IsIso (homologyMap (a.app n) i)
  infer_instance

/-- Exact products earn quasi-isomorphism preservation by the actual product maps. -/
theorem productMap_homology_isIso {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L)
    (ha : ∀ n, QuasiIso (a.app n)) (i : ℤ) : IsIso (homologyMap (sequentialProductMap a) i) := by
  haveI := homologyTowerMap_isIso a ha i
  haveI : IsIso (sequentialProductMap (sequentialHomologyTowerMap a i)) := by
    change IsIso (SequentialConnecting.productFunctor.map (sequentialHomologyTowerMap a i))
    infer_instance
  have hf : homologyMap (sequentialProductMap a) i =
      (sequentialProductHomologyIso K i).hom ≫
        sequentialProductMap (sequentialHomologyTowerMap a i) ≫
          (sequentialProductHomologyIso L i).inv := by
    apply (cancel_mono (sequentialProductHomologyIso L i).hom).1
    rw [SequentialHolimHomologySequence.productHomologyIso_naturality]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hf]
  infer_instance

/-- The actual native exact homology sequence earns holim quasi-isomorphism
preservation, under the stated exact-product hypothesis. -/
theorem holimMap_quasiIso {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L)
    (ha : ∀ n, QuasiIso (a.app n)) : QuasiIso (sequentialHomotopyLimitMap a) := by
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let i := j - 1
  haveI := productMap_homology_isIso a ha i
  haveI := productMap_homology_isIso a ha j
  let φ := SequentialHolimHomologySequence.nativeSequenceMap a i j (by dsimp [i]; omega)
  change IsIso (ComposableArrows.app' φ 2)
  apply ComposableArrows.isIso_of_epi_of_isIso_of_isIso_of_mono
    (SequentialHolimHomologySequence.nativeSequence_exact K i j (by dsimp [i]; omega))
    (SequentialHolimHomologySequence.nativeSequence_exact L i j (by dsimp [i]; omega)) φ
  · change Epi (homologyMap (sequentialProductMap a) i)
    infer_instance
  · change IsIso (homologyMap (sequentialProductMap a) i)
    infer_instance
  · change IsIso (homologyMap (sequentialProductMap a) j)
    infer_instance
  · change Mono (homologyMap (sequentialProductMap a) j)
    infer_instance

/-- Actual quasi-isomorphisms in the system-complex category are pointwise
quasi-isomorphisms under the native complex-of-functors construction. -/
theorem towerMap_quasiIso {I J : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} (a : I ⟶ J) [QuasiIso a] (n : ℕᵒᵖ) :
    QuasiIso ((InverseSystemInjectiveModels.towerMap a).app n) := by
  change QuasiIso ((((evaluation ℕᵒᵖ C).obj n).mapHomologicalComplex (ComplexShape.up ℤ)).map a)
  infer_instance

theorem systemHolimMap_quasiIso {I J : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} (a : I ⟶ J) [QuasiIso a] :
    QuasiIso (sequentialHomotopyLimitMap (InverseSystemInjectiveModels.towerMap a)) :=
  holimMap_quasiIso _ (towerMap_quasiIso a)

/-- The actual product complex retains the actual lower bound of the system complex. -/
theorem product_isStrictlyGE (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (d : ℤ) [I.IsStrictlyGE d] :
    (sequentialProduct (InverseSystemInjectiveModels.tower I)).IsStrictlyGE d := by
  rw [isStrictlyGE_iff]
  intro i hi
  have hz : IsZero (I.X i) := I.isZero_of_isStrictlyGE d i hi
  have hp : IsZero (sequentialProduct (I.X i)) := SequentialConnecting.productFunctor.map_isZero hz
  exact (Iso.isZero_iff
    (sequentialProductEvalIso (InverseSystemInjectiveModels.tower I) i)).mpr hp

/-- The original native adjacent-degree cone chart retains this same lower bound. -/
theorem holim_isStrictlyGE (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (d : ℤ) [I.IsStrictlyGE d] :
    (sequentialHomotopyLimit (InverseSystemInjectiveModels.tower I)).IsStrictlyGE d := by
  haveI := product_isStrictlyGE I d
  rw [isStrictlyGE_iff]
  intro i hi
  have hz : IsZero ((sequentialProduct (InverseSystemInjectiveModels.tower I)).X i ⊞
      (sequentialProduct (InverseSystemInjectiveModels.tower I)).X (i - 1)) :=
    (biprod_isZero_iff _ _).mpr ⟨
      (sequentialProduct (InverseSystemInjectiveModels.tower I)).isZero_of_isStrictlyGE d i hi,
      (sequentialProduct (InverseSystemInjectiveModels.tower I)).isZero_of_isStrictlyGE d (i - 1) (by omega)⟩
  exact (Iso.isZero_iff (sequentialHomotopyLimitXIso (InverseSystemInjectiveModels.tower I) i)).mpr hz

def object (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) : CochainComplex.Plus C :=
  ⟨sequentialHomotopyLimit (InverseSystemInjectiveModels.tower K.obj), by
    obtain ⟨d, hd⟩ := K.property
    haveI := hd
    exact ⟨d, holim_isStrictlyGE K.obj d⟩⟩

/-- The bounded below native holim functor uses the actual native tower maps. -/
def functor : CochainComplex.Plus (ℕᵒᵖ ⥤ C) ⥤ CochainComplex.Plus C where
  obj := object
  map a := ObjectProperty.homMk (sequentialHomotopyLimitMap (InverseSystemInjectiveModels.towerMap a.hom))
  map_id K := by
    ext i
    simp only [InverseSystemInjectiveModels.towerMap, Functor.map_id, sequentialHomotopyLimitMap_id,
      HomologicalComplex.id_f]
  map_comp a b := by
    ext i
    simp only [InverseSystemInjectiveModels.towerMap, Functor.map_comp,
      sequentialHomotopyLimitMap_comp, HomologicalComplex.comp_f]

theorem functor_quasiIso {K L : CochainComplex.Plus (ℕᵒᵖ ⥤ C)} (a : K ⟶ L)
    (ha : CochainComplex.Plus.quasiIso (ℕᵒᵖ ⥤ C) a) :
    CochainComplex.Plus.quasiIso C ((functor (C := C)).map a) := by
  haveI : QuasiIso a.hom := ha
  exact systemHolimMap_quasiIso a.hom

end CochainComplex.InverseSystemHolimPlus
