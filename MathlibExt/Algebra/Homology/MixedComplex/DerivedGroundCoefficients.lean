/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ResolvedCoefficientOrdinaryTensor
public import MathlibExt.Algebra.Homology.MixedComplex.ConnesFunctorComparison
public import MathlibExt.Algebra.Homology.MixedComplex.Coefficients
public import MathlibExt.Algebra.Category.ModuleCat.ProjectiveFlatTargetTensor

/-!
# SBI maps on resolved ground-coefficient models

Resolve the ground coefficient module and tensor its native resolution with
the underlying complex or the canonical Connes total. Flatness of the fixed
complex terms earns comparison with the actual coefficient mixed complex.
The SBI maps on these resolved homology objects are transported through those
computed comparisons; no output isomorphism is assumed.

All coefficient modules are allowed. Exactness of the resulting SBI sequence
comes from the canonical Connes presentation, not from tensoring its homology
sequence. Actual coefficient maps and mixed maps give compatible `I`, `S`, and
`B` maps. The fixed-complex and coefficient carrier universes are independent.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace MixedComplex.DerivedGroundCoefficients

variable (R : Type u) [CommRing R]

local notation "C" => ModuleCat.{max u v} R
local notation "E" => ModuleCat.{max u v w} R
open ModuleCat
local notation "c" => ComplexShape.down ℕ

variable (K : MixedComplex C) (M : ModuleCat.{max u w} R)

local instance coefficientFiniteColimits (N : ModuleCat.{max u w} R) :
    PreservesFiniteColimits
      ((ModuleCat.tensorBifunctorAt.{u, max u w, max u v} R).obj N) :=
  ModuleCat.projectiveCoefficientTensor_preservesFiniteColimits R N

/-- The canonical coefficient mixed complex is the public tensor functor,
including its actual Connes operator. -/
abbrev coefficientMixed : MixedComplex E := ((coefficientFunctor R).obj M).obj K

/-- Resolve the arbitrary ground coefficient in the underlying mixed complex. -/
abbrev ordinaryModel : ChainComplex E ℕ := ResolvedCoefficientTensor.model R K.underlying M

/-- Resolve the same coefficient in the actual canonical Connes total. -/
abbrev cyclicModel : ChainComplex E ℕ := ResolvedCoefficientTensor.model R K.connesTotal M

/-- The ordinary comparison uses the native resolution augmentation and the
computed tensor-single coordinate isomorphism. -/
def ordinaryComparison : ordinaryModel R K M ⟶ (coefficientMixed R K M).underlying :=
  ResolvedCoefficientTensor.augmentation R K.underlying M ≫
    (ResolvedCoefficientTensor.ordinaryCoefficientTensorIso R K.underlying M).hom

/-- The cyclic comparison additionally uses the characterized Connes total
comparison of the actual fixed-coefficient tensor functor. -/
def cyclicComparison : cyclicModel R K M ⟶ (coefficientMixed R K M).connesTotal :=
  ResolvedCoefficientTensor.augmentation R K.connesTotal M ≫
    (ResolvedCoefficientTensor.ordinaryCoefficientTensorIso R K.connesTotal M).hom ≫
    (mapConnesTotalIso ((ModuleCat.tensorBifunctorAt R).obj M) K).hom

/-- Simultaneous change uses the actual public coefficient bifunctor. -/
def coefficientMixedMap {K L : MixedComplex C}
    {M N : ModuleCat.{max u w} R} (f : M ⟶ N) (a : K ⟶ L) :
    coefficientMixed R K M ⟶ coefficientMixed R L N :=
  ((coefficientFunctor R).map f).app K ≫ ((coefficientFunctor R).obj N).map a

/-- The underlying comparison retains the literal coefficient-resolution map
and the literal underlying mixed-complex map. -/
@[reassoc]
theorem ordinaryComparison_naturality {K L : MixedComplex C}
    {M N : ModuleCat.{max u w} R} (f : M ⟶ N) (a : K ⟶ L) :
    ResolvedCoefficientTensor.simultaneousChainMap R a.underlying f ≫ ordinaryComparison R L N =
      ordinaryComparison R K M ≫ (coefficientMixedMap R f a).underlying :=
  ResolvedCoefficientTensor.augmentation_termwise_baseChange R a.underlying f

/-- The total comparison has the same strict naturality through the actual
native Connes total map and the actual coefficient mixed-complex map. -/
@[reassoc]
theorem cyclicComparison_naturality {K L : MixedComplex C}
    {M N : ModuleCat.{max u w} R} (f : M ⟶ N) (a : K ⟶ L) :
    ResolvedCoefficientTensor.simultaneousChainMap R ((connesTotalFunctor (C := C)).map a) f ≫
        cyclicComparison R L N =
      cyclicComparison R K M ≫
        (connesTotalFunctor (C := E)).map (coefficientMixedMap R f a) := by
  dsimp only [cyclicComparison]
  rw [← Category.assoc, ← Category.assoc, ResolvedCoefficientTensor.augmentation_termwise_baseChange,
    Category.assoc, Category.assoc]
  exact congrArg (fun b => ResolvedCoefficientTensor.augmentation R K.connesTotal M ≫
    (ResolvedCoefficientTensor.ordinaryCoefficientTensorIso R K.connesTotal M).hom ≫ b)
    (mapConnesTotalIso_naturality
      ((ModuleCat.tensorBifunctorAt R).obj M)
      ((ModuleCat.tensorBifunctorAt R).obj N)
      ((ModuleCat.tensorBifunctorAt R).map f) a)

variable [∀ n, Module.Flat R (K.underlying.X n)]

/-- Flat underlying terms earn the ordinary homology comparison for every
coefficient module, even when that module is nonflat. -/
def ordinaryHomologyIso (n : ℕ) :
    (ordinaryModel R K M).homology n ≅ (coefficientMixed R K M).underlying.homology n :=
  ResolvedCoefficientTensor.ordinaryHomologyIsoOfFlatTerms R K.underlying M n ≪≫
    (HomologicalComplex.homologyFunctor E c n).mapIso
      (ResolvedCoefficientTensor.ordinaryCoefficientTensorIso R K.underlying M)

variable [∀ n, Module.Flat R (K.connesTotal.X n)]

/-- Flat Connes-total terms earn the cyclic homology comparison through the
actual tensor augmentation and canonical coefficient total. -/
def cyclicHomologyIso (n : ℕ) :
    (cyclicModel R K M).homology n ≅ (coefficientMixed R K M).connesTotal.homology n :=
  ResolvedCoefficientTensor.ordinaryHomologyIsoOfFlatTerms R K.connesTotal M n ≪≫
    (HomologicalComplex.homologyFunctor E c n).mapIso
      (ResolvedCoefficientTensor.ordinaryCoefficientTensorIso R K.connesTotal M ≪≫
        mapConnesTotalIso ((ModuleCat.tensorBifunctorAt R).obj M) K)

/-- Both model comparisons are induced by their actual comparison chain maps. -/
theorem ordinaryHomologyIso_hom (n : ℕ) :
    (ordinaryHomologyIso R K M n).hom = HomologicalComplex.homologyMap
      (ordinaryComparison R K M) n :=
  (HomologicalComplex.homologyMap_comp _ _ n).symm

theorem cyclicHomologyIso_hom (n : ℕ) :
    (cyclicHomologyIso R K M n).hom = HomologicalComplex.homologyMap
      (cyclicComparison R K M) n := by
  change HomologicalComplex.homologyMap
      (ResolvedCoefficientTensor.augmentation R K.connesTotal M) n ≫
        HomologicalComplex.homologyMap
          ((ResolvedCoefficientTensor.ordinaryCoefficientTensorIso R K.connesTotal M).hom ≫
            (mapConnesTotalIso ((ModuleCat.tensorBifunctorAt R).obj M) K).hom) n = _
  rw [← HomologicalComplex.homologyMap_comp]
  rfl

/-- The exact SBI maps live on the actual resolved ordinary and Connes-total
homology objects, using only computed comparison isomorphisms. -/
def diagram : NatSBIDiagram (A := E) where
  H n := (ordinaryModel R K M).homology n
  HC n := (cyclicModel R K M).homology n
  I n := (ordinaryHomologyIso R K M n).hom ≫
    (((coefficientSBIFunctor R).obj M).obj K).I n ≫ (cyclicHomologyIso R K M n).inv
  S n := (cyclicHomologyIso R K M (n + 2)).hom ≫
    (((coefficientSBIFunctor R).obj M).obj K).S n ≫ (cyclicHomologyIso R K M n).inv
  B n := (cyclicHomologyIso R K M n).hom ≫
    (((coefficientSBIFunctor R).obj M).obj K).B n ≫ (ordinaryHomologyIso R K M (n + 1)).inv
  S_comp_B n := by simp only [Category.assoc, Iso.inv_hom_id_assoc,
    NatSBIDiagram.S_comp_B_assoc, comp_zero]
  B_comp_I n := by simp only [Category.assoc, Iso.inv_hom_id_assoc,
    NatSBIDiagram.B_comp_I_assoc, comp_zero]
  I_comp_S n := by simp only [Category.assoc, Iso.inv_hom_id_assoc,
    NatSBIDiagram.I_comp_S_assoc, comp_zero]

/-- The resolved diagram is canonically isomorphic to the native coefficient
SBI diagram, with both comparison families already constructed. -/
def diagramIso : diagram R K M ≅ (((coefficientSBIFunctor R).obj M).obj K) :=
  NatSBIDiagram.Hom.isoOfComponents (ordinaryHomologyIso R K M)
    (cyclicHomologyIso R K M) (fun _ => by simp [diagram, Category.assoc])
    (fun _ => by simp [diagram, Category.assoc])
    (fun _ => by simp [diagram, Category.assoc])

/-- The three consecutive pairs are exact by the native Connes SBI sequence,
transported through the earned model comparisons. -/
theorem diagram_exact : (diagram R K M).Exact := by
  let e := diagramIso R K M
  let h := coefficientSBIFunctor_exact R M K
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact (ShortComplex.exact_iff_of_iso
      (ShortComplex.isoMk (cyclicHomologyIso R K M (n + 2))
        (cyclicHomologyIso R K M n) (ordinaryHomologyIso R K M (n + 1))
        (e.hom.S_naturality n.symm) (e.hom.B_naturality n.symm))).2 (h.exact_SB n)
  · intro n
    exact (ShortComplex.exact_iff_of_iso
      (ShortComplex.isoMk (cyclicHomologyIso R K M n)
        (ordinaryHomologyIso R K M (n + 1)) (cyclicHomologyIso R K M (n + 1))
        (e.hom.B_naturality n.symm) (e.hom.I_naturality (n + 1).symm))).2 (h.exact_BI n)
  · intro n
    exact (ShortComplex.exact_iff_of_iso
      (ShortComplex.isoMk (ordinaryHomologyIso R K M (n + 2))
        (cyclicHomologyIso R K M (n + 2)) (cyclicHomologyIso R K M n)
        (e.hom.I_naturality (n + 2).symm) (e.hom.S_naturality n.symm))).2 (h.exact_IS n)

/-- The degree-zero inclusion is an isomorphism and the degree-one inclusion
is an epimorphism, as in the canonical coefficient SBI presentation. -/
theorem diagram_connectiveBoundary : (diagram R K M).ConnectiveBoundary := by
  let h := coefficientSBIFunctor_connectiveBoundary R M K
  letI := h.isIso_I_zero
  letI := h.epi_I_one
  constructor
  · change IsIso ((ordinaryHomologyIso R K M 0).hom ≫
      (((coefficientSBIFunctor R).obj M).obj K).I 0 ≫ (cyclicHomologyIso R K M 0).inv)
    infer_instance
  · change Epi ((ordinaryHomologyIso R K M 1).hom ≫
      (((coefficientSBIFunctor R).obj M).obj K).I 1 ≫ (cyclicHomologyIso R K M 1).inv)
    infer_instance

variable {K} {L : MixedComplex C}
  [∀ n, Module.Flat R (L.underlying.X n)] [∀ n, Module.Flat R (L.connesTotal.X n)]
  {M} {N : ModuleCat.{max u w} R}

/-- The actual public coefficient and mixed-complex maps give the morphism of
resolved SBI diagrams, with no assumed outcome comparison. -/
def map (f : M ⟶ N) (a : K ⟶ L) : diagram R K M ⟶ diagram R L N :=
  (diagramIso R K M).hom ≫
    (connesSBIDiagramFunctor (C := E)).map (coefficientMixedMap R f a) ≫
      (diagramIso R L N).inv

/-- The ordinary component is exactly the native resolved tensor base-change map. -/
theorem map_hMap (f : M ⟶ N) (a : K ⟶ L) (n : ℕ) :
    (map R f a).hMap n = ResolvedCoefficientTensor.baseChange R a.underlying f n := by
  apply (cancel_mono (ordinaryHomologyIso R L N n).hom).1
  change ((ordinaryHomologyIso R K M n).hom ≫
      HomologicalComplex.homologyMap (coefficientMixedMap R f a).underlying n ≫
        (ordinaryHomologyIso R L N n).inv) ≫ (ordinaryHomologyIso R L N n).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [ordinaryHomologyIso_hom, ordinaryHomologyIso_hom,
    ResolvedCoefficientTensor.baseChange_eq_homologyMap,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun b => HomologicalComplex.homologyMap b n)
    (ordinaryComparison_naturality R f a).symm

/-- The cyclic component is exactly the resolved map of the actual Connes total. -/
theorem map_hcMap (f : M ⟶ N) (a : K ⟶ L) (n : ℕ) :
    (map R f a).hcMap n = ResolvedCoefficientTensor.baseChange R ((connesTotalFunctor (C := C)).map a) f n := by
  apply (cancel_mono (cyclicHomologyIso R L N n).hom).1
  have hn : ((connesSBIDiagramFunctor (C := E)).map (coefficientMixedMap R f a)).hcMap n =
      HomologicalComplex.homologyMap
        ((connesTotalFunctor (C := E)).map (coefficientMixedMap R f a)) n :=
    connesCyclicMap_hcMap (coefficientMixedMap R f a) n
  change ((cyclicHomologyIso R K M n).hom ≫
      ((connesSBIDiagramFunctor (C := E)).map (coefficientMixedMap R f a)).hcMap n ≫
        (cyclicHomologyIso R L N n).inv) ≫ (cyclicHomologyIso R L N n).hom = _
  rw [hn]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [cyclicHomologyIso_hom, cyclicHomologyIso_hom,
    ResolvedCoefficientTensor.baseChange_eq_homologyMap,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun b => HomologicalComplex.homologyMap b n)
    (cyclicComparison_naturality R f a).symm

/-- Inclusion followed by the resolved SBI boundary reads the actual mixed
operator on ordinary coefficient cycles, through the computed ordinary comparison. -/
@[reassoc]
theorem I_B_on_cycles (n : ℕ) :
    (coefficientMixed R K M).underlying.homologyπ n ≫
        (ordinaryHomologyIso R K M n).inv ≫ (diagram R K M).I n ≫
          (diagram R K M).B n =
      (coefficientMixed R K M).cyclesB n ≫
        (coefficientMixed R K M).underlying.homologyπ (n + 1) ≫
          (ordinaryHomologyIso R K M (n + 1)).inv := by
  simp only [diagram, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← Category.assoc, coefficientSBIFunctor_I_B_on_cycles]
  simp only [Category.assoc]

end MixedComplex.DerivedGroundCoefficients
