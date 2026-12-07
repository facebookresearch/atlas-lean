/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.TensorBifunctor
public import MathlibExt.Algebra.Homology.TotalComplexDownNat
public import MathlibExt.Algebra.Homology.FirstQuadrantTotalQuasiIso
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.RingTheory.Flat.Basic

/-!
# Resolved ground coefficients in a nonnegative chain complex

For a complex `K` of ground modules and an arbitrary coefficient module `M`,
apply the native tensor-total bifunctor to `K` and a projective resolution of
`M`. Native projective-resolution homotopies make its homology functorial in
coefficients and natural in actual complex maps. They also give the comparison
with every supplied projective coefficient resolution.

The augmentation to the ordinary coefficient tensor complex always exists and
is natural. It is a quasi-isomorphism when the terms of `K` are flat: the row
tensor functors then preserve homology, and the existing first-quadrant total
comparison applies. Flatness of `M` is not required. The complex and coefficient
carrier universes are independent.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace ModuleCat.ResolvedCoefficientTensor

variable (R : Type u) [CommRing R]

local notation "C" => ModuleCat.{max u w} R
local notation "D" => ModuleCat.{v} R
local notation "E" => ModuleCat.{max u v w} R
local notation "F" => ModuleCat.tensorBifunctorAt.{u, v, max u w} R
local notation "c" => ComplexShape.down ℕ

local instance hasTotal (K : ChainComplex D ℕ) (P : ChainComplex C ℕ) :
    HomologicalComplex.HasMapBifunctor K P F c :=
  HomologicalComplex₂.hasTotalDownNat _

local notation "T" => F.map₂HomologicalComplex c c c

/-- Tensor-total with the fixed complex, using the native heterogeneous tensor
bifunctor and native nonnegative totalization. -/
def complexFunctor (K : ChainComplex D ℕ) :
    ChainComplex C ℕ ⥤ ChainComplex E ℕ := T.obj K

/-- The tensor-total coefficient model computed on a supplied projective
resolution, with no flatness assumption on its augmentation target. -/
def modelWithResolution (K : ChainComplex D ℕ) {M : C} (P : ProjectiveResolution M) :
    ChainComplex E ℕ := (complexFunctor R K).obj P.complex

/-- The canonical resolved coefficient model uses the native chosen projective
resolution. Its differential and total signs are those of the native bifunctor. -/
def model (K : ChainComplex D ℕ) (M : C) : ChainComplex E ℕ :=
  modelWithResolution R K (projectiveResolution M)

/-- The native lift of an actual coefficient map gives the model chain map. -/
def coefficientMap (K : ChainComplex D ℕ) {M N : C} (f : M ⟶ N) :
    model R K M ⟶ model R K N :=
  (complexFunctor R K).map
    (ProjectiveResolution.lift f (projectiveResolution M) (projectiveResolution N))

/-- Tensor-total sends a coefficient-resolution homotopy to a homotopy, using
the native second-variable tensor homotopy with its total signs. -/
def mapCoefficientHomotopy (K : ChainComplex D ℕ)
    {P Q : ChainComplex C ℕ} {a b : P ⟶ Q} (h : Homotopy a b) :
    Homotopy ((complexFunctor R K).map a) ((complexFunctor R K).map b) :=
  HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 K) h F c

/-- The canonical model and any supplied projective coefficient resolution are
homotopy equivalent by the native resolution comparison and tensor homotopies. -/
def comparison (K : ChainComplex D ℕ) {M : C} (P : ProjectiveResolution M) :
    HomotopyEquiv (model R K M) (modelWithResolution R K P) := by
  let h := ProjectiveResolution.homotopyEquiv (projectiveResolution M) P
  let t := complexFunctor R K
  exact
    { hom := t.map h.hom
      inv := t.map h.inv
      homotopyHomInvId :=
        (Homotopy.ofEq (t.map_comp h.hom h.inv).symm).trans
          ((mapCoefficientHomotopy R K h.homotopyHomInvId).trans
            (Homotopy.ofEq (t.map_id _)))
      homotopyInvHomId :=
        (Homotopy.ofEq (t.map_comp h.inv h.hom).symm).trans
          ((mapCoefficientHomotopy R K h.homotopyInvHomId).trans
            (Homotopy.ofEq (t.map_id _))) }

/-- The resolved tensor homology functor is the native resolution functor
followed by tensor-total and homology; its laws use native lift homotopies. -/
def homologyFunctor (K : ChainComplex D ℕ) (n : ℕ) : C ⥤ E where
  obj M := (model R K M).homology n
  map f := HomologicalComplex.homologyMap (coefficientMap R K f) n
  map_id M := by
    let P := projectiveResolution M
    have h := mapCoefficientHomotopy R K (ProjectiveResolution.liftIdHomotopy M P)
    change HomologicalComplex.homologyMap ((complexFunctor R K).map
      (ProjectiveResolution.lift (𝟙 M) P P)) n = 𝟙 _
    rw [h.homologyMap_eq n, (complexFunctor R K).map_id,
      HomologicalComplex.homologyMap_id]
  map_comp {M N P} f g := by
    let PM := projectiveResolution M
    let PN := projectiveResolution N
    let PP := projectiveResolution P
    have h := mapCoefficientHomotopy R K
      (ProjectiveResolution.liftCompHomotopy f g PM PN PP)
    change HomologicalComplex.homologyMap ((complexFunctor R K).map
      (ProjectiveResolution.lift (f ≫ g) PM PP)) n =
      HomologicalComplex.homologyMap ((complexFunctor R K).map
        (ProjectiveResolution.lift f PM PN)) n ≫
      HomologicalComplex.homologyMap ((complexFunctor R K).map
        (ProjectiveResolution.lift g PN PP)) n
    rw [h.homologyMap_eq n, (complexFunctor R K).map_comp,
      HomologicalComplex.homologyMap_comp]

/-- An actual complex map induces a natural transformation of the resolved
coefficient homology functors. -/
def complexMap {K L : ChainComplex D ℕ} (a : K ⟶ L) (n : ℕ) :
    homologyFunctor R K n ⟶ homologyFunctor R L n where
  app M := HomologicalComplex.homologyMap ((T.map a).app (projectiveResolution M).complex) n
  naturality {M N} f := by
    have h := (T.map a).naturality
      (ProjectiveResolution.lift f (projectiveResolution M) (projectiveResolution N))
    simpa only [Functor.comp_map, HomologicalComplex.homologyMap_comp] using
      congrArg (fun b => HomologicalComplex.homologyMap b n) h

/-- Simultaneous complex and coefficient change is the coefficient map followed
by the native complex transformation on the target coefficient resolution. -/
def baseChange {K L : ChainComplex D ℕ} (a : K ⟶ L) {M N : C} (f : M ⟶ N) (n : ℕ) :
    (model R K M).homology n ⟶ (model R L N).homology n :=
  (homologyFunctor R K n).map f ≫ (complexMap R a n).app N

/-- The two orders of changing the complex and the coefficient give the same
resolved tensor homology map. -/
theorem baseChange_commutes {K L : ChainComplex D ℕ} (a : K ⟶ L)
    {M N : C} (f : M ⟶ N) (n : ℕ) :
    baseChange R a f n = (complexMap R a n).app M ≫ (homologyFunctor R L n).map f :=
  (complexMap R a n).naturality f

/-- Every supplied projective coefficient resolution computes the same resolved
tensor homology, through the actual native resolution homotopy equivalence. -/
def homologyIsoWithResolution (K : ChainComplex D ℕ) {M : C}
    (P : ProjectiveResolution M) (n : ℕ) :
    (model R K M).homology n ≅ (modelWithResolution R K P).homology n :=
  (comparison R K P).toHomologyIso n

/-- The homology comparison to supplied coefficient resolutions is natural in
every actual augmented resolution map, with no supplied homology comparison. -/
theorem homologyIsoWithResolution_coefficient_naturality (K : ChainComplex D ℕ)
    {M N : C} (P : ProjectiveResolution M) (Q : ProjectiveResolution N)
    (f : M ⟶ N) (a : P.complex ⟶ Q.complex)
    (ha : a ≫ Q.π = P.π ≫ (ChainComplex.single₀ C).map f) (n : ℕ) :
    (homologyFunctor R K n).map f ≫ (homologyIsoWithResolution R K Q n).hom =
      (homologyIsoWithResolution R K P n).hom ≫
        HomologicalComplex.homologyMap ((complexFunctor R K).map a) n := by
  let PM := projectiveResolution M
  let PN := projectiveResolution N
  let rP := (ProjectiveResolution.homotopyEquiv PM P).hom
  let rQ := (ProjectiveResolution.homotopyEquiv PN Q).hom
  let b := ProjectiveResolution.lift f PM PN
  have h₁ : (b ≫ rQ) ≫ Q.π = PM.π ≫ (ChainComplex.single₀ C).map f := by
    rw [Category.assoc, ProjectiveResolution.homotopyEquiv_hom_π,
      ProjectiveResolution.lift_commutes]
  have h₂ : (rP ≫ a) ≫ Q.π = PM.π ≫ (ChainComplex.single₀ C).map f := by
    rw [Category.assoc, ha, ← Category.assoc, ProjectiveResolution.homotopyEquiv_hom_π]
  have h := mapCoefficientHomotopy R K (ProjectiveResolution.liftHomotopy f
    (b ≫ rQ) (rP ≫ a) h₁ h₂)
  simpa only [Functor.map_comp, HomologicalComplex.homologyMap_comp] using h.homologyMap_eq n

/-- The comparison to a supplied coefficient resolution is natural in the
actual fixed-complex map through the native tensor transformation. -/
theorem homologyIsoWithResolution_complex_naturality {K L : ChainComplex D ℕ}
    (a : K ⟶ L) {M : C} (P : ProjectiveResolution M) (n : ℕ) :
    (homologyIsoWithResolution R K P n).hom ≫
        HomologicalComplex.homologyMap ((T.map a).app P.complex) n =
      (complexMap R a n).app M ≫ (homologyIsoWithResolution R L P n).hom := by
  let b := (ProjectiveResolution.homotopyEquiv (projectiveResolution M) P).hom
  have h := (T.map a).naturality b
  simpa only [HomologicalComplex.homologyMap_comp] using
    congrArg (fun f => HomologicalComplex.homologyMap f n) h

/-- Simultaneous complex/coefficient change can be computed on every pair of
supplied projective coefficient resolutions and any actual augmented lift. -/
theorem baseChange_with_supplied_resolutions {K L : ChainComplex D ℕ} (a : K ⟶ L)
    {M N : C} (P : ProjectiveResolution M) (Q : ProjectiveResolution N)
    (f : M ⟶ N) (b : P.complex ⟶ Q.complex)
    (hb : b ≫ Q.π = P.π ≫ (ChainComplex.single₀ C).map f) (n : ℕ) :
    baseChange R a f n ≫ (homologyIsoWithResolution R L Q n).hom =
      (homologyIsoWithResolution R K P n).hom ≫
        HomologicalComplex.homologyMap
          ((complexFunctor R K).map b ≫ (T.map a).app Q.complex) n := by
  dsimp only [baseChange]
  rw [Category.assoc, ← homologyIsoWithResolution_complex_naturality R a Q n,
    ← Category.assoc, homologyIsoWithResolution_coefficient_naturality R K P Q f b hb n,
    Category.assoc, HomologicalComplex.homologyMap_comp]

/-- Any two lifts of the same coefficient map induce the same tensor homology
map. The only hypothesis is the actual augmentation equation for both lifts. -/
theorem homologyMap_lift_independent (K : ChainComplex D ℕ)
    {M N : C} (P : ProjectiveResolution M) (Q : ProjectiveResolution N)
    (f : M ⟶ N) (a b : P.complex ⟶ Q.complex)
    (ha : a ≫ Q.π = P.π ≫ (ChainComplex.single₀ C).map f)
    (hb : b ≫ Q.π = P.π ≫ (ChainComplex.single₀ C).map f) (n : ℕ) :
    HomologicalComplex.homologyMap ((complexFunctor R K).map a) n =
      HomologicalComplex.homologyMap ((complexFunctor R K).map b) n :=
  (mapCoefficientHomotopy R K (ProjectiveResolution.liftHomotopy f a b ha hb)).homologyMap_eq n

/-- The ordinary coefficient tensor complex uses the native degree-zero single
coefficient complex, rather than a supplied identification of a derived output. -/
def ordinaryModel (K : ChainComplex D ℕ) (M : C) : ChainComplex E ℕ :=
  (complexFunctor R K).obj ((ChainComplex.single₀ C).obj M)

/-- Tensoring the native coefficient-resolution augmentation gives the
comparison to the ordinary coefficient tensor complex. -/
def augmentation (K : ChainComplex D ℕ) (M : C) :
    model R K M ⟶ ordinaryModel R K M :=
  (complexFunctor R K).map (projectiveResolution M).π

/-- The ordinary coefficient augmentation preserves the actual coefficient
map strictly, through the native resolution lift augmentation equation. -/
theorem augmentation_coefficient_naturality (K : ChainComplex D ℕ)
    {M N : C} (f : M ⟶ N) :
    coefficientMap R K f ≫ augmentation R K N =
      augmentation R K M ≫
        (complexFunctor R K).map ((ChainComplex.single₀ C).map f) := by
  dsimp only [coefficientMap, augmentation]
  rw [← (complexFunctor R K).map_comp, ProjectiveResolution.lift_commutes,
    (complexFunctor R K).map_comp]

/-- The coefficient augmentation is natural in the actual complex map as well. -/
theorem augmentation_complex_naturality {K L : ChainComplex D ℕ} (a : K ⟶ L) (M : C) :
    (T.map a).app (projectiveResolution M).complex ≫ augmentation R L M =
      augmentation R K M ≫ (T.map a).app ((ChainComplex.single₀ C).obj M) :=
  ((T.map a).naturality (projectiveResolution M).π).symm

/-- The simultaneous coefficient/complex map before passing to homology uses
the native coefficient lift and the native tensor complex transformation. -/
def simultaneousChainMap {K L : ChainComplex D ℕ} (a : K ⟶ L) {M N : C} (f : M ⟶ N) :
    model R K M ⟶ model R L N :=
  coefficientMap R K f ≫ (T.map a).app (projectiveResolution N).complex

/-- The actual ordinary coefficient tensor map uses the degree-zero coefficient
map and the same complex transformation. -/
def ordinaryBaseChange {K L : ChainComplex D ℕ} (a : K ⟶ L) {M N : C} (f : M ⟶ N) :
    ordinaryModel R K M ⟶ ordinaryModel R L N :=
  (complexFunctor R K).map ((ChainComplex.single₀ C).map f) ≫
    (T.map a).app ((ChainComplex.single₀ C).obj N)

/-- The derived homology map is induced by the actual simultaneous tensor chain map. -/
theorem baseChange_eq_homologyMap {K L : ChainComplex D ℕ} (a : K ⟶ L)
    {M N : C} (f : M ⟶ N) (n : ℕ) :
    baseChange R a f n = HomologicalComplex.homologyMap (simultaneousChainMap R a f) n := by
  exact (HomologicalComplex.homologyMap_comp _ _ n).symm

/-- The augmentation square commutes for simultaneous actual complex and
coefficient changes, before any flat-term hypothesis or homology isomorphism. -/
theorem augmentation_baseChange {K L : ChainComplex D ℕ} (a : K ⟶ L)
    {M N : C} (f : M ⟶ N) :
    simultaneousChainMap R a f ≫ augmentation R L N =
      augmentation R K M ≫ ordinaryBaseChange R a f := by
  dsimp only [simultaneousChainMap, ordinaryBaseChange]
  rw [Category.assoc, augmentation_complex_naturality, ← Category.assoc,
    augmentation_coefficient_naturality, Category.assoc]

/-- Tensoring with a flat fixed term preserves exact short complexes. This is
the native linear-map flatness theorem applied to the existing tensor functor. -/
theorem tensorTerm_exact (X : D) [Module.Flat R X]
    (S : ShortComplex C) (hS : S.Exact) : (S.map (F.obj X)).Exact := by
  rw [CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  exact Module.Flat.lTensor_exact (M := X) hS

/-- The row tensor functor preserves homology when its fixed term is flat;
finite-limit and finite-colimit preservation are earned from exactness. -/
theorem tensorTerm_preservesHomology (X : D) [Module.Flat R X] :
    (F.obj X).PreservesHomology := by
  have h := ((Functor.exact_tfae (F.obj X)).out 2 4).mp (tensorTerm_exact R X)
  letI : PreservesFiniteLimits (F.obj X) := h.1
  letI : PreservesFiniteColimits (F.obj X) := h.2
  infer_instance

/-- If the fixed complex has flat terms, every row maps the coefficient
resolution augmentation to a quasi-isomorphism. The existing first-quadrant
total theorem then proves the resolved-to-ordinary coefficient comparison. -/
theorem augmentation_quasiIso_of_flat_terms (K : ChainComplex D ℕ)
    [∀ j, Module.Flat R (K.X j)] (M : C) : QuasiIso (augmentation R K M) := by
  let P := projectiveResolution M
  let B := F.mapBifunctorHomologicalComplex c c
  change QuasiIso (HomologicalComplex₂.total.map
    ((B.map (𝟙 K)).app P.complex ≫ (B.obj K).map P.π) c)
  rw [B.map_id, NatTrans.id_app, Category.id_comp]
  apply HomologicalComplex₂.quasiIso_totalMap_of_objwise_firstQuadrant
  intro j
  letI : (F.obj (K.X j)).PreservesHomology := tensorTerm_preservesHomology R (K.X j)
  change QuasiIso (((F.obj (K.X j)).mapHomologicalComplex c).map P.π)
  infer_instance

/-- Under the earned flat-term criterion, the augmentation gives the homology
isomorphism to ordinary coefficients, including nonflat coefficient modules. -/
def ordinaryHomologyIsoOfFlatTerms (K : ChainComplex D ℕ)
    [∀ j, Module.Flat R (K.X j)] (M : C) (n : ℕ) :
    (model R K M).homology n ≅ (ordinaryModel R K M).homology n := by
  letI := augmentation_quasiIso_of_flat_terms R K M
  exact asIso (HomologicalComplex.homologyMap (augmentation R K M) n)

end ModuleCat.ResolvedCoefficientTensor
