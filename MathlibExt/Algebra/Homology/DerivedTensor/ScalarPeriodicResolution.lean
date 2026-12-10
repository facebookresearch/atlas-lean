/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplexAugmentation
public import MathlibExt.Algebra.Homology.DerivedTensor.ProjectiveTor
public import MathlibExt.Algebra.Homology.ZeroDifferentialHomology
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Scalar periodic projective resolutions and their tensor homology

A square-zero scalar gives a nonnegative complex with one free rank-one
module in every degree and that scalar as each differential. Exactness of
its actual scalar map and augmentation makes it a projective resolution.
No finite projective-dimension or coefficient-flatness premise is used.

For a coefficient module annihilated by the scalar, every coefficient
differential is actually zero. Native zero-differential homology and the
native tensor unitor then compute Tor in every nonnegative degree. The
comparison preserves the actual coefficient map.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

/-- The actual rank-one scalar multiplication map. -/
def scalarPeriodicMap (a : R) : ModuleCat.of R R ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom (LinearMap.lsmul R R a)

/-- Evaluation of the scalar map is multiplication in the original ring. -/
@[simp]
theorem scalarPeriodicMap_apply (a x : R) : (scalarPeriodicMap a).hom x = a * x := rfl

/-- A square-zero scalar gives an actual nonnegative rank-one periodic complex. -/
def scalarPeriodicComplex (a : R) (ha : a * a = 0) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun _ => ModuleCat.of R R) (fun _ => scalarPeriodicMap a) (fun _ => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change a * (a * x) = 0
    rw [← mul_assoc, ha, zero_mul])

/-- Every degree is the actual original free rank-one module. -/
@[simp]
theorem scalarPeriodicComplex_X (a : R) (ha : a * a = 0) (n : ℕ) :
    (scalarPeriodicComplex a ha).X n = ModuleCat.of R R := rfl

/-- Every actual successive differential is the same original scalar map. -/
@[simp]
theorem scalarPeriodicComplex_d (a : R) (ha : a * a = 0) (n : ℕ) :
    (scalarPeriodicComplex a ha).d (n + 1) n = scalarPeriodicMap a := by
  simp only [scalarPeriodicComplex, ChainComplex.of_d]

/-- A compatible augmentation is a native map to the module in degree zero. -/
def scalarPeriodicAugmentation (a : R) (ha : a * a = 0)
    {M : ModuleCat.{u} R} (π : ModuleCat.of R R ⟶ M)
    (hπ : scalarPeriodicMap a ≫ π = 0) :
    scalarPeriodicComplex a ha ⟶ (ChainComplex.single₀ (ModuleCat.{u} R)).obj M :=
  (ChainComplex.toSingle₀Equiv (scalarPeriodicComplex a ha) M).symm
    ⟨π, by simpa only [scalarPeriodicComplex_d] using hπ⟩

/-- The actual degree-zero component is the prescribed augmentation. -/
@[simp]
theorem scalarPeriodicAugmentation_f_zero (a : R) (ha : a * a = 0)
    {M : ModuleCat.{u} R} (π : ModuleCat.of R R ⟶ M)
    (hπ : scalarPeriodicMap a ≫ π = 0) :
    (scalarPeriodicAugmentation a ha π hπ).f 0 = π :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- Actual scalar exactness and an exact surjective augmentation make the periodic
map a quasi-isomorphism. These are conditions on the displayed original maps. -/
theorem scalarPeriodicAugmentation_quasiIso (a : R) (ha : a * a = 0)
    {M : ModuleCat.{u} R} (π : ModuleCat.of R R ⟶ M)
    (hπ : scalarPeriodicMap a ≫ π = 0) (hsurj : Function.Surjective π.hom)
    (haug : ∀ x : R, π.hom x = 0 → ∃ y : R, a * y = x)
    (hscalar : ∀ x : R, a * x = 0 → ∃ y : R, a * y = x) :
    QuasiIso (scalarPeriodicAugmentation a ha π hπ) := by
  constructor
  intro n
  cases n with
  | zero =>
    apply (ChainComplex.quasiIsoAt_zero_iff_exact_and_epi_augmentation _).mpr
    constructor
    · apply (ShortComplex.moduleCat_exact_iff _).mpr
      intro x hx
      simp only [scalarPeriodicAugmentation_f_zero] at hx
      obtain ⟨y, hy⟩ := haug x hx
      refine ⟨y, ?_⟩
      simpa only [scalarPeriodicComplex_d, scalarPeriodicMap_apply] using hy
    · rw [scalarPeriodicAugmentation_f_zero]
      exact (ModuleCat.epi_iff_surjective π).mpr hsurj
  | succ n =>
    apply (HomologicalComplex.quasiIsoAt_iff_exactAt' _ (n + 1)
      (ChainComplex.exactAt_succ_single_obj M n)).mpr
    apply (HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n
      (by simp only [ChainComplex.prev]; rfl) (ChainComplex.next_nat_succ n)).mpr
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro x hx
    change ((scalarPeriodicComplex a ha).d (n + 1) n).hom x = 0 at hx
    simp only [scalarPeriodicComplex_d, scalarPeriodicMap_apply] at hx
    obtain ⟨y, hy⟩ := hscalar x hx
    refine ⟨y, ?_⟩
    change ((scalarPeriodicComplex a ha).d (n + 2) (n + 1)).hom y = x
    simpa only [scalarPeriodicComplex_d, scalarPeriodicMap_apply] using hy

/-- The actual exact rank-one periodic complex is a projective resolution. -/
def scalarPeriodicResolution (a : R) (ha : a * a = 0)
    {M : ModuleCat.{u} R} (π : ModuleCat.of R R ⟶ M)
    (hπ : scalarPeriodicMap a ≫ π = 0) (hsurj : Function.Surjective π.hom)
    (haug : ∀ x : R, π.hom x = 0 → ∃ y : R, a * y = x)
    (hscalar : ∀ x : R, a * x = 0 → ∃ y : R, a * y = x) : ProjectiveResolution M where
  complex := scalarPeriodicComplex a ha
  π := scalarPeriodicAugmentation a ha π hπ
  projective n := by change Projective (ModuleCat.of R R); infer_instance
  quasiIso := scalarPeriodicAugmentation_quasiIso a ha π hπ hsurj haug hscalar

/-- Tensoring a scalar map with a module annihilated by that scalar is actually zero. -/
theorem scalarPeriodicMap_whiskerRight_zero (a : R) (N : ModuleCat.{u} R)
    (hN : ∀ x : N, a • x = 0) : scalarPeriodicMap a ▷ N = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  intro r x
  change (a * r) ⊗ₜ[R] x = 0
  change (a • r) ⊗ₜ[R] x = 0
  rw [TensorProduct.smul_tmul, hN, TensorProduct.tmul_zero]

/-- All differentials of the actual coefficient periodic complex vanish. -/
theorem scalarPeriodicCoefficient_d_zero (a : R) (ha : a * a = 0)
    (N : ModuleCat.{u} R) (hN : ∀ x : N, a • x = 0) :
    ∀ i j, ((coefficientComplexFamily (ComplexShape.down ℕ)
      (scalarPeriodicComplex a ha)).obj N).d i j = 0 := by
  intro i j
  change (scalarPeriodicComplex a ha).d i j ▷ N = 0
  by_cases h : i = j + 1
  · subst i
    rw [scalarPeriodicComplex_d, scalarPeriodicMap_whiskerRight_zero a N hN]
  · rw [HomologicalComplex.shape _ _ _ (by simpa only [ComplexShape.down_Rel, eq_comm] using h)]
    simp

/-- Native zero-differential homology followed by the tensor unitor computes
the coefficient periodic complex in every degree. -/
def scalarPeriodicCoefficientHomologyIso (a : R) (ha : a * a = 0)
    (N : ModuleCat.{u} R) (hN : ∀ x : N, a • x = 0) (n : ℕ) :
    ((coefficientComplexFamily (ComplexShape.down ℕ)
      (scalarPeriodicComplex a ha)).obj N).homology n ≅ N :=
  HomologicalComplex.zeroDifferentialHomologyIso _ n
    (scalarPeriodicCoefficient_d_zero a ha N hN) ≪≫ λ_ N

/-- The coefficient homology computation retains native homology coordinates and unitor. -/
theorem scalarPeriodicCoefficientHomologyIso_hom (a : R) (ha : a * a = 0)
    (N : ModuleCat.{u} R) (hN : ∀ x : N, a • x = 0) (n : ℕ) :
    (scalarPeriodicCoefficientHomologyIso a ha N hN n).hom =
      (HomologicalComplex.zeroDifferentialHomologyIso _ n
        (scalarPeriodicCoefficient_d_zero a ha N hN)).hom ≫ (λ_ N).hom := rfl

/-- The actual coefficient map survives the periodic homology computation. -/
@[reassoc]
theorem scalarPeriodicCoefficientHomologyIso_naturality (a : R) (ha : a * a = 0)
    {N N' : ModuleCat.{u} R} (hN : ∀ x : N, a • x = 0) (hN' : ∀ x : N', a • x = 0)
    (g : N ⟶ N') (n : ℕ) :
    HomologicalComplex.homologyMap ((coefficientComplexFamily (ComplexShape.down ℕ)
      (scalarPeriodicComplex a ha)).map g) n ≫
        (scalarPeriodicCoefficientHomologyIso a ha N' hN' n).hom =
      (scalarPeriodicCoefficientHomologyIso a ha N hN n).hom ≫ g := by
  rw [scalarPeriodicCoefficientHomologyIso_hom, scalarPeriodicCoefficientHomologyIso_hom,
    ← Category.assoc, HomologicalComplex.zeroDifferentialHomologyIso_naturality,
    Category.assoc]
  change _ ≫ ((ModuleCat.of R R ◁ g) ≫ (λ_ N').hom) = _
  rw [leftUnitor_naturality, ← Category.assoc]

/-- The actual scalar periodic resolution computes every native Tor degree. -/
def scalarPeriodicTorIso (a : R) (ha : a * a = 0)
    {M : ModuleCat.{u} R} (π : ModuleCat.of R R ⟶ M)
    (hπ : scalarPeriodicMap a ≫ π = 0) (hsurj : Function.Surjective π.hom)
    (haug : ∀ x : R, π.hom x = 0 → ∃ y : R, a * y = x)
    (hscalar : ∀ x : R, a * x = 0 → ∃ y : R, a * y = x)
    (N : ModuleCat.{u} R) (hN : ∀ x : N, a • x = 0) (n : ℕ) :
    (((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).obj M).obj N ≅ N :=
  (scalarPeriodicResolution a ha π hπ hsurj haug hscalar).isoLeftDerivedObj
      ((curriedTensor (ModuleCat.{u} R)).flip.obj N) n ≪≫
    scalarPeriodicCoefficientHomologyIso a ha N hN n

/-- Every actual coefficient map survives the scalar-periodic computation of Tor. -/
@[reassoc]
theorem scalarPeriodicTorIso_naturality (a : R) (ha : a * a = 0)
    {M : ModuleCat.{u} R} (π : ModuleCat.of R R ⟶ M)
    (hπ : scalarPeriodicMap a ≫ π = 0) (hsurj : Function.Surjective π.hom)
    (haug : ∀ x : R, π.hom x = 0 → ∃ y : R, a * y = x)
    (hscalar : ∀ x : R, a * x = 0 → ∃ y : R, a * y = x)
    {N N' : ModuleCat.{u} R} (hN : ∀ x : N, a • x = 0) (hN' : ∀ x : N', a • x = 0)
    (g : N ⟶ N') (n : ℕ) :
    (((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).obj M).map g ≫
        (scalarPeriodicTorIso a ha π hπ hsurj haug hscalar N' hN' n).hom =
      (scalarPeriodicTorIso a ha π hπ hsurj haug hscalar N hN n).hom ≫ g := by
  let Q := scalarPeriodicResolution a ha π hπ hsurj haug hscalar
  have h := (projectiveTorNatIso Q n).hom.naturality g
  change _ ≫ ((Q.isoLeftDerivedObj
      ((curriedTensor (ModuleCat.{u} R)).flip.obj N') n).hom ≫ _) =
    ((Q.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).flip.obj N) n).hom ≫ _) ≫ g
  rw [← Category.assoc, h, Category.assoc,
    scalarPeriodicCoefficientHomologyIso_naturality, ← Category.assoc]

/-- Over a scalar-periodic ring, a nonzero module annihilated by the scalar
is nonflat. The native equational criterion detects the relation a*x=0. -/
theorem not_flat_of_scalar_periodic (a : R)
    (hscalar : ∀ x : R, a * x = 0 → ∃ y : R, a * y = x)
    (N : ModuleCat.{u} R) [Nontrivial N] (hN : ∀ x : N, a • x = 0) :
    ¬ Module.Flat R N := by
  intro hflat
  letI := hflat
  obtain ⟨x, hx⟩ := exists_ne (0 : N)
  have hrel : ∑ _i : Fin 1, a • x = 0 := by simpa using hN x
  obtain ⟨k, b, y, hxy, hb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _i : Fin 1 => a) (x := fun _i : Fin 1 => x) hrel
  have hzero : ∀ j, b (0 : Fin 1) j • y j = 0 := by
    intro j
    have hj : a * b (0 : Fin 1) j = 0 := by simpa using hb j
    obtain ⟨r, hr⟩ := hscalar (b (0 : Fin 1) j) hj
    rw [← hr, mul_smul, hN]
  have hxzero := hxy (0 : Fin 1)
  simp only [hzero, Finset.sum_const_zero] at hxzero
  exact hx hxzero

end ModuleCat.DerivedTensor
