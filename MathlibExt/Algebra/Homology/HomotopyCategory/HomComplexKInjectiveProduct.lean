/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexProduct
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Abelian.Injective.Ext

/-!
# Products through a K-injective intermediate resolution

Precomposition by a quasi-isomorphism is a bijection on native Hom-complex cohomology
classes when the target complex is K-injective. The proof uses the target's native
right-orthogonality and locality in the homotopy category. It does not shrink morphisms
between resolution complexes.

Its inverse gives a unique lifted class, followed by an independently chosen cocycle
representative. For actual injective resolutions of `Y` and `Z`, lift a class from
`Y[0]` to the resolution of `Z` along the augmentation of the resolution of `Y`, then
compose with the first class using the independently descended quotient product.
All raw quotient degrees are integers.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace CochainComplex.HomComplex.CohomologyClass

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {K K' K'' K''' L L' : CochainComplex C ℤ}

/-- In an abelian category, precomposition by a quasi-isomorphism is bijective on native
cohomology classes with a K-injective target. Locality is earned in the homotopy category;
no smallness assumption on intermediate resolution morphisms is used. -/
theorem precomp_bijective_of_quasiIso (η : K' ⟶ K) [QuasiIso η]
    [L.IsKInjective] (n : ℤ) :
    Function.Bijective (precomp (K := L) (n := n) η) := by
  let q := HomotopyCategory.quotient C (.up ℤ)
  have hlocal : (HomotopyCategory.subcategoryAcyclic C).trW.isLocal
      (q.obj (L⟦n⟧)) := by
    rw [ObjectProperty.isLocal_trW]
    exact CochainComplex.IsKInjective.rightOrthogonal (L⟦n⟧)
  have hη : (HomotopyCategory.subcategoryAcyclic C).trW (q.map η) := by
    rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic C,
      HomotopyCategory.quotient_map_mem_quasiIso_iff,
      HomologicalComplex.mem_quasiIso_iff]
    infer_instance
  let eSource := homAddEquiv (K := K) (L := L) (n := n)
  let eTarget := homAddEquiv (K := K') (L := L) (n := n)
  change Function.Bijective (fun σ : CohomologyClass K L n =>
    eTarget.symm (q.map η ≫ eSource σ))
  exact eTarget.symm.bijective.comp ((hlocal (q.map η) hη).comp eSource.bijective)

/-- The additive equivalence on native cohomology classes induced by a quasi-isomorphism
in the source and a K-injective target. It is constructed from the actual precomposition map. -/
def precompAddEquivOfQuasiIso (η : K' ⟶ K) [QuasiIso η]
    [L.IsKInjective] (n : ℤ) :
    CohomologyClass K L n ≃+ CohomologyClass K' L n :=
  AddEquiv.ofBijective (precomp η) (precomp_bijective_of_quasiIso η n)

/-- The equivalence's forward map is the existing native-quotient precomposition action. -/
@[simp]
theorem precompAddEquivOfQuasiIso_apply (η : K' ⟶ K) [QuasiIso η]
    [L.IsKInjective] (n : ℤ) (σ : CohomologyClass K L n) :
    precompAddEquivOfQuasiIso η n σ = precomp η σ := rfl

/-- Lift a native cohomology class along a quasi-isomorphism into a K-injective target.
The lifted class is the inverse of the earned precomposition equivalence. -/
def liftClassOfQuasiIso (η : K' ⟶ K) [QuasiIso η] [L.IsKInjective]
    {n : ℤ} (τ : CohomologyClass K' L n) : CohomologyClass K L n :=
  (precompAddEquivOfQuasiIso η n).symm τ

/-- The lifted class precomposes to the originally given class. -/
@[simp]
theorem precomp_liftClassOfQuasiIso (η : K' ⟶ K) [QuasiIso η] [L.IsKInjective]
    {n : ℤ} (τ : CohomologyClass K' L n) :
    precomp η (liftClassOfQuasiIso η τ) = τ :=
  (precompAddEquivOfQuasiIso η n).apply_symm_apply τ

/-- Lifting a precomposed class gives the original class. -/
@[simp]
theorem liftClassOfQuasiIso_precomp (η : K' ⟶ K) [QuasiIso η] [L.IsKInjective]
    {n : ℤ} (σ : CohomologyClass K L n) :
    liftClassOfQuasiIso η (precomp η σ) = σ :=
  (precompAddEquivOfQuasiIso η n).symm_apply_apply σ

/-- A lifted class is uniquely determined by its precomposition along the given
quasi-isomorphism. Equality of actual quotient classes suffices. -/
theorem liftClassOfQuasiIso_unique (η : K' ⟶ K) [QuasiIso η] [L.IsKInjective]
    {n : ℤ} (τ : CohomologyClass K' L n) (σ : CohomologyClass K L n)
    (hσ : precomp η σ = τ) : σ = liftClassOfQuasiIso η τ := by
  apply (precomp_bijective_of_quasiIso η n).injective
  simpa only [precomp_liftClassOfQuasiIso] using hσ

/-- Choose a native cocycle representative only after the lifted quotient class has
been constructed. No component value or representative of a desired output is assumed. -/
def liftCocycleOfQuasiIso (η : K' ⟶ K) [QuasiIso η] [L.IsKInjective]
    {n : ℤ} (τ : CohomologyClass K' L n) : Cocycle K L n :=
  (mk_surjective (liftClassOfQuasiIso η τ)).choose

/-- The chosen native cocycle represents the earned lifted class. -/
@[simp]
theorem mk_liftCocycleOfQuasiIso (η : K' ⟶ K) [QuasiIso η] [L.IsKInjective]
    {n : ℤ} (τ : CohomologyClass K' L n) :
    mk (liftCocycleOfQuasiIso η τ) = liftClassOfQuasiIso η τ :=
  (mk_surjective (liftClassOfQuasiIso η τ)).choose_spec

/-- The chosen cocycle precomposes to a representative of the original class. -/
@[simp]
theorem mk_precomp_liftCocycleOfQuasiIso (η : K' ⟶ K) [QuasiIso η] [L.IsKInjective]
    {n : ℤ} (τ : CohomologyClass K' L n) :
    mk ((liftCocycleOfQuasiIso η τ).precomp η) = τ := by
  rw [← precomp_mk, mk_liftCocycleOfQuasiIso, precomp_liftClassOfQuasiIso]

/-- Actual target maps commute with the uniquely earned lift when both targets are
K-injective. The equality follows from the existing pre/postcomposition interchange. -/
theorem liftClassOfQuasiIso_postcomp (η : K' ⟶ K) [QuasiIso η]
    [L.IsKInjective] [L'.IsKInjective] (ψ : L ⟶ L')
    {n : ℤ} (τ : CohomologyClass K' L n) :
    liftClassOfQuasiIso η (postcomp ψ τ) = postcomp ψ (liftClassOfQuasiIso η τ) := by
  apply (precomp_bijective_of_quasiIso (L := L') η n).injective
  rw [precomp_liftClassOfQuasiIso]
  have h := congrArg (fun f => f (liftClassOfQuasiIso η τ))
    (precomp_postcomp η ψ)
  simpa only [AddMonoidHom.comp_apply, precomp_liftClassOfQuasiIso] using h.symm

/-- For a commuting square of actual source maps with quasi-isomorphic vertical maps,
the uniquely earned lifted classes are compatible with its horizontal maps. -/
theorem liftClassOfQuasiIso_comm_square
    (η : K' ⟶ K) [QuasiIso η] (η' : K''' ⟶ K'') [QuasiIso η']
    (f : K' ⟶ K''') (g : K ⟶ K'') (h : η ≫ g = f ≫ η')
    [L.IsKInjective] {n : ℤ} (τ : CohomologyClass K''' L n) :
    liftClassOfQuasiIso η (precomp f τ) = precomp g (liftClassOfQuasiIso η' τ) := by
  apply (precomp_bijective_of_quasiIso η n).injective
  rw [precomp_liftClassOfQuasiIso]
  let σ := liftClassOfQuasiIso η' τ
  calc
    precomp f τ = precomp f (precomp η' σ) := by
      rw [precomp_liftClassOfQuasiIso]
    _ = precomp (f ≫ η') σ := by
      exact (congrArg (fun p => p σ) (precomp_comp f η')).symm
    _ = precomp (η ≫ g) σ := by rw [h]
    _ = precomp η (precomp g σ) :=
      congrArg (fun p => p σ) (precomp_comp η g)

end CochainComplex.HomComplex.CohomologyClass

namespace CategoryTheory.InjectiveResolution

open CochainComplex HomComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y Z : C}

/-- Compose actual classes computed using injective resolutions. The second class is
first lifted along the actual augmentation of the intermediate injective resolution,
with K-injectivity earned from the supplied target resolution. The product was already
descended independently on native quotient classes. -/
def cohomologyClassProduct (IY : InjectiveResolution Y) (IZ : InjectiveResolution Z)
    {a b c : ℤ}
    (σ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a)
    (τ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b)
    (h : a + b = c) :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) IZ.cochainComplex c :=
  σ.comp (CohomologyClass.liftClassOfQuasiIso IY.ι' τ) h

/-- The computed injective-resolution product is represented by the first cocycle
composed with the independently chosen cocycle of the earned lifted second class. -/
theorem cohomologyClassProduct_mk (IY : InjectiveResolution Y) (IZ : InjectiveResolution Z)
    {a b c : ℤ}
    (x : Cocycle ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a)
    (τ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b)
    (h : a + b = c) :
    cohomologyClassProduct IY IZ (CohomologyClass.mk x) τ h =
      CohomologyClass.mk (x.comp (CohomologyClass.liftCocycleOfQuasiIso IY.ι' τ) h) := by
  rw [cohomologyClassProduct, ← CohomologyClass.mk_liftCocycleOfQuasiIso,
    CohomologyClass.comp_mk]

/-- The computed product is additive in the first raw class. -/
theorem cohomologyClassProduct_add_left (IY : InjectiveResolution Y)
    (IZ : InjectiveResolution Z) {a b c : ℤ}
    (σ σ' : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a)
    (τ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b)
    (h : a + b = c) :
    cohomologyClassProduct IY IZ (σ + σ') τ h =
      cohomologyClassProduct IY IZ σ τ h + cohomologyClassProduct IY IZ σ' τ h :=
  CohomologyClass.add_comp σ σ' _ h

/-- The computed product is additive in the second raw class. The inverse lift is
additive because it is the inverse of the earned additive precomposition equivalence. -/
theorem cohomologyClassProduct_add_right (IY : InjectiveResolution Y)
    (IZ : InjectiveResolution Z) {a b c : ℤ}
    (σ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a)
    (τ τ' : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b)
    (h : a + b = c) :
    cohomologyClassProduct IY IZ σ (τ + τ') h =
      cohomologyClassProduct IY IZ σ τ h + cohomologyClassProduct IY IZ σ τ' h := by
  change σ.comp ((CohomologyClass.precompAddEquivOfQuasiIso IY.ι' b).symm (τ + τ')) h = _
  rw [map_add]
  exact CohomologyClass.comp_add σ _ _ h

end CategoryTheory.InjectiveResolution
