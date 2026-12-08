/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import MathlibExt.Algebra.Category.FGProjectiveCat.Inclusion
public import MathlibExt.Algebra.Homology.FiniteResolution
public import MathlibExt.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.RingTheory.LocalRing.Module

/-!
# Minimal finite free resolutions over local rings

A finite module over a local ring has a finite free cover whose kernel
is contained in the maximal-ideal multiple of the source. If the scalar
ring is small in the module universe, the free source lies in that universe.

Over a Noetherian local ring, a finite module of finite projective dimension
therefore admits a finite minimal resolution by finitely generated projective
modules. Every term is finite free. If the supplied bound is the exact
projective dimension, the terminal term is nonzero.

## Main declarations

* `Module.exists_minimal_finite_presentation`
* `Module.finiteResolutionOfHasProjectiveDimensionLE`
* `CategoryTheory.Abelian.FiniteResolution.IsMinimal`
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open Function
open IsLocalRing
open CategoryTheory Limits
open scoped TensorProduct

universe u w

namespace Module

/-- A finite module over a local ring admits a finite free cover that is
minimal modulo the maximal ideal. -/
theorem exists_minimal_finite_presentation
    (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type w) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Small.{w} R] :
    ∃ (P : Type w) (_ : AddCommGroup P) (_ : Module R P)
      (_ : Module.Free R P) (_ : Module.Finite R P)
      (f : P →ₗ[R] M),
      Surjective f ∧
        LinearMap.ker f ≤
          IsLocalRing.maximalIdeal R • (⊤ : Submodule R P) := by
  let k := IsLocalRing.ResidueField R
  let _ : Module.Finite k (k ⊗[R] M) :=
    Module.Finite.base_change R k M
  let n := Module.finrank k (k ⊗[R] M)
  let b : Module.Basis (Fin n) k (k ⊗[R] M) :=
    Module.finBasis k (k ⊗[R] M)
  have hmk :
      Surjective (TensorProduct.mk R k M 1) :=
    TensorProduct.mk_surjective R M k Ideal.Quotient.mk_surjective
  choose v hv using fun i ↦ hmk (b i)
  let P := Fin n →₀ Shrink.{w} R
  let e : P ≃ₗ[R] (Fin n →₀ R) :=
    Finsupp.mapRange.linearEquiv (Shrink.linearEquiv.{w} R R)
  let f : P →ₗ[R] M :=
    (Finsupp.linearCombination R v).comp e.toLinearMap
  have hvspan : Submodule.span R (Set.range v) = ⊤ :=
    IsLocalRing.span_eq_top_of_tmul_eq_basis (R := R) v b hv
  have hlin :
      Surjective (Finsupp.linearCombination R v) := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    exact hvspan
  have hf : Surjective f :=
    hlin.comp e.surjective
  have hPfin : Module.finrank k (k ⊗[R] P) = n := calc
    Module.finrank k (k ⊗[R] P) =
        Module.finrank k (k ⊗[R] (Fin n →₀ R)) :=
      (e.baseChange R k P (Fin n →₀ R)).finrank_eq
    _ = Module.finrank k (Fin n →₀ k) :=
      (TensorProduct.finsuppScalarRight R k k (Fin n)).finrank_eq
    _ = n := by simp
  have hfin :
      Module.finrank k (k ⊗[R] P) =
        Module.finrank k (k ⊗[R] M) := by
    simpa [n] using hPfin
  have hfbc :
      Function.Injective (f.baseChange k) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr
      (LinearMap.baseChange_surjective k hf)
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
    f, hf, ?_⟩
  exact
    (LinearMap.ker_le_ideal_smul_top_iff_baseChange_quotient_injective
      (IsLocalRing.maximalIdeal R) f hf).mpr hfbc

end Module

namespace CategoryTheory.Abelian.FiniteResolution

open IsLocalRing

/-- A finite resolution over a local ring is minimal when every mapped
differential lands in the maximal-ideal multiple of its target. -/
def IsMinimal
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {M : FGModuleCat.{w} R}
    (Q : FiniteResolution (FGProjectiveCat.inclusion R) M) : Prop :=
  ∀ q : ℕ,
    LinearMap.range (Q.mappedComplex.d (q + 1) q).hom.hom ≤
      maximalIdeal R •
        (⊤ : Submodule R (Q.mappedComplex.X q : Type w))

namespace IsMinimal

variable {R : Type u} [CommRing R] [IsLocalRing R]
  [IsNoetherianRing R]
variable {M : FGModuleCat.{w} R}
variable {Q : FiniteResolution (FGProjectiveCat.inclusion R) M}

/-- Modulo the maximal-ideal multiple of the target, every differential of a
minimal resolution is zero. -/
theorem maximalIdealQuotient_comp_d
    (hQ : Q.IsMinimal) (q : ℕ) :
    (maximalIdeal R •
        (⊤ : Submodule R (Q.mappedComplex.X q : Type w))).mkQ.comp
      (Q.mappedComplex.d (q + 1) q).hom.hom = 0 := by
  rw [← LinearMap.range_le_ker_iff, Submodule.ker_mkQ]
  exact hQ q

/-- After residue-field base change, every differential of a minimal
resolution is zero. -/
theorem residueField_baseChange_d_eq_zero
    (hQ : Q.IsMinimal) (q : ℕ) :
    ((Q.mappedComplex.d (q + 1) q).hom.hom.baseChange
      (ResidueField R)) = 0 := by
  apply LinearMap.ext
  intro z
  change ((Q.mappedComplex.d (q + 1) q).hom.hom.baseChange
    (ResidueField R)) z = 0
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
      simp only [LinearMap.baseChange_tmul]
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hrone :
          r • (1 : ResidueField R) =
            Ideal.Quotient.mk (maximalIdeal R) r := by
        simpa using
          (Submodule.Quotient.mk_smul (maximalIdeal R) r (1 : R)).symm
      rw [← hrone, TensorProduct.smul_tmul]
      change (TensorProduct.mk R (ResidueField R)
        (Q.mappedComplex.X q : Type w) 1)
          (r • (Q.mappedComplex.d (q + 1) q).hom.hom x) = 0
      apply LinearMap.mem_ker.mp
      change r • (Q.mappedComplex.d (q + 1) q).hom.hom x ∈
        LinearMap.ker (TensorProduct.mk R
          (R ⧸ maximalIdeal R) (Q.mappedComplex.X q : Type w) 1)
      rw [LinearMap.ker_tensorProductMk]
      exact (maximalIdeal R •
        (⊤ : Submodule R (Q.mappedComplex.X q : Type w))).smul_mem r
          (hQ q ((Q.mappedComplex.d (q + 1) q).hom.hom.mem_range_self x))
  | add x y hx hy => simp only [map_add, hx, hy, zero_add]

end IsMinimal

/-- A degree-zero finite resolution is minimal. -/
private theorem single_isMinimal
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (P₀ : FGProjectiveCat.{w} R) :
    (FiniteResolution.single (FGProjectiveCat.inclusion R) P₀).IsMinimal := by
  intro q
  let Q := FiniteResolution.single (FGProjectiveCat.inclusion R) P₀
  have hbot : (⊥ : Submodule R (Q.mappedComplex.X q : Type w)) ≤
      maximalIdeal R • (⊤ : Submodule R (Q.mappedComplex.X q : Type w)) := bot_le
  simpa [Q, FiniteResolution.single] using hbot

/-- Every source term of an `FGProjectiveCat` finite resolution is finite
free over a local ring. -/
theorem term_free
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {M : FGModuleCat.{w} R}
    (Q : FiniteResolution (FGProjectiveCat.inclusion R) M)
    (q : ℕ) : Module.Free R (Q.complex.X q : Type w) :=
  Module.free_of_flat_of_isLocalRing

/-- The augment-based short-exact constructor preserves minimality when the
new first syzygy already lies in the maximal-ideal multiple. -/
private theorem ofShortExact_isMinimal
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {K Y : FGModuleCat.{w} R}
    (P₀ : FGProjectiveCat.{w} R)
    (f : K ⟶ (FGProjectiveCat.inclusion R).obj P₀)
    (g : (FGProjectiveCat.inclusion R).obj P₀ ⟶ Y)
    (hzero : f ≫ g = 0)
    (hS : (ShortComplex.mk f g hzero).ShortExact)
    (Q : FiniteResolution (FGProjectiveCat.inclusion R) K)
    (hQ : Q.IsMinimal)
    (hf : LinearMap.range f.hom.hom ≤
      maximalIdeal R •
        (⊤ : Submodule R
          ((FGProjectiveCat.inclusion R).obj P₀ : Type w))) :
    (FiniteResolution.ofShortExact P₀ f g hzero hS Q).IsMinimal := by
  intro q
  cases q with
  | zero =>
      let U := forget₂ (FGModuleCat.{w} R) (ModuleCat.{w} R)
      let _ : Epi Q.augmentation₀ := Q.augmentation_f_zero_epi
      have hEpi : Epi (U.map Q.augmentation₀) := by infer_instance
      have hsurj : Surjective Q.augmentation₀.hom.hom := by
        exact (ModuleCat.epi_iff_surjective (U.map Q.augmentation₀)).mp
          hEpi
      have hrange :
          LinearMap.range
              (f.hom.hom.comp Q.augmentation₀.hom.hom) =
            LinearMap.range f.hom.hom := by
        apply LinearMap.range_comp_of_range_eq_top
        exact LinearMap.range_eq_top.mpr hsurj
      rw [ofShortExact_mappedComplex_d_one_zero,
        FGModuleCat.hom_hom_comp, hrange]
      exact hf
  | succ q =>
      have htail := hQ q
      rw [ofShortExact_mappedComplex_d_succ_succ]
      exact htail

end CategoryTheory.Abelian.FiniteResolution

namespace Module

open CategoryTheory
open CategoryTheory.Abelian

namespace MinimalFreeResolution.Internal

/-!
A minimal finite projective cover has kernel in the maximal-ideal multiple
of its source. Such covers provide successive syzygies in the construction
of a minimal finite resolution with a given projective-dimension bound.
-/

/-- A finite projective cover with kernel in the maximal-ideal multiple of its source. -/
private structure CoverData
    (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type w) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Small.{w} R] where
  P₀ : FGProjectiveCat.{w} R
  p : (P₀ : Type w) →ₗ[R] M
  surjective : Surjective p
  ker_le : LinearMap.ker p ≤
    _root_.IsLocalRing.maximalIdeal R •
      (⊤ : Submodule R (P₀ : Type w))

/-- A finite module over a local ring has a minimal finite projective cover
when the scalar ring is small in its module universe. -/
private theorem coverData_nonempty
    (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type w) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Small.{w} R] :
    Nonempty (CoverData R M) := by
  obtain ⟨P, _, _, _, _, p, hp, hker⟩ :=
    Module.exists_minimal_finite_presentation R M
  let _ : Module.Projective R P := Module.Projective.of_free
  exact ⟨{
    P₀ := FGProjectiveCat.of (R := R) P
    p := p
    surjective := hp
    ker_le := hker }⟩

/-- A chosen minimal finite projective cover. -/
private noncomputable def coverData
    (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type w) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Small.{w} R] :
    CoverData R M :=
  Classical.choice (coverData_nonempty R M)

end MinimalFreeResolution.Internal

/-- A finite module of projective dimension at most `n` over a Noetherian
local ring has a finite resolution by finitely generated projectives. -/
@[no_expose]
noncomputable def finiteResolutionOfHasProjectiveDimensionLE
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type w) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Small.{w} R]
    (n : ℕ)
    (hM : HasProjectiveDimensionLE (ModuleCat.of R M) n) :
    FiniteResolution (FGProjectiveCat.inclusion R)
      (FGModuleCat.of R M) := by
  induction n generalizing M with
  | zero =>
      have hproj : CategoryTheory.Projective (ModuleCat.of R M) :=
        (projective_iff_hasProjectiveDimensionLE_zero _).mpr hM
      let _ : Module.Projective R M :=
        (IsProjective.iff_projective M).mpr hproj
      let _ : Module.Free R M :=
        Module.free_of_flat_of_isLocalRing
      exact FiniteResolution.single (FGProjectiveCat.inclusion R)
        (FGProjectiveCat.of (R := R) M)
  | succ n ih =>
      let C := MinimalFreeResolution.Internal.coverData R M
      let P₀ := C.P₀
      let p := C.p
      have hp : Surjective p := C.surjective
      let K := LinearMap.ker p
      let _ : Module.Finite R K := inferInstance
      let Smod : ShortComplex (ModuleCat.{w} R) := p.shortComplexKer
      have hSmod : Smod.ShortExact :=
        LinearMap.shortExact_shortComplexKer hp
      have hPproj : CategoryTheory.Projective Smod.X₂ := by
        change CategoryTheory.Projective
          (ModuleCat.of R (P₀ : Type w))
        let _ : Module.Projective R (P₀ : Type w) := P₀.property.2
        exact ModuleCat.projective_of_categoryTheory_projective
          (ModuleCat.of R (P₀ : Type w))
      have hKpd' : HasProjectiveDimensionLT Smod.X₁ (n + 1) :=
        (hSmod.hasProjectiveDimensionLT_X₃_iff n hPproj).mp hM
      have hKpd : HasProjectiveDimensionLE (ModuleCat.of R K) n := by
        simpa [K, Smod] using hKpd'
      let QK := ih K hKpd
      let f : FGModuleCat.of R K ⟶
          (FGProjectiveCat.inclusion R).obj P₀ :=
        FGModuleCat.ofHom (LinearMap.ker p).subtype
      let g : (FGProjectiveCat.inclusion R).obj P₀ ⟶
          FGModuleCat.of R M :=
        FGModuleCat.ofHom p
      have hzero : f ≫ g = 0 := by
        apply FGModuleCat.hom_ext
        change p.comp (LinearMap.ker p).subtype = 0
        exact p.exact_subtype_ker_map.linearMap_comp_eq_zero
      have hS : (ShortComplex.mk f g hzero).ShortExact := by
        let U := forget₂ (FGModuleCat.{w} R) (ModuleCat.{w} R)
        apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful U
        change p.shortComplexKer.ShortExact
        exact LinearMap.shortExact_shortComplexKer hp
      exact FiniteResolution.ofShortExact P₀ f g hzero hS QK

/-- The recursively constructed finite resolution is minimal. -/
theorem finiteResolutionOfHasProjectiveDimensionLE_isMinimal
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type w) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Small.{w} R]
    (n : ℕ)
    (hM : HasProjectiveDimensionLE (ModuleCat.of R M) n) :
    (finiteResolutionOfHasProjectiveDimensionLE R M n hM).IsMinimal := by
  induction n generalizing M with
  | zero =>
      have hproj : CategoryTheory.Projective (ModuleCat.of R M) :=
        (projective_iff_hasProjectiveDimensionLE_zero _).mpr hM
      let _ : Module.Projective R M :=
        (IsProjective.iff_projective M).mpr hproj
      let _ : Module.Free R M :=
        Module.free_of_flat_of_isLocalRing
      change (FiniteResolution.single (FGProjectiveCat.inclusion R)
        (FGProjectiveCat.of (R := R) M)).IsMinimal
      exact FiniteResolution.single_isMinimal _
  | succ n ih =>
      let C := MinimalFreeResolution.Internal.coverData R M
      let P₀ := C.P₀
      let p := C.p
      have hp : Surjective p := C.surjective
      let K := LinearMap.ker p
      let _ : Module.Finite R K := inferInstance
      let Smod : ShortComplex (ModuleCat.{w} R) := p.shortComplexKer
      have hSmod : Smod.ShortExact :=
        LinearMap.shortExact_shortComplexKer hp
      have hPproj : CategoryTheory.Projective Smod.X₂ := by
        change CategoryTheory.Projective
          (ModuleCat.of R (P₀ : Type w))
        let _ : Module.Projective R (P₀ : Type w) := P₀.property.2
        exact ModuleCat.projective_of_categoryTheory_projective
          (ModuleCat.of R (P₀ : Type w))
      have hKpd' : HasProjectiveDimensionLT Smod.X₁ (n + 1) :=
        (hSmod.hasProjectiveDimensionLT_X₃_iff n hPproj).mp hM
      have hKpd : HasProjectiveDimensionLE (ModuleCat.of R K) n := by
        simpa [K, Smod] using hKpd'
      let QK := finiteResolutionOfHasProjectiveDimensionLE R K n hKpd
      let f : FGModuleCat.of R K ⟶
          (FGProjectiveCat.inclusion R).obj P₀ :=
        FGModuleCat.ofHom (LinearMap.ker p).subtype
      let g : (FGProjectiveCat.inclusion R).obj P₀ ⟶
          FGModuleCat.of R M :=
        FGModuleCat.ofHom p
      have hzero : f ≫ g = 0 := by
        apply FGModuleCat.hom_ext
        change p.comp (LinearMap.ker p).subtype = 0
        exact p.exact_subtype_ker_map.linearMap_comp_eq_zero
      have hS : (ShortComplex.mk f g hzero).ShortExact := by
        let U := forget₂ (FGModuleCat.{w} R) (ModuleCat.{w} R)
        apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful U
        change p.shortComplexKer.ShortExact
        exact LinearMap.shortExact_shortComplexKer hp
      unfold finiteResolutionOfHasProjectiveDimensionLE
      dsimp only [Nat.recAux]
      apply FiniteResolution.ofShortExact_isMinimal
      · apply ih
      · change LinearMap.range (LinearMap.ker p).subtype ≤
          _root_.IsLocalRing.maximalIdeal R •
            (⊤ : Submodule R (P₀ : Type w))
        rw [Submodule.range_subtype]
        exact C.ker_le

/-- The finite resolution has bound equal to the given projective-dimension bound. -/
theorem finiteResolutionOfHasProjectiveDimensionLE_bound
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type w) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Small.{w} R]
    (n : ℕ)
    (hM : HasProjectiveDimensionLE (ModuleCat.of R M) n) :
    (finiteResolutionOfHasProjectiveDimensionLE R M n hM).bound = n := by
  induction n generalizing M with
  | zero =>
      have hproj : CategoryTheory.Projective (ModuleCat.of R M) :=
        (projective_iff_hasProjectiveDimensionLE_zero _).mpr hM
      let _ : Module.Projective R M :=
        (IsProjective.iff_projective M).mpr hproj
      let _ : Module.Free R M :=
        Module.free_of_flat_of_isLocalRing
      rfl
  | succ n ih =>
      let C := MinimalFreeResolution.Internal.coverData R M
      let P₀ := C.P₀
      let p := C.p
      have hp : Surjective p := C.surjective
      let K := LinearMap.ker p
      let _ : Module.Finite R K := inferInstance
      let Smod : ShortComplex (ModuleCat.{w} R) := p.shortComplexKer
      have hSmod : Smod.ShortExact :=
        LinearMap.shortExact_shortComplexKer hp
      have hPproj : CategoryTheory.Projective Smod.X₂ := by
        change CategoryTheory.Projective
          (ModuleCat.of R (P₀ : Type w))
        let _ : Module.Projective R (P₀ : Type w) := P₀.property.2
        exact ModuleCat.projective_of_categoryTheory_projective
          (ModuleCat.of R (P₀ : Type w))
      have hKpd' : HasProjectiveDimensionLT Smod.X₁ (n + 1) :=
        (hSmod.hasProjectiveDimensionLT_X₃_iff n hPproj).mp hM
      have hKpd : HasProjectiveDimensionLE (ModuleCat.of R K) n := by
        simpa [K, Smod] using hKpd'
      let QK := finiteResolutionOfHasProjectiveDimensionLE R K n hKpd
      unfold finiteResolutionOfHasProjectiveDimensionLE
      dsimp only [Nat.recAux]
      rw [FiniteResolution.ofShortExact_bound]
      congr 1
      apply ih

/-- At exact projective dimension, the recursively constructed terminal term
is not a zero object. -/
theorem finiteResolutionOfHasProjectiveDimensionLE_terminal_nonzero
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type w) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Small.{w} R]
    (n : ℕ)
    (hM : HasProjectiveDimensionLE (ModuleCat.of R M) n)
    (hEq : projectiveDimension (ModuleCat.of R M) = n) :
    ¬ IsZero
      ((finiteResolutionOfHasProjectiveDimensionLE R M n hM).mappedComplex.X n) := by
  induction n generalizing M with
  | zero =>
      have hproj : CategoryTheory.Projective (ModuleCat.of R M) :=
        (projective_iff_hasProjectiveDimensionLE_zero _).mpr hM
      let _ : Module.Projective R M :=
        (IsProjective.iff_projective M).mpr hproj
      let _ : Module.Free R M :=
        Module.free_of_flat_of_isLocalRing
      change ¬ IsZero (FGModuleCat.of R M)
      intro hzero
      let U := forget₂ (FGModuleCat.{w} R) (ModuleCat.{w} R)
      have hzero' : IsZero (ModuleCat.of R M) := U.map_isZero hzero
      exact ((projectiveDimension_eq_zero_iff (ModuleCat.of R M)).mp hEq).2 hzero'
  | succ n ih =>
      let C := MinimalFreeResolution.Internal.coverData R M
      let P₀ := C.P₀
      let p := C.p
      have hp : Surjective p := C.surjective
      let K := LinearMap.ker p
      let _ : Module.Finite R K := inferInstance
      let Smod : ShortComplex (ModuleCat.{w} R) := p.shortComplexKer
      have hSmod : Smod.ShortExact :=
        LinearMap.shortExact_shortComplexKer hp
      have hPproj : CategoryTheory.Projective Smod.X₂ := by
        change CategoryTheory.Projective
          (ModuleCat.of R (P₀ : Type w))
        let _ : Module.Projective R (P₀ : Type w) := P₀.property.2
        exact ModuleCat.projective_of_categoryTheory_projective
          (ModuleCat.of R (P₀ : Type w))
      have hKpd' : HasProjectiveDimensionLT Smod.X₁ (n + 1) :=
        (hSmod.hasProjectiveDimensionLT_X₃_iff n hPproj).mp hM
      have hKpd : HasProjectiveDimensionLE (ModuleCat.of R K) n := by
        simpa [K, Smod] using hKpd'
      have hMnotproj : ¬ CategoryTheory.Projective Smod.X₃ := by
        intro hproj
        let _ : CategoryTheory.Projective Smod.X₃ := hproj
        have hle := CategoryTheory.Projective.projectiveDimension_le_zero Smod.X₃
        change projectiveDimension (ModuleCat.of R M) ≤ 0 at hle
        rw [hEq] at hle
        simp at hle
      have hshift : projectiveDimension Smod.X₃ =
          projectiveDimension Smod.X₁ + 1 :=
        hSmod.projectiveDimension_X₃_eq_succ_of_not_projective
          hPproj hMnotproj
      have hKeq' : projectiveDimension Smod.X₁ = n := by
        apply ENat.WithBot.add_one_cancel.mp
        calc
          projectiveDimension Smod.X₁ + 1 =
              projectiveDimension Smod.X₃ := hshift.symm
          _ = ((n + 1 : ℕ) : WithBot ℕ∞) := by simpa [Smod] using hEq
          _ = (n : WithBot ℕ∞) + 1 := by norm_num
      have hKeq : projectiveDimension (ModuleCat.of R K) = n := by
        simpa [K, Smod] using hKeq'
      unfold finiteResolutionOfHasProjectiveDimensionLE
      dsimp only [Nat.recAux]
      change ¬ IsZero ((FGProjectiveCat.inclusion R).obj
        ((FiniteResolution.ofShortExact _ _ _ _ _ _).complex.X (n + 1)))
      rw [FiniteResolution.ofShortExact_complex_X_succ]
      apply ih
      simpa using hKeq

end Module
