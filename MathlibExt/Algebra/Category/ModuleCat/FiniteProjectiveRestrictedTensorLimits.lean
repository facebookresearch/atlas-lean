/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.TensorRestriction.RingHom
public import MathlibExt.LinearAlgebra.TensorProduct.PiFiniteFactor
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Limit preservation for finite-projective restricted tensor coefficients

For a ring map R→S, the existing restricted-coefficient tensor functor
M⊗_R− takes R-modules to S-modules. Finite projectivity of M restricted to
R earns its arbitrary-product comparison through the existing piRightFiniteFactor.
Restriction reflects invertibility of the actual S-linear comparison.
Flatness over R then supplies exactness and equalizers. Flatness over S
is not required; the ring and module carrier universes are independent.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe uR uS t v w

namespace ModuleCat.FiniteProjectiveRestrictedTensorLimits

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
  (f : R →+* S) (M : ModuleCat.{t} S)

/-- The actual restricted coefficient module, with its action fixed by f. -/
abbrev restricted : ModuleCat.{t} R := (ModuleCat.restrictScalars.{t} f).obj M

variable [Module.Finite R (restricted f M)] [Module.Projective R (restricted f M)]
  {ι : Type w} (X : ι → ModuleCat.{max w v} R)

local notation "Φ" => (ModuleCat.TensorRestriction.functorForMap f M :
  ModuleCat.{max w v} R ⥤ ModuleCat.{max t w v} S)

/-- The native coefficient functor applied to every concrete product
projection gives the actual S-linear product comparison. -/
def concreteComparison :
    Φ.obj (ModuleCat.of R (∀ i, X i)) ⟶ ModuleCat.of S (∀ i, Φ.obj (X i)) :=
  ModuleCat.ofHom (LinearMap.pi (fun i =>
    (Φ.map (ModuleCat.ofHom (LinearMap.proj i : (∀ j, X j) →ₗ[R] X i))).hom))

/-- Every pure tensor keeps its actual closing coordinate. -/
@[simp]
theorem concreteComparison_tmul (m : M) (x : ∀ i, X i) (i : ι) :
    letI : Module R M := Module.compHom M f
    concreteComparison f M X (m ⊗ₜ[R] x) i = m ⊗ₜ[R] x i := by
  letI : Module R M := Module.compHom M f
  rfl

/-- The S-linear comparison has exactly the canonical underlying product
map for the restricted coefficient. No new tensor inverse is constructed. -/
theorem concreteComparison_bijective : Function.Bijective (concreteComparison f M X) := by
  have h : (concreteComparison f M X :
      Φ.obj (ModuleCat.of R (∀ i, X i)) → (∀ i, Φ.obj (X i))) =
      TensorProduct.piRightHom R R (restricted f M) (fun i => (X i).carrier) := by
    funext z
    induction z using TensorProduct.inductionOn with
    | zero => simp
    | tmul m x => funext i; rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [h]
  exact (TensorProduct.piRightFiniteFactor R (fun i => (X i).carrier) (restricted f M)).bijective

private theorem isIso_of_restriction {A B : ModuleCat.{max t w v} S} (g : A ⟶ B)
    [IsIso ((ModuleCat.restrictScalars.{max t w v} f).map g)] : IsIso g := by
  have hi : Function.Injective g :=
    (ModuleCat.mono_iff_injective ((ModuleCat.restrictScalars f).map g)).mp inferInstance
  have hs : Function.Surjective g :=
    (ModuleCat.epi_iff_surjective ((ModuleCat.restrictScalars f).map g)).mp inferInstance
  letI : Mono g := (ModuleCat.mono_iff_injective g).mpr hi
  letI : Epi g := (ModuleCat.epi_iff_surjective g).mpr hs
  exact isIso_of_mono_of_epi g

/-- Restriction reflects the invertibility earned by the canonical
finite-projective R-coefficient comparison, retaining the S-action. -/
instance concreteComparison_isIso : IsIso (concreteComparison f M X) := by
  let q := (ModuleCat.restrictScalars.{max t w v} f).map (concreteComparison f M X)
  have h := concreteComparison_bijective f M X
  letI : Mono q := (ModuleCat.mono_iff_injective q).mpr h.injective
  letI : Epi q := (ModuleCat.epi_iff_surjective q).mpr h.surjective
  letI : IsIso q := isIso_of_mono_of_epi q
  exact isIso_of_restriction f (concreteComparison f M X)

/-- The categorical product comparison uses the native concrete-product
charts and the original S-linear coefficient comparison. -/
def productIso : Φ.obj (∏ᶜ X) ≅ ∏ᶜ (fun i => Φ.obj (X i)) :=
  Φ.mapIso (ModuleCat.piIsoPi X) ≪≫ asIso (concreteComparison f M X) ≪≫
    (ModuleCat.piIsoPi (fun i => Φ.obj (X i))).symm

/-- The earned isomorphism has the canonical categorical comparison as
its forward map, preserving every original product projection. -/
theorem productIso_hom : (productIso f M X).hom = piComparison Φ X := by
  apply Pi.hom_ext
  intro i
  rw [piComparison_π]
  simp only [productIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    asIso_hom, Category.assoc, ModuleCat.piIsoPi_inv_kernel_ι]
  have h : concreteComparison f M X ≫ ModuleCat.ofHom (LinearMap.proj i) =
      Φ.map (ModuleCat.ofHom (LinearMap.proj i : (∀ j, X j) →ₗ[R] X i)) := by
    apply ModuleCat.hom_ext
    ext z
    rfl
  rw [h, ← Φ.map_comp, ModuleCat.piIsoPi_hom_ker_subtype]

/-- Finite projectivity of the restricted coefficient earns preservation
of the actual arbitrary product. -/
instance productComparison_isIso : IsIso (piComparison Φ X) := by
  rw [← productIso_hom f M X]
  infer_instance

instance preservesProduct : PreservesLimit (Discrete.functor X) Φ :=
  PreservesProduct.of_iso_comparison Φ X

/-- The result covers every diagram on the discrete index category. -/
instance preservesProducts : PreservesLimitsOfShape (Discrete ι) Φ where
  preservesLimit {K} := by
    letI : PreservesLimit (Discrete.functor (fun i => K.obj (Discrete.mk i))) Φ :=
      preservesProduct f M (fun i => K.obj (Discrete.mk i))
    exact preservesLimit_of_iso_diagram Φ (Discrete.natIsoFunctor (F := K)).symm

/-- Exactness uses flatness of the restricted R-coefficient and the
existing restricted tensor action. No flatness over S is imposed. -/
instance preservesHomology : Φ.PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro Q hQ
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hQ ⊢
  exact Module.Flat.lTensor_exact (restricted f M) hQ

instance preservesFiniteLimits : PreservesFiniteLimits Φ :=
  Functor.preservesFiniteLimits_of_preservesHomology Φ

instance preservesFiniteColimits : PreservesFiniteColimits Φ :=
  Functor.preservesFiniteColimits_of_preservesHomology Φ

/-- The canonical arbitrary products and exact equalizers earn all
limits of the stated indexing size. -/
instance preservesLimits : PreservesLimitsOfSize.{w, w} Φ :=
  preservesLimits_of_preservesEqualizers_and_products Φ

end ModuleCat.FiniteProjectiveRestrictedTensorLimits
