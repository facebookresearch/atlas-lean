/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.FlatCoefficientNaturality
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# Native scalar-extension homology of pure nonnegative complexes

An arbitrary commutative ring homomorphism extends the actual complex.
Flat terms and flat native homology earn its native S-linear homology
comparison. Exact scalar restriction reflects the required kernels,
and the already proved arbitrary-coefficient comparison preserves them.
No flatness of S over R is needed.

The original scalar universes and the complex carrier universe remain
independent. Projective original terms give projective extended terms
through the native extension-restriction adjunction. The actual
comparison then transfers flatness to the extended native homology.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ModuleCat.ChangeOfRings

universe u v w

namespace ModuleCat.ScalarBaseChange

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
local notation "MR" => ModuleCat.{max u v w} R
local notation "MS" => ModuleCat.{max u v w} S

/-- The actual target ring, viewed as a coefficient module over the source ring. -/
abbrev coefficient (f : R →+* S) : ModuleCat.{v} R :=
  (ModuleCat.restrictScalars f).obj (ModuleCat.of S S)

/-- Native scalar extension is additive by its existing left adjoint. -/
instance extension_additive (f : R →+* S) :
    (ModuleCat.extendScalars.{u, v, max u v w} f).Additive :=
  preservesFiniteColimits_le_additiveFunctor _ _ _ (by infer_instance)

/-- Restricted native extension is the existing coefficient tensor, with identity coordinates. -/
def restrictedExtensionIso (f : R →+* S) :
    ModuleCat.originalCoefficientTensorFunctor.{u, max u v w, v} R (coefficient f) ≅
      (ModuleCat.extendScalars.{u, v, max u v w} f) ⋙
        ModuleCat.restrictScalars.{max u v w} f := by
  letI : Algebra R S := f.toAlgebra
  refine NatIso.ofComponents (fun M => LinearEquiv.toModuleIso ?_) ?_
  · refine
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := ?_ }
    intro r x
    induction x using TensorProduct.inductionOn with
    | zero => simp only [smul_zero]
    | tmul s m =>
        change r • (s ⊗ₜ[R] m) = f r • (s ⊗ₜ[R] m)
        simp only [TensorProduct.smul_tmul', ModuleCat.ExtendScalars.smul_tmul,
          ModuleCat.restrictScalars.smul_def, smul_eq_mul]
    | add x y hx hy => simp only [smul_add, hx, hy]
  · intro M N g
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro s m
    rfl

/-- The source coefficient tensor and restricted extension have the same pure tensors. -/
@[simp] theorem restrictedExtensionIso_hom_tmul (f : R →+* S) (M : MR) (s : S) (m : M) :
    ((restrictedExtensionIso f).hom.app M).hom (s ⊗ₜ[R,f] m) = s ⊗ₜ[R,f] m := rfl

/-- The inverse scalar view also retains every actual pure tensor. -/
@[simp] theorem restrictedExtensionIso_inv_tmul (f : R →+* S) (M : MR) (s : S) (m : M) :
    ((restrictedExtensionIso f).inv.app M).hom (s ⊗ₜ[R,f] m) = s ⊗ₜ[R,f] m := rfl

/-- Exact scalar restriction reflects kernels through its native isomorphism reflection. -/
theorem restriction_reflectsKernels (f : R →+* S) :
    ReflectsLimitsOfShape WalkingParallelPair
      (ModuleCat.restrictScalars.{max u v w} f) :=
  reflectsLimitsOfShape_of_reflectsIsomorphisms

/-- The native adjunction and exact restriction earn projective preservation. -/
theorem extension_preservesProjective (f : R →+* S) :
    (ModuleCat.extendScalars.{u, v, max u v w} f).PreservesProjectiveObjects := by
  let adj : ModuleCat.extendScalars.{u, v, max u v w} f ⊣
      ModuleCat.restrictScalars.{max u v w} f := ModuleCat.extendRestrictScalarsAdj f
  exact Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms adj

end ModuleCat.ScalarBaseChange

namespace HomologicalComplex.ScalarBaseChange

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
local notation "MR" => ModuleCat.{max u v w} R
local notation "MS" => ModuleCat.{max u v w} S
local notation "ChR" => ChainComplex MR ℕ
local notation "ChS" => ChainComplex MS ℕ

/-- The actual native additive scalar extension of a nonnegative complex. -/
abbrev extension (f : R →+* S) : ChR ⥤ ChS :=
  (ModuleCat.extendScalars f).mapHomologicalComplex (.down ℕ)

/-- Exact restriction of the actual target complex. -/
abbrev restriction (f : R →+* S) : ChS ⥤ ChR :=
  (ModuleCat.restrictScalars f).mapHomologicalComplex (.down ℕ)

variable (f : R →+* S) (K : ChR)
  (hX : ∀ n : ℕ, Module.Flat R (K.X n))
  (hH : ∀ n : ℕ, Module.Flat R (K.homology n))

/-- Arbitrary scalar extension preserves the actual outgoing kernel of a pure complex. -/
theorem extension_preservesOutgoingKernel (n : ℕ) :
    PreservesLimit (parallelPair (K.d n ((ComplexShape.down ℕ).next n)) 0)
      (ModuleCat.extendScalars f) := by
  let M := ModuleCat.ScalarBaseChange.coefficient f
  let E := ModuleCat.extendScalars.{u, v, max u v w} f
  let G := ModuleCat.restrictScalars.{max u v w} f
  letI : PreservesLimit (parallelPair (K.d n ((ComplexShape.down ℕ).next n)) 0)
      (ModuleCat.originalCoefficientTensorFunctor R M) :=
    outgoingKernel_map_tensor_preserved K hX hH M n
  letI : PreservesLimit (parallelPair (K.d n ((ComplexShape.down ℕ).next n)) 0) (E ⋙ G) :=
    preservesLimit_of_natIso _ (ModuleCat.ScalarBaseChange.restrictedExtensionIso f)
  letI : ReflectsLimitsOfShape WalkingParallelPair G :=
    ModuleCat.ScalarBaseChange.restriction_reflectsKernels f
  exact preservesLimit_of_reflects_of_preserves E G

/-- The original pure-complex hypotheses earn native S-linear left homology preservation. -/
theorem extension_preservesLeftHomology (n : ℕ) :
    (ModuleCat.extendScalars f).PreservesLeftHomologyOf (K.sc n) := by
  letI : PreservesLimit (parallelPair (K.sc n).g 0) (ModuleCat.extendScalars f) :=
    extension_preservesOutgoingKernel f K hX hH n
  exact ⟨fun _ => { g := by infer_instance, f' := by infer_instance }⟩

/-- The actual extended cycles identify by the native S-linear kernel comparison. -/
def scalarExtensionCyclesIso (n : ℕ) :
    ((extension f).obj K).cycles n ≅ (ModuleCat.extendScalars f).obj (K.cycles n) := by
  letI := extension_preservesLeftHomology f K hX hH n
  exact (K.sc n).mapCyclesIso (ModuleCat.extendScalars f)

/-- The actual scalar-extension homology comparison is S-linear and earned. -/
def scalarExtensionHomologyIso (n : ℕ) :
    ((extension f).obj K).homology n ≅ (ModuleCat.extendScalars f).obj (K.homology n) := by
  letI := extension_preservesLeftHomology f K hX hH n
  exact (K.sc n).mapHomologyIso (ModuleCat.extendScalars f)

/-- Native cycle projection commutes with the actual scalar-extension comparison. -/
@[reassoc]
theorem scalarExtensionHomologyIso_homologyπ (n : ℕ) :
    ((extension f).obj K).homologyπ n ≫ (scalarExtensionHomologyIso f K hX hH n).hom =
      (scalarExtensionCyclesIso f K hX hH n).hom ≫
        (ModuleCat.extendScalars f).map (K.homologyπ n) := by
  letI := extension_preservesLeftHomology f K hX hH n
  exact ShortComplex.mapHomologyIso_homologyπ (K.sc n) (ModuleCat.extendScalars f)

/-- The native extended-cycle inclusion uses the actual extended original inclusion. -/
@[reassoc]
theorem scalarExtensionCyclesIso_inv_iCycles (n : ℕ) :
    (scalarExtensionCyclesIso f K hX hH n).inv ≫ ((extension f).obj K).iCycles n =
      (ModuleCat.extendScalars f).map (K.iCycles n) := by
  letI := extension_preservesLeftHomology f K hX hH n
  apply (cancel_epi ((K.sc n).mapCyclesIso (ModuleCat.extendScalars f)).hom).mp
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.assoc,
    ShortComplex.mapCyclesIso_hom_iCycles]

/-- Flat original homology gives flat actual extended homology over the target ring. -/
theorem scalarExtension_homology_flat (n : ℕ) :
    Module.Flat S (((extension f).obj K).homology n) := by
  letI : Algebra R S := f.toAlgebra
  letI : Module.Flat R (K.homology n) := hH n
  letI : Module.Flat S ((ModuleCat.extendScalars f).obj (K.homology n)) := by
    change Module.Flat S (S ⊗[R] K.homology n)
    infer_instance
  exact Module.Flat.of_linearEquiv (scalarExtensionHomologyIso f K hX hH n).toLinearEquiv

/-- The actual projective term hypothesis is retained by native scalar extension. -/
theorem scalarExtension_terms_projective
    (hP : ∀ n : ℕ, Projective (K.X n)) (n : ℕ) :
    Projective (((extension f).obj K).X n) := by
  letI := ModuleCat.ScalarBaseChange.extension_preservesProjective f
  letI := hP n
  change Projective ((ModuleCat.extendScalars f).obj (K.X n))
  infer_instance

variable {K} {L : ChR}
  (hLX : ∀ n : ℕ, Module.Flat R (L.X n))
  (hLH : ∀ n : ℕ, Module.Flat R (L.homology n))

/-- Actual chain maps commute with the earned S-linear homology comparison. -/
@[reassoc]
theorem scalarExtensionHomologyIso_naturality (g : K ⟶ L) (n : ℕ) :
    homologyMap ((extension f).map g) n ≫ (scalarExtensionHomologyIso f L hLX hLH n).hom =
      (scalarExtensionHomologyIso f K hX hH n).hom ≫
        (ModuleCat.extendScalars f).map (homologyMap g n) := by
  letI := extension_preservesLeftHomology f K hX hH n
  letI := extension_preservesLeftHomology f L hLX hLH n
  exact ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor MR (.down ℕ) n).map g) (ModuleCat.extendScalars f)

/-- The inverse S-linear comparison satisfies the same actual chain-map square. -/
@[reassoc]
theorem scalarExtensionHomologyIso_inv_naturality (g : K ⟶ L) (n : ℕ) :
    (ModuleCat.extendScalars f).map (homologyMap g n) ≫
        (scalarExtensionHomologyIso f L hLX hLH n).inv =
      (scalarExtensionHomologyIso f K hX hH n).inv ≫ homologyMap ((extension f).map g) n := by
  letI := extension_preservesLeftHomology f K hX hH n
  letI := extension_preservesLeftHomology f L hLX hLH n
  exact ShortComplex.mapHomologyIso_inv_naturality
    ((shortComplexFunctor MR (.down ℕ) n).map g) (ModuleCat.extendScalars f)

end HomologicalComplex.ScalarBaseChange
