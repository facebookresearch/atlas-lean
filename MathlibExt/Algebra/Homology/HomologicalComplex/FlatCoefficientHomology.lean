/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.FlatCycles
public import MathlibExt.Algebra.Category.ModuleCat.AugmentedFlatComplexTensor
public import MathlibExt.Algebra.Category.ModuleCat.ProjectiveFlatTargetTensor
public import MathlibExt.Algebra.Homology.ShortComplex.LeftHomologyComparison
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Homology of coefficient tensors of pure complexes

Flat terms and flat homology make the cycles and boundary sequences pure.
Their mapped inclusions therefore remain kernels and images under an
arbitrary coefficient tensor. The native short-complex homology comparison
is consequently invertible in every degree. The coefficient module itself
has no flatness hypothesis.

The complex and tensor functor are the existing coefficient constructions.
Kernel preservation is earned from the actual cycle and image maps; finite
colimit preservation is the canonical coefficient-tensor theorem.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex

variable {R : Type u} [CommRing R]
  (K : ChainComplex (ModuleCat.{v} R) ℕ)

/-- An arbitrary coefficient tensor preserves the actual outgoing kernel of a pure complex. -/
theorem outgoingKernel_map_tensor_preserved
    (hX : ∀ n : ℕ, Module.Flat R (K.X n))
    (hH : ∀ n : ℕ, Module.Flat R (K.homology n))
    (M : ModuleCat.{w} R) (n : ℕ) :
    PreservesLimit (parallelPair (K.d n ((ComplexShape.down ℕ).next n)) 0)
      ((ModuleCat.tensorBifunctorAt R).obj M) := by
  let F := (ModuleCat.tensorBifunctorAt R).obj M
  cases n with
  | zero =>
      change PreservesLimit (parallelPair (K.d 0 0) 0) F
      exact preservesKernel_zero' F (K.d 0 0)
        (K.shape 0 0 (by simp [ComplexShape.down_Rel]))
  | succ n =>
      change PreservesLimit (parallelPair (K.d (n + 1) n) 0) F
      let c : KernelFork (K.d (n + 1) n) :=
        KernelFork.ofι (K.iCycles (n + 1)) (K.iCycles_d (n + 1) n)
      let T : ShortComplex (ModuleCat.{max v w} R) :=
        ShortComplex.mk (c.map F).ι (F.map (K.d (n + 1) n)) (c.map F).condition
      letI : Mono T.f := by
        change Mono (F.map (K.iCycles (n + 1)))
        exact iCycles_map_tensor_mono K hX hH M (n + 1)
      have hT : T.Exact := by
        rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T]
        change Function.Exact (F.map (K.iCycles (n + 1))).hom
          (F.map (K.d (n + 1) n)).hom
        have hbefore : Function.Exact (F.map (K.iCycles (n + 1))).hom
            (F.map (Abelian.factorThruImage (K.d (n + 1) n))).hom :=
          (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
            (cyclesImageSequence_map_tensor_shortExact K hX hH M n).exact
        have hι : Function.Injective
            (F.map (Abelian.image.ι (K.d (n + 1) n))).hom :=
          (ModuleCat.mono_iff_injective _).mp (image_ι_map_tensor_mono K hX hH M n)
        have hfactor : F.map (K.d (n + 1) n) =
            F.map (Abelian.factorThruImage (K.d (n + 1) n)) ≫
              F.map (Abelian.image.ι (K.d (n + 1) n)) := by
          rw [← F.map_comp, Abelian.image.fac]
        rw [hfactor]
        change Function.Exact (F.map (K.iCycles (n + 1))).hom
          ((F.map (Abelian.image.ι (K.d (n + 1) n))).hom.comp
            (F.map (Abelian.factorThruImage (K.d (n + 1) n))).hom)
        exact hι.comp_exact_iff_exact.mpr hbefore
      have hlimit : IsLimit (c.map F) := hT.fIsKernel
      exact preservesLimit_of_preserves_limit_cone
        (K.cyclesIsKernel (n + 1) n rfl) ((c.isLimitMapConeEquiv F).symm hlimit)

section ScalarUniverse

variable (Q : ChainComplex (ModuleCat.{max u v} R) ℕ)
  (hX : ∀ n : ℕ, Module.Flat R (Q.X n))
  (hH : ∀ n : ℕ, Module.Flat R (Q.homology n))
  (M : ModuleCat.{w} R)

local notation "F" => ModuleCat.originalCoefficientTensorFunctor.{u, max u v, w} R M
local notation "TQ" => ModuleCat.originalCoefficientTensorComplex R Q M

/-- The earned outgoing-kernel preservation and canonical right exactness preserve left homology. -/
theorem coefficient_leftHomology_preserved (n : ℕ) :
    F.PreservesLeftHomologyOf (Q.sc n) := by
  letI : PreservesFiniteColimits F :=
    ModuleCat.projectiveCoefficientTensor_preservesFiniteColimits.{u, w, v} R M
  letI : PreservesLimit (parallelPair (Q.sc n).g 0) F :=
    outgoingKernel_map_tensor_preserved Q hX hH M n
  exact ⟨fun _ => { g := by infer_instance, f' := by infer_instance }⟩

/-- The native cycle comparison of the actual coefficient tensor is invertible. -/
def flatCoefficientCyclesIso (n : ℕ) : TQ.cycles n ≅ F.obj (Q.cycles n) := by
  letI := coefficient_leftHomology_preserved Q hX hH M n
  exact (Q.sc n).mapCyclesIso F

/-- The native homology comparison is earned from flat terms and flat homology. -/
def flatCoefficientHomologyIso (n : ℕ) : TQ.homology n ≅ F.obj (Q.homology n) := by
  letI := coefficient_leftHomology_preserved Q hX hH M n
  exact (Q.sc n).mapHomologyIso F

/-- The earned comparison retains the native cycle projection under coefficient tensoring. -/
@[reassoc]
theorem flatCoefficientHomologyIso_homologyπ (n : ℕ) :
    TQ.homologyπ n ≫ (flatCoefficientHomologyIso Q hX hH M n).hom =
      (flatCoefficientCyclesIso Q hX hH M n).hom ≫ F.map (Q.homologyπ n) := by
  letI := coefficient_leftHomology_preserved Q hX hH M n
  exact ShortComplex.mapHomologyIso_homologyπ (Q.sc n) F

/-- The inverse cycle comparison identifies coefficient cycles by the actual native inclusion. -/
@[reassoc]
theorem flatCoefficientCyclesIso_inv_iCycles (n : ℕ) :
    (flatCoefficientCyclesIso Q hX hH M n).inv ≫ TQ.iCycles n = F.map (Q.iCycles n) := by
  letI := coefficient_leftHomology_preserved Q hX hH M n
  apply (cancel_epi ((Q.sc n).mapCyclesIso F).hom).mp
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp,
    Category.assoc, ShortComplex.mapCyclesIso_hom_iCycles]

variable {Q} {L : ChainComplex (ModuleCat.{max u v} R) ℕ}

/-- Complex maps commute with the earned native coefficient-homology comparisons. -/
@[reassoc]
theorem flatCoefficientHomologyIso_naturality
    (hL : ∀ n : ℕ, Module.Flat R (L.X n))
    (hHL : ∀ n : ℕ, Module.Flat R (L.homology n))
    (f : Q ⟶ L) (n : ℕ) :
    homologyMap ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map f) n ≫
        (flatCoefficientHomologyIso L hL hHL M n).hom =
      (flatCoefficientHomologyIso Q hX hH M n).hom ≫ F.map (homologyMap f n) := by
  letI := coefficient_leftHomology_preserved Q hX hH M n
  letI := coefficient_leftHomology_preserved L hL hHL M n
  exact ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℕ) n).map f) F

end ScalarUniverse

end HomologicalComplex
