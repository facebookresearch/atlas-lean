/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.FlatScalarExtensionTorCoherence
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Module.Opposite
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Tensor coordinates and Tor coherence for a nonflat integral module

For R = ℤᵐᵒᵖ, the two diagonal extensions R → R × R → (R × R) × (R × R) are free.
The coefficient module ZMod 6ᵐᵒᵖ is nonflat. A tensor with scalar coefficient two has detector
value two, so scalar tensor base change sends an explicitly formed nonzero point to the ordered
tensor (two ⊗ one) ⊗ (one ⊗ one). The coefficient map two is nonzero.

The chosen projective resolution is used in the actual augmentation square for that map.
Identity, composite and coefficient-natural Tor comparisons are consumed at their stated
common-universe scope, with no supplied comparison certificate or inverse-selected point.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite
open scoped TensorProduct ModuleCat.UniverseTensor ChangeOfRings

namespace MathlibExtTest.FlatTorBaseChangeCoherence

private abbrev R := ℤᵐᵒᵖ
private abbrev S := R × R
private abbrev T := S × S
private abbrev A := (ZMod 6)ᵐᵒᵖ
private abbrev f : R →+* S := (RingHom.id R).prod (RingHom.id R)
private abbrev g : S →+* T := (RingHom.id S).prod (RingHom.id S)
private instance : Algebra R S := f.toAlgebra
private instance : Module R S := Algebra.toModule
private instance : Module.Free R S :=
  Module.Free.of_basis ((Module.Basis.singleton Unit R).prod (Module.Basis.singleton Unit R))
private instance : Module.Flat R S := inferInstance
private instance : Algebra S T := g.toAlgebra
private instance : Module S T := Algebra.toModule
private instance : Module.Free S T :=
  Module.Free.of_basis ((Module.Basis.singleton Unit S).prod (Module.Basis.singleton Unit S))
private instance : Module.Flat S T := inferInstance
private instance : Algebra R A := (Int.castRingHom (ZMod 6)).op.toAlgebra
private instance : Module R A := Algebra.toModule
private abbrev C := ModuleCat.{0} R
private abbrev M : C := ModuleCat.of R A
local instance : Module R M := M.isModule

private theorem hf : f.Flat := by
  change (algebraMap R S).Flat
  rw [RingHom.flat_algebraMap_iff]
  infer_instance

private theorem hg : g.Flat := by
  change (algebraMap S T).Flat
  rw [RingHom.flat_algebraMap_iff]
  infer_instance

private abbrev oneM : M := op (1 : ZMod 6)
private abbrev two : R := op (2 : ℤ)
private abbrev coefficient : M ⟶ M := two • (𝟙 M)
private abbrev F : C ⥤ ModuleCat.{0} S := ModuleCat.extendScalars f
private abbrev χ := ModuleCat.UniverseTensor.scalarExtensionTensorIso.{0,0,0} R S f M M
private abbrev point : F.obj (MonoidalCategory.tensorObj M M) :=
  f two ⊗ₜ[R,f] (oneM ⊗ₜ[R] oneM)
private abbrev ordered : MonoidalCategory.tensorObj (F.obj M) (F.obj M) :=
  (f two ⊗ₜ[R,f] oneM) ⊗ₜ[S] ((1 : S) ⊗ₜ[R,f] oneM)

private def product : TensorProduct R (M : Type) (M : Type) →ₗ[R] A :=
  LinearMap.mul' R A
private def detector : TensorProduct R S (TensorProduct R (M : Type) (M : Type)) →ₗ[R] A :=
  TensorProduct.lift
    (((LinearMap.lsmul R A).compl₂ product).comp (LinearMap.fst R R R))

private lemma detector_value : (detector point).unop = (2 : ZMod 6) := by
  change (((Int.castRingHom (ZMod 6)).op two) * (oneM * oneM)).unop = 2
  decide

private lemma point_ne_zero : point ≠ 0 := by
  intro h
  have hraw : (point : TensorProduct R S (TensorProduct R (M : Type) (M : Type))) = 0 := h
  have hz : (detector point).unop = 0 := by
    calc
      _ = (detector (0 : TensorProduct R S
          (TensorProduct R (M : Type) (M : Type)))).unop :=
        congrArg (fun p : TensorProduct R S (TensorProduct R (M : Type) (M : Type)) =>
          (detector p).unop) hraw
      _ = 0 := congrArg MulOpposite.unop detector.map_zero
  exact (by decide : (2 : ZMod 6) ≠ 0) (detector_value.symm.trans hz)

private lemma tensor_coordinate : χ.hom.hom point = ordered := by
  exact ModuleCat.UniverseTensor.scalarExtensionTensorIso_hom_tmul
    R S f M M (f two) oneM oneM

example : Module.Flat R S := inferInstance
example : Module.Flat S T := inferInstance

example : ¬ Module.Flat R M := by
  intro h
  letI : Module R M := M.isModule
  letI : Module.Flat R M := h
  have hr : IsRegular (op (6 : ℤ) : R) := IsRegular.of_ne_zero (by decide)
  have hz : (op (6 : ℤ) : R) • oneM = 0 := by decide
  have hm : oneM = 0 := Module.Flat.isSMulRegular_of_isRegular (M := M) hr
    (hz.trans (smul_zero (op (6 : ℤ))).symm)
  exact (by decide : oneM ≠ 0) hm

example : coefficient ≠ 0 := by
  intro h
  have hz := congrArg (fun p : M ⟶ M => (p.hom oneM).unop) h
  exact (by decide : (2 : ZMod 6) ≠ 0) hz

example : χ.hom.hom point = ordered := tensor_coordinate

example : ordered ≠ 0 := by
  intro h
  apply point_ne_zero
  exact χ.toLinearEquiv.injective (tensor_coordinate.trans (h.trans χ.hom.hom.map_zero.symm))

example : (detector point).unop = (2 : ZMod 6) := detector_value

example :
    (F.map (coefficient ⊗ₘ 𝟙 M)) ≫
        (ModuleCat.UniverseTensor.scalarExtensionTensorIso R S f M M).hom =
      (ModuleCat.UniverseTensor.scalarExtensionTensorIso R S f M M).hom ≫
        (F.map coefficient ⊗ₘ F.map (𝟙 M)) :=
  ModuleCat.UniverseTensor.scalarExtensionTensorIso_hom_naturality R S f coefficient (𝟙 M)

example :
    ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (ProjectiveResolution.lift coefficient (projectiveResolution M) (projectiveResolution M))) ≫
        (ModuleCat.UniverseTensor.flatScalarExtensionProjectiveResolution R S
          (projectiveResolution M)).π =
      (ModuleCat.UniverseTensor.flatScalarExtensionProjectiveResolution R S
        (projectiveResolution M)).π ≫ (ChainComplex.single₀ (ModuleCat.{0} S)).map
          (F.map coefficient) :=
  ModuleCat.UniverseTensor.flatScalarExtensionProjectiveResolution_map_lift_comp_π
    R S coefficient (projectiveResolution M) (projectiveResolution M)

private instance : Algebra R T := (g.comp f).toAlgebra
private instance : Module R T := Algebra.toModule
private instance : Module.Flat R T :=
  RingHom.flat_algebraMap_iff.mp (hf.comp hg)

private abbrev G := ModuleCat.extendScalars g
private abbrev H := ModuleCat.extendScalars (g.comp f)

example (q : ℕ) :
    (ModuleCat.extendScalarsComp f g).hom.app (((Tor C q).obj M).obj M) ≫
      G.map (ModuleCat.UniverseTensor.flatScalarExtensionTorBaseChangeIso R S M M q).hom ≫
        (ModuleCat.UniverseTensor.flatScalarExtensionTorBaseChangeIso
          S T (F.obj M) (F.obj M) q).hom =
      (ModuleCat.UniverseTensor.flatScalarExtensionTorBaseChangeIso R T M M q).hom ≫
        ((Tor (ModuleCat.{0} T) q).obj (H.obj M)).map
          ((ModuleCat.extendScalarsComp f g).hom.app M) ≫
        ((Tor (ModuleCat.{0} T) q).map
          ((ModuleCat.extendScalarsComp f g).hom.app M)).app (G.obj (F.obj M)) :=
  ModuleCat.UniverseTensor.flatScalarExtensionTorBaseChangeIso_hom_trans R S T f g hf hg M M q

example (q : ℕ) :
    letI : Algebra R R := (RingHom.id R).toAlgebra
    letI : Module.Flat R R := RingHom.flat_algebraMap_iff.mp (RingHom.Flat.id R)
    let E := ModuleCat.extendScalars (RingHom.id R)
    (ModuleCat.UniverseTensor.flatScalarExtensionTorBaseChangeIso R R M M q).hom ≫
      ((Tor C q).obj (E.obj M)).map ((ModuleCat.extendScalarsId R).hom.app M) ≫
        ((Tor C q).map ((ModuleCat.extendScalarsId R).hom.app M)).app M =
      (ModuleCat.extendScalarsId R).hom.app (((Tor C q).obj M).obj M) :=
  ModuleCat.UniverseTensor.flatScalarExtensionTorBaseChangeIso_hom_id R M M q

end MathlibExtTest.FlatTorBaseChangeCoherence
