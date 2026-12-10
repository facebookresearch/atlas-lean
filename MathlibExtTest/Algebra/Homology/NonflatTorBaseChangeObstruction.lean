/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.TorLocalizationBaseChange

/-!
# Nonflat reduction obstructs the ordinary Tor base-change formula

Reduction `ℤ → ℤ/3` sends the resolved module `ℤ/3` to a free rank-one
module over `ℤ/3`. Its positive native Tor therefore vanishes. In contrast,
scalar extension of the original integral Tor class has an independent
coefficient decoder equal to one. The two ordinary Tor objects cannot be
isomorphic. This construction uses no assumed comparison value and no
flatness premise on either coefficient module.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ModuleCat.UniverseTensor ChangeOfRings TensorProduct

namespace MathlibExtTest.NonflatTorBaseChangeObstruction

open TorBaseChangeCyclicFixture

abbrev S := ZMod 3
def f : ℤ →+* S := Int.castRingHom S
abbrev E := ModuleCat.extendScalars f
abbrev W : ModuleCat.{0} S := ModuleCat.of S S

def originalCoefficient : M ⟶ (ModuleCat.restrictScalars f).obj W :=
  ModuleCat.ofHom
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r m
        change (r : S) * m = f r * m
        rfl }

def multiply : E.obj M ⟶ W :=
  E.map originalCoefficient ≫ (ModuleCat.extendRestrictScalarsAdj f).counit.app W

theorem multiply_one_tmul (m : M) : multiply ((1 : S) ⊗ₜ[ℤ,f] m) = m := by
  change (ModuleCat.extendRestrictScalarsAdj f).counit.app W
    (E.map originalCoefficient ((1 : S) ⊗ₜ[ℤ,f] m)) = m
  rw [ModuleCat.ExtendScalars.map_tmul]
  exact ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul W m

theorem multiply_tmul (s : S) (m : M) : multiply (s ⊗ₜ[ℤ,f] m) = s * m := by
  have h : s ⊗ₜ[ℤ,f] m = s • ((1 : S) ⊗ₜ[ℤ,f] m) := by
    rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
  rw [h, map_smul, multiply_one_tmul]
  rfl

def singleScalar : W ⟶ E.obj M := ModuleCat.ofHom
  { toFun s := s ⊗ₜ[ℤ,f] (1 : S)
    map_add' := fun s t => TensorProduct.add_tmul s t (1 : S)
    map_smul' := by
      intro s t
      change (s * t) ⊗ₜ[ℤ,f] (1 : S) = s • (t ⊗ₜ[ℤ,f] (1 : S))
      exact (ModuleCat.ExtendScalars.smul_tmul s t (1 : S)).symm }

/-- The actual scalar-extended module is free rank one over the residue ring.
The proof uses the original tensor relations and integer representatives. -/
def scalarModuleIso : E.obj M ≅ W where
  hom := multiply
  inv := singleScalar
  hom_inv_id := by
    apply ModuleCat.hom_ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul s m =>
      rw [ModuleCat.comp_apply, multiply_tmul]
      change (s * m) ⊗ₜ[ℤ,f] (1 : S) = s ⊗ₜ[ℤ,f] m
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective m
      rw [mul_comm s (z : S)]
      change ((z : ℤ) • s) ⊗ₜ[ℤ] (1 : S) = s ⊗ₜ[ℤ] (z : S)
      rw [TensorProduct.smul_tmul, ← TensorProduct.tmul_smul]
      simp
    | add x y hx hy => simp [map_add, hx, hy]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    intro s
    change multiply (s ⊗ₜ[ℤ,f] (1 : S)) = s
    rw [multiply_tmul, mul_one]

instance scalarExtended_projective : Projective (E.obj M) :=
  Projective.of_iso scalarModuleIso.symm
    (ModuleCat.projective_of_free (Module.Basis.singleton (Fin 1) S))

abbrev targetTor : ModuleCat.{0} S :=
  ((Tor (ModuleCat.{0} S) 1).obj (E.obj M)).obj (E.obj M)

theorem targetTor_isZero : IsZero targetTor :=
  Functor.isZero_leftDerived_obj_projective_succ
    ((tensoringLeft (ModuleCat.{0} S)).obj (E.obj M)) 0 (E.obj M)

def sourceClass : E.obj T := (1 : S) ⊗ₜ[ℤ,f] torClass
def sourceDecoder : E.obj T ⟶ W := E.map torDecoder ≫ multiply

theorem sourceClass_decode : sourceDecoder sourceClass = 1 := by
  change multiply (E.map torDecoder ((1 : S) ⊗ₜ[ℤ,f] torClass)) = 1
  rw [ModuleCat.ExtendScalars.map_tmul, torClass_decode, multiply_one_tmul]

theorem sourceClass_nonzero : sourceClass ≠ 0 := by
  intro hz
  have h := sourceClass_decode
  rw [hz, map_zero] at h
  exact (by decide : (0 : S) ≠ 1) h

/-- Scalar extension of integral Tor is nonzero, while the ordinary Tor of
the two scalar-extended modules is zero. There is no isomorphism between them. -/
theorem no_ordinary_Tor_baseChange_iso : ¬ Nonempty (E.obj T ≅ targetTor) := by
  rintro ⟨e⟩
  have hzero : IsZero (E.obj T) := targetTor_isZero.of_iso e
  letI : Subsingleton (E.obj T) := ModuleCat.subsingleton_of_isZero hzero
  exact sourceClass_nonzero (Subsingleton.elim sourceClass 0)

/-- The actual residue-ring scalar map is nonflat; the obstruction is earned
from independently computed native Tor objects, not postulated. -/
theorem reduction_not_flat : ¬ f.Flat := by
  intro hf
  letI : Algebra ℤ S := f.toAlgebra
  letI : Module.Flat ℤ S := RingHom.flat_algebraMap_iff.mp hf
  exact no_ordinary_Tor_baseChange_iso
    ⟨ModuleCat.UniverseTensor.flatScalarExtensionTorBaseChangeIso ℤ S M M 1⟩

/-- The coefficient module in the localization client is itself nonflat over
the integers. Flatness belongs to the scalar map, not to this coefficient. -/
theorem coefficient_not_flat : ¬ Module.Flat ℤ (ZMod 3) := by
  intro h
  have hf : (algebraMap ℤ (ZMod 3)).Flat := RingHom.flat_algebraMap_iff.mpr h
  exact reduction_not_flat hf

example : multiply ((1 : S) ⊗ₜ[ℤ,f] (1 : S)) = 1 ∧ Projective (E.obj M) :=
  ⟨multiply_one_tmul 1, inferInstance⟩

example : sourceDecoder sourceClass = 1 ∧ sourceClass ≠ 0 :=
  ⟨sourceClass_decode, sourceClass_nonzero⟩

example : IsZero targetTor ∧ ¬ Nonempty (E.obj T ≅ targetTor) ∧
    ¬ f.Flat ∧ ¬ Module.Flat ℤ (ZMod 3) :=
  ⟨targetTor_isZero, no_ordinary_Tor_baseChange_iso, reduction_not_flat, coefficient_not_flat⟩

end MathlibExtTest.NonflatTorBaseChangeObstruction
