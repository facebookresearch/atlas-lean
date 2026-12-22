/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# The actual nonflat tensor functor with coefficients ℤ/6

The native tensor-left functor is right exact by its adjunction. Its
value on ℤ is ℤ/6 through the native right unitor. Multiplication by six
is injective on ℤ, but its tensor is zero on this nonzero module. This
proves nonflatness using the native tensor-injectivity criterion.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace ModuleCat.IntegralSixTensor

local notation "MC" => ModuleCat.{0} ℤ

def integers : MC := ModuleCat.of ℤ ℤ
def residues : MC := ModuleCat.of ℤ (ZMod 6)

/-- The original multiplication-by-six map over ℤ. -/
def multiplySix : integers ⟶ integers := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ 6)

theorem multiplySix_injective : Function.Injective multiplySix := by
  intro x y h
  change x * 6 = y * 6 at h
  nlinarith

instance multiplySix_mono : Mono multiplySix :=
  (ModuleCat.mono_iff_injective _).mpr multiplySix_injective

/-- The existing native tensor functor, with its existing adjunction and additive structure. -/
def functor : MC ⥤ MC := tensorLeft residues

instance functor_additive : functor.Additive := inferInstanceAs (tensorLeft residues).Additive
instance functor_rightExact : PreservesFiniteColimits functor :=
  inferInstanceAs (PreservesFiniteColimits (tensorLeft residues))

/-- The native unitor computes the value on the integer module. -/
def integerValueIso : functor.obj integers ≅ residues := ρ_ residues

theorem integerValueIso_tmul (x : ZMod 6) (z : ℤ) :
    integerValueIso.hom (x ⊗ₜ[ℤ] z) = z • x := ModuleCat.rightUnitor_hom_apply x z

def generator : functor.obj integers := integerValueIso.inv (1 : ZMod 6)

theorem generator_coordinate : integerValueIso.hom generator = (1 : ZMod 6) :=
  congrArg (fun f : residues ⟶ residues => f (1 : ZMod 6)) integerValueIso.inv_hom_id

theorem generator_ne_zero : generator ≠ 0 := by
  intro h
  have hv := congrArg (fun x : functor.obj integers => integerValueIso.hom x) h
  rw [generator_coordinate, map_zero] at hv
  norm_num at hv

/-- Tensoring the original map really annihilates it, by balanced tensor coordinates. -/
theorem tensor_multiplySix_zero : functor.map multiplySix = 0 := by
  ext x z
  change x ⊗ₜ[ℤ] (z * 6 : ℤ) = 0
  have hx : (6 : ℤ) • x = 0 := by
    simp [zsmul_eq_mul]
  rw [show z * 6 = (6 : ℤ) • z by simp [smul_eq_mul, mul_comm],
    TensorProduct.tmul_smul, hx, TensorProduct.zero_tmul]

/-- The failure of injectivity is witnessed by the actual nonzero unitor class. -/
theorem tensor_multiplySix_not_mono : ¬ Mono (functor.map multiplySix) := by
  intro h
  have hinj := (ModuleCat.mono_iff_injective _).mp h
  apply generator_ne_zero
  apply hinj
  rw [tensor_multiplySix_zero]
  rfl

/-- Nonflatness is earned from this native tensor-injectivity failure. -/
theorem residues_not_flat : ¬ Module.Flat ℤ (ZMod 6) := by
  intro h
  letI := h
  apply tensor_multiplySix_not_mono
  apply (ModuleCat.mono_iff_injective _).mpr
  exact Module.Flat.lTensor_preserves_injective_linearMap
    (M := ZMod 6) multiplySix.hom multiplySix_injective

end ModuleCat.IntegralSixTensor
