/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public
import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveResolution
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# A projective nonfree Lie module and its actual enveloping resolution

The ring Z×Z acts on Z through its first projection. The inclusion z↦(z,0)
and first projection split this module off the regular module, so it is
projective. The nonzero idempotent (0,1) annihilates it, which excludes
freeness because a nonzero free module has faithful scalar action.

The associated abelian Lie algebra therefore has the canonical projective
enveloping CE resolution without a freeness assumption. Evaluation of the
enveloping generator detects its nonzero degree-one boundary.
-/

noncomputable section
open CategoryTheory ChevalleyEilenberg
open scoped TensorProduct

namespace MathlibExtTest.ProjectiveEnvelopingResolution

private abbrev R := ℤ × ℤ
private instance : Algebra R ℤ := (RingHom.fst ℤ ℤ).toAlgebra
private instance : LieRing ℤ := LieRing.ofAssociativeRing
private instance : LieAlgebra R ℤ := LieAlgebra.ofAssociativeAlgebra

private def inclusion : ℤ →ₗ[R] R where
  toFun z := (z, 0)
  map_add' _ _ := rfl
  map_smul' r z := by
    change (r.1 * z, 0) = (r.1 * z, r.2 * 0)
    simp

private def projection : R →ₗ[R] ℤ where
  toFun r := r.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma split : projection.comp inclusion = LinearMap.id := by
  ext z
  rfl

private instance : Module.Projective R ℤ :=
  Module.Projective.of_split inclusion projection split

private lemma notFree : ¬ Module.Free R ℤ := by
  intro h
  letI : Module.Free R ℤ := h
  have h0 : ((0, 1) : R) = 0 := eq_of_smul_eq_smul (α := ℤ) (fun z => by
    change (0 : ℤ) * z = 0 * z
    rfl)
  exact (by decide : (1 : ℤ) ≠ 0) (congrArg Prod.snd h0)

private abbrev U := UniversalEnvelopingAlgebra R ℤ
private abbrev K := envelopingComplex R ℤ
private abbrev Q := envelopingProjectiveResolutionOfProjective R ℤ
private def eval : U →ₐ[R] ℤ :=
  UniversalEnvelopingAlgebra.lift R (LieHom.id : ℤ →ₗ⁅R⁆ ℤ)

private def zeroWord : ⋀[R]^0 ℤ := exteriorPower.ιMulti R 0 Fin.elim0
private def generator : K.X 1 :=
  exteriorPower.ιMulti R 1 (fun _ => (1 : ℤ)) ⊗ₜ[R] (1 : U)
private def readZero (z : K.X 0) : ℤ := eval (envelopingZeroEquiv R ℤ z)

private lemma boundaryValue : readZero ((K.d 1 0).hom generator) = 1 := by
  have hb : (K.d 1 0).hom generator =
      zeroWord ⊗ₜ[R] ((1 : U) * UniversalEnvelopingAlgebra.ι R (1 : ℤ)) :=
    envelopingComplex_d_one R ℤ 1 (1 : U)
  rw [hb]
  unfold readZero
  rw [envelopingZeroEquiv_tmul]
  have hz : exteriorPower.zeroEquiv R ℤ zeroWord = 1 := by simp [zeroWord]
  change eval ((exteriorPower.zeroEquiv R ℤ zeroWord) •
    ((1 : U) * UniversalEnvelopingAlgebra.ι R (1 : ℤ))) = 1
  rw [hz, one_smul, one_mul]
  exact UniversalEnvelopingAlgebra.lift_ι_apply R (LieHom.id : ℤ →ₗ⁅R⁆ ℤ) 1

private lemma generator_nonzero : generator ≠ 0 := by
  intro h
  have hc := congrArg (fun z : K.X 1 => readZero ((K.d 1 0).hom z)) h
  have hzero : readZero ((K.d 1 0).hom (0 : K.X 1)) = 0 := by
    rw [LinearMap.map_zero]
    unfold readZero
    rw [map_zero, map_zero]
  exact (by decide : (1 : ℤ) ≠ 0) (boundaryValue.symm.trans (hc.trans hzero))

example : ((0, 1) : R) ≠ 0 ∧ ∀ z : ℤ, ((0, 1) : R) • z = 0 := by
  constructor
  · exact (by decide : ((0, 1) : R) ≠ 0)
  · intro z
    change (0 : ℤ) * z = 0
    exact zero_mul z

example : Module.Projective R ℤ ∧ ¬ Module.Free R ℤ := ⟨inferInstance, notFree⟩
example : readZero ((K.d 1 0).hom generator) = 1 := boundaryValue
example : Module.Projective U (K.X 1) ∧ ∃ z : K.X 1, z ≠ 0 :=
  ⟨inferInstance, ⟨generator, generator_nonzero⟩⟩
example : Q.complex = envelopingComplex R ℤ := rfl
example : Q.π = envelopingAugmentation R ℤ := rfl

end MathlibExtTest.ProjectiveEnvelopingResolution
