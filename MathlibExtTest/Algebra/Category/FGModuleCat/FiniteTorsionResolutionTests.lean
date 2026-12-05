/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua, Codex -/
module

import MathlibExt.Algebra.Category.FGModuleCat.ProjectiveResolution
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
meta import Mathlib.Tactic.NormNum

/-!
# Finite resolving terms for a lifted torsion module

The integer module `ULift (ZMod 6)` is nonzero and is killed by six. It receives a
finite free cover, and its chosen projective resolution has finitely generated terms
in every degree. The augmentation genuinely reaches the nonzero class of one.
The scalar ring is in universe zero and the coefficient carrier is in universe one.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.FiniteTorsionResolution

private abbrev M : ModuleCat.{1} ℤ := ModuleCat.of ℤ (ULift.{1} (ZMod 6))
private abbrev N : FGModuleCat.{1} ℤ := FGModuleCat.of ℤ (ULift.{1} (ZMod 6))
private abbrev oneM : M := ULift.up (1 : ZMod 6)
private abbrev P := ModuleCat.degreewiseFiniteProjectiveResolution ℤ M
private abbrev augmentation : P.complex.X 0 ⟶ M := P.π.f 0

private lemma oneM_ne_zero : oneM ≠ 0 := by
  intro h
  have hh := congrArg ULift.down h
  change (1 : ZMod 6) = 0 at hh
  exact (by decide : (1 : ZMod 6) ≠ 0) hh

private lemma augmentation_surjective : Function.Surjective augmentation.hom := by
  apply (ModuleCat.epi_iff_surjective augmentation).mp
  change Epi (P.π.f 0)
  have h := epi_of_isColimit_cofork P.isColimitCokernelCofork
  dsimp only [ProjectiveResolution.cokernelCofork, CokernelCofork.ofπ,
    Cofork.ofπ, Cofork.π] at h
  exact h

example : ∀ x : M, (6 : ℤ) • x = 0 := by
  intro x
  apply ULift.ext
  change (6 : ℤ) • x.down = (0 : ZMod 6)
  simp only [zsmul_eq_mul]
  have h6 : ((6 : ℤ) : ZMod 6) = 0 := by decide
  rw [h6, zero_mul]

example : ∃ (Q : FGModuleCat.{1} ℤ) (f : Q ⟶ N),
    Module.Free ℤ Q ∧ ∃ x : Q, f.hom.hom x = oneM := by
  obtain ⟨Q, f, hfree, hf⟩ := FGModuleCat.exists_finiteFree_cover ℤ N
  obtain ⟨x, hx⟩ := hf oneM
  exact ⟨Q, f, hfree, x, hx⟩

example (n : ℕ) : Module.Finite ℤ (P.complex.X n) :=
  ModuleCat.degreewiseFiniteProjectiveResolution_finite ℤ M n

example (n : ℕ) : Projective (P.complex.X n) := P.projective n

example : ∃ x : P.complex.X 0, augmentation.hom x = oneM :=
  augmentation_surjective oneM

example : augmentation ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := augmentation_surjective oneM
  have hh := ConcreteCategory.congr_hom h x
  change augmentation.hom x = 0 at hh
  exact oneM_ne_zero (hx.symm.trans hh)

end MathlibExtTest.FiniteTorsionResolution
