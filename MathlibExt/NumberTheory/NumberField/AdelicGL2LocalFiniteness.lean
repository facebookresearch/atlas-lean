/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Definitions/Def_AutomorphicForm_AdelicKernel.lean`,
`Definitions/Def_AutomorphicForm_AdelicLsXi.lean`,
`Definitions/Def_NumberField_AdelicBox.lean`,
`Theorems/Thm_AutomorphicForm_adelicKernelLocalFiniteness.lean`
and
`P2M/Sol/S_AutomorphicForm_adelicKernelLocalFiniteness.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
import MathlibExt.NumberTheory.NumberField.AdelicCharacter

@[expose] public section

noncomputable section

open scoped Pointwise

namespace NumberField

variable (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- The group of `2 × 2` invertible matrices over the adele ring of `K`. -/
abbrev AdelicGL2 : Type _ :=
  Matrix.GeneralLinearGroup (Fin 2) (AdeleRing R K)

/-- The diagonal homomorphism from rational `GL(2)` points to adelic `GL(2)`; it need not be
injective for an arbitrary Dedekind domain (for `R = K = 𝔽₃` the target is trivial). -/
def globalPoints : Matrix.GeneralLinearGroup (Fin 2) K →* AdelicGL2 R K :=
  Matrix.GeneralLinearGroup.map (algebraMap K (AdeleRing R K))

variable {R K}

@[simp]
theorem globalPoints_apply (γ : Matrix.GeneralLinearGroup (Fin 2) K) (i j : Fin 2) :
    ((globalPoints R K γ : AdelicGL2 R K) :
      Matrix (Fin 2) (Fin 2) (AdeleRing R K)) i j =
    algebraMap K (AdeleRing R K) ((γ : Matrix (Fin 2) (Fin 2) K) i j) :=
  rfl

/-- Local finiteness of the adelic kernel: for a compact set `C` of adelic
`GL(2)` and fixed adelic `x, y`, only finitely many rational points `γ`
satisfy `x⁻¹ * γ * y ∈ C`. -/
def AdelicKernelLocalFiniteness (F : Type*) [Field F] [NumberField F] : Prop :=
  ∀ C : Set (AdelicGL2 (𝓞 F) F), IsCompact C → ∀ x y : AdelicGL2 (𝓞 F) F,
    {γ : Matrix.GeneralLinearGroup (Fin 2) F |
      x⁻¹ * globalPoints (𝓞 F) F γ * y ∈ C}.Finite

theorem adelicKernelLocalFiniteness_iff (F : Type*) [Field F] [NumberField F] :
    AdelicKernelLocalFiniteness F ↔
      ∀ C : Set (AdelicGL2 (𝓞 F) F), IsCompact C → ∀ x y : AdelicGL2 (𝓞 F) F,
        {γ : Matrix.GeneralLinearGroup (Fin 2) F |
          x⁻¹ * globalPoints (𝓞 F) F γ * y ∈ C}.Finite :=
  Iff.rfl

section Proof

variable (F : Type*) [Field F] [NumberField F]

/-- For a compact set of adelic matrices and fixed adelic `x, y`, only
finitely many rational `GL(2)` points `γ` satisfy `x⁻¹ * γ * y` in the set. -/
theorem adelicKernelLocalFiniteness : AdelicKernelLocalFiniteness F := by
  intro C hC x y
  have hC' : IsCompact ((fun g : AdelicGL2 (𝓞 F) F => x * g * y⁻¹) '' C) :=
    hC.image ((continuous_const.mul continuous_id).mul continuous_const)
  have hE : ∀ i j : Fin 2, IsCompact ((fun g : AdelicGL2 (𝓞 F) F =>
      (g : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F)) i j) ''
        ((fun g : AdelicGL2 (𝓞 F) F => x * g * y⁻¹) '' C)) :=
    fun i j => hC'.image (Units.continuous_val.matrix_elem i j)
  have hA : ∀ i j : Fin 2, {ξ : F | algebraMap F (AdeleRing (𝓞 F) F) ξ ∈
      (fun g : AdelicGL2 (𝓞 F) F =>
        (g : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F)) i j) ''
        ((fun g : AdelicGL2 (𝓞 F) F => x * g * y⁻¹) '' C)}.Finite :=
    fun i j => NumberField.AdeleRing.finite_setOf_algebraMap_mem_of_isCompact F (hE i j)
  have hfin : {m : Fin 2 → Fin 2 → F | ∀ i, m i ∈ {r : Fin 2 → F | ∀ j, r j ∈
      {ξ : F | algebraMap F (AdeleRing (𝓞 F) F) ξ ∈
        (fun g : AdelicGL2 (𝓞 F) F =>
          (g : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F)) i j) ''
          ((fun g : AdelicGL2 (𝓞 F) F => x * g * y⁻¹) '' C)}}}.Finite :=
    Set.Finite.pi' fun i => Set.Finite.pi' fun j => hA i j
  refine (hfin.preimage (f := (Units.val :
    Matrix.GeneralLinearGroup (Fin 2) F → Matrix (Fin 2) (Fin 2) F))
    Units.val_injective.injOn).subset fun γ hγ => ?_
  simp only [Set.mem_ofPred_eq]
  intro i j
  exact ⟨globalPoints (𝓞 F) F γ,
    ⟨x⁻¹ * globalPoints (𝓞 F) F γ * y, hγ, by simp [mul_assoc]⟩, rfl⟩

end Proof

end NumberField

end
