/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

import MathlibExt.Algebra.Category.CommAlgCat.FiniteEtale.SeparableClosure
import Mathlib.RingTheory.Etale.Pi
meta import Mathlib.Tactic.NormNum

/-!
# Two distinct lifts from a split finite étale algebra

The finite étale rational algebra is ℚ². Its two projections into the algebraic closure
lift through the canonical embedding of the separable closure. The first primitive
idempotent has lifted values one and zero, so the two lifted algebra maps are distinct.
Exchanging the two factors gives a nonidentity precomposition in the Hom-bijection law.
-/

open CommAlgCat

noncomputable section

namespace MathlibExtTest.SeparableClosure

abbrev Ψ := AlgebraicClosure ℚ
abbrev Ω := SeparableClosure ℚ
abbrev A : FiniteEtale ℚ := FiniteEtale.of ℚ (Fin 2 → ℚ)

def σ : Ω →ₐ[ℚ] Ψ := (separableClosure ℚ Ψ).val

def project (i : Fin 2) : A →ₐ[ℚ] Ψ :=
  (Algebra.ofId ℚ Ψ).comp (Pi.evalAlgHom ℚ (fun _ : Fin 2 => ℚ) i)

def lifted (i : Fin 2) : A →ₐ[ℚ] Ω :=
  FiniteEtale.liftAlgHom ℚ Ω Ψ σ A (project i)

def e : A := Pi.single 0 1

example : σ.comp (lifted 0) = project 0 :=
  FiniteEtale.liftAlgHom_spec ℚ Ω Ψ σ A (project 0)

example : σ (lifted 0 e) = 1 := by
  have h := congrArg (fun f : A →ₐ[ℚ] Ψ => f e)
    (FiniteEtale.liftAlgHom_spec ℚ Ω Ψ σ A (project 0))
  change σ (lifted 0 e) = project 0 e at h
  simpa [project, e] using h

example : lifted 0 e = 1 := by
  apply σ.injective
  have h := congrArg (fun f : A →ₐ[ℚ] Ψ => f e)
    (FiniteEtale.liftAlgHom_spec ℚ Ω Ψ σ A (project 0))
  change σ (lifted 0 e) = project 0 e at h
  simpa [project, e] using h

example : lifted 1 e = 0 := by
  apply σ.injective
  have h := congrArg (fun f : A →ₐ[ℚ] Ψ => f e)
    (FiniteEtale.liftAlgHom_spec ℚ Ω Ψ σ A (project 1))
  change σ (lifted 1 e) = project 1 e at h
  simpa [project, e] using h

example : lifted 0 ≠ lifted 1 := by
  intro h
  have h₀ := congrArg (fun f : A →ₐ[ℚ] Ψ => f e)
    (FiniteEtale.liftAlgHom_spec ℚ Ω Ψ σ A (project 0))
  have h₁ := congrArg (fun f : A →ₐ[ℚ] Ψ => f e)
    (FiniteEtale.liftAlgHom_spec ℚ Ω Ψ σ A (project 1))
  change σ (lifted 0 e) = project 0 e at h₀
  change σ (lifted 1 e) = project 1 e at h₁
  rw [h] at h₀
  have he : project 0 e = project 1 e := h₀.symm.trans h₁
  have hbad : (1 : Ψ) = 0 := by simpa [project, e] using he
  exact one_ne_zero hbad

def exchange : A →ₐ[ℚ] A :=
  AlgHom.pi (fun i => Pi.evalAlgHom ℚ (fun _ : Fin 2 => ℚ) ((Equiv.swap 0 1) i))

def closureProjection : A →ₐ[ℚ] Ω :=
  (Algebra.ofId ℚ Ω).comp (Pi.evalAlgHom ℚ (fun _ : Fin 2 => ℚ) 0)

example :
    FiniteEtale.embeddingHomEquiv ℚ Ω Ψ σ A (closureProjection.comp exchange) =
      (FiniteEtale.embeddingHomEquiv ℚ Ω Ψ σ A closureProjection).comp exchange :=
  FiniteEtale.embeddingHomEquiv_naturality ℚ Ω Ψ σ A A exchange closureProjection

example : closureProjection e = 1 ∧ closureProjection (exchange e) = 0 := by
  simp [closureProjection, exchange, e]

example : ((FiniteEtale.fixedSeparableClosureEquiv ℚ Ω Ψ σ 1 :
    separableClosure ℚ Ψ) : Ψ) = 1 := by
  rw [FiniteEtale.fixedSeparableClosureEquiv_coe_apply]
  exact map_one σ

end MathlibExtTest.SeparableClosure
