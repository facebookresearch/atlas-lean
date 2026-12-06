/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Embedding finite torsion-free modules into finite free modules

The proof is promoted from `FullProof.torsionfree_embedding` in the repository's
`FormalizedPapers.TheoreticalComputerScience.Haah2013.FractalGenerators.Basic` formalization
of Haah, *Commuting Pauli Hamiltonians as maps between free modules* (arXiv:1204.1063v4).
-/

public section

open scoped nonZeroDivisors

namespace Module.IsTorsionFree

/-- A finitely generated torsion-free module over a Noetherian domain admits a
linear embedding into a finite free module. The proof uses Noetherianity to obtain
a finite presentation, then clears denominators using that presentation. -/
theorem exists_injective_linearMap_fin {R M : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.IsTorsionFree R M] :
    ∃ (n : ℕ) (f : M →ₗ[R] (Fin n → R)), Function.Injective f := by
  let K := FractionRing R
  let V := LocalizedModule R⁰ M
  let η := LocalizedModule.mkLinearMap R⁰ M
  have hη : Function.Injective η :=
    (IsLocalizedModule.injective_iff_isRegular R⁰ η).mpr
      fun s ↦ (IsRegular.of_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp s.property)).isSMulRegular
  have : Module.Finite K V := Module.Finite.equiv (IsLocalizedModule.isBaseChange R⁰ K η).equiv
  let n := Module.finrank K V
  let e : V ≃ₗ[K] (Fin n → K) := (Module.finBasis K V).equivFun
  let g : M →ₗ[R] (Fin n → K) := e.toLinearMap.restrictScalars R ∘ₗ η
  let coord : (Fin n → R) →ₗ[R] (Fin n → K) :=
    LinearMap.pi fun i ↦ (Algebra.linearMap R K).comp (LinearMap.proj i)
  have : IsLocalizedModule R⁰ coord := IsLocalizedModule.pi R⁰ _
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  obtain ⟨f, s, hs⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule R⁰ coord g
  refine ⟨n, f, fun x y hxy ↦ hη (e.injective (IsLocalizedModule.smul_injective coord s ?_))⟩
  change s • g x = s • g y
  have h := congrArg coord hxy
  change coord (f x) = coord (f y) at h
  simpa only [LinearMap.smul_apply] using
    (LinearMap.congr_fun hs x).symm.trans (h.trans (LinearMap.congr_fun hs y))

end Module.IsTorsionFree
