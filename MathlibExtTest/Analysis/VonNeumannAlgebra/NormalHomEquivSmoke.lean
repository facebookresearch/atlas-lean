/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Analysis.VonNeumannAlgebra.NormalHom
public import MathlibExt.Analysis.VonNeumannAlgebra.NormalEquiv
public import MathlibExt.Analysis.VonNeumannAlgebra.UnitaryConjugation
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Tactic.NormNum

/-!
# Normal maps on a concrete operator algebra

A coordinate-swap unitary on the canonical complex Hilbert space `ℂ²` gives a genuine
normal automorphism of its full operator algebra. It exchanges the diagonal entries `i,2`.
The tests evaluate normal homomorphism composition, equivalence composition and inverse,
predual pullback and a nonreal central scalar. The empty Hilbert-space boundary retains
the actual zero operator algebra and its unital identity maps.
-/

noncomputable section

open scoped InnerProductSpace CStarAlgebra
open VonNeumannAlgebra

namespace MathlibExtTest.NormalHomEquiv

private abbrev H := WithLp 2 (ℂ × ℂ)
private abbrev Op := H →L[ℂ] H
private abbrev M : VonNeumannAlgebra H := ⊤

private theorem top_mem (T : Op) : T ∈ M := by
  change T ∈ (⊤ : StarSubalgebra ℂ Op)
  simp

private def swapOp : Op :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).symm : ℂ × ℂ →L[ℂ] H) ∘L
    (WithLp.sndL 2 ℂ ℂ ℂ).prod (WithLp.fstL 2 ℂ ℂ ℂ)

private theorem swapOp_apply (x : H) :
    swapOp x = WithLp.toLp 2 (x.snd, x.fst) := rfl

private theorem swapOp_star : star swapOp = swapOp := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro y x
  change ⟪y.snd, x.fst⟫_ℂ + ⟪y.fst, x.snd⟫_ℂ =
    ⟪y.fst, x.snd⟫_ℂ + ⟪y.snd, x.fst⟫_ℂ
  exact add_comm _ _

private theorem swapOp_sq : swapOp * swapOp = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).injective
  rfl

private def swapUnitary : unitary Op :=
  ⟨swapOp, by
    rw [Unitary.mem_iff]
    constructor <;> simpa only [swapOp_star] using swapOp_sq⟩

private def conjugation : NormalStarAlgEquiv M M :=
  unitaryConjugationNormalEquiv M swapUnitary
    (fun _ _ ↦ top_mem _) (fun _ _ ↦ top_mem _)

private abbrev hom := conjugation.toNormalStarAlgHom

private def diagonalOp (c d : ℂ) : Op :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).symm : ℂ × ℂ →L[ℂ] H) ∘L
    (c • WithLp.fstL 2 ℂ ℂ ℂ).prod (d • WithLp.sndL 2 ℂ ℂ ℂ)

private theorem diagonalOp_apply (c d : ℂ) (x : H) :
    diagonalOp c d x = WithLp.toLp 2 (c * x.fst, d * x.snd) := rfl

private def diagonal (c d : ℂ) : M := ⟨diagonalOp c d, top_mem _⟩

private theorem swap_diagonalOp (c d : ℂ) :
    swapOp * diagonalOp c d * swapOp = diagonalOp d c := by
  apply ContinuousLinearMap.ext
  intro x
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).injective
  rfl

private theorem conjugation_diagonal (c d : ℂ) :
    conjugation (diagonal c d) = diagonal d c := by
  apply Subtype.ext
  change (conjugation (diagonal c d) : Op) = diagonalOp d c
  dsimp only [conjugation]
  rw [unitaryConjugationNormalEquiv_apply]
  change swapOp * diagonalOp c d * star swapOp = diagonalOp d c
  rw [swapOp_star, swap_diagonalOp]

private def e₀ : H := WithLp.toLp 2 ((1 : ℂ), (0 : ℂ))
private abbrev coefficient := normalVectorFunctional M e₀ e₀

private theorem coefficient_diagonal (c d : ℂ) :
    (coefficient : StrongDual ℂ M) (diagonal c d) = c := by
  change vectorFunctional M e₀ e₀ (diagonal c d) = c
  rw [vectorFunctional_apply]
  simp [diagonal, diagonalOp_apply, e₀, WithLp.prod_inner_apply, RCLike.inner_apply]

example : (conjugation (diagonal Complex.I 2)).val e₀ =
    WithLp.toLp 2 ((2 : ℂ), (0 : ℂ)) := by
  rw [conjugation_diagonal]
  simp [diagonal, diagonalOp_apply, e₀]

example : hom.comp hom (diagonal Complex.I 2) = diagonal Complex.I 2 := by
  simp only [NormalStarAlgHom.comp_apply, hom,
    NormalStarAlgEquiv.toNormalStarAlgHom_apply, conjugation_diagonal]

example : conjugation.trans conjugation (diagonal Complex.I 2) =
    diagonal Complex.I 2 := by
  rw [NormalStarAlgEquiv.trans_apply, conjugation_diagonal, conjugation_diagonal]

example : conjugation.symm (diagonal 2 Complex.I) = diagonal Complex.I 2 := by
  have h := NormalStarAlgEquiv.symm_apply_apply conjugation (diagonal Complex.I 2)
  simpa only [conjugation_diagonal] using h

example : (hom.predualPullback coefficient : StrongDual ℂ M) (diagonal Complex.I 2) = 2 := by
  rw [NormalStarAlgHom.predualPullback_apply]
  change (coefficient : StrongDual ℂ M) (conjugation (diagonal Complex.I 2)) = 2
  rw [conjugation_diagonal, coefficient_diagonal]

example : (conjugation.predualEquiv coefficient : StrongDual ℂ M)
    (diagonal Complex.I 2) = 2 := by
  rw [NormalStarAlgEquiv.predualEquiv_apply, conjugation_diagonal, coefficient_diagonal]

example : ((hom.comp hom).predualPullback coefficient : StrongDual ℂ M)
    (diagonal Complex.I 2) = Complex.I := by
  rw [NormalStarAlgHom.predualPullback_comp]
  simp only [ContinuousLinearMap.comp_apply, NormalStarAlgHom.predualPullback_apply,
    hom, NormalStarAlgEquiv.toNormalStarAlgHom_apply, conjugation_diagonal,
    coefficient_diagonal]

example : conjugation (algebraMap ℂ M Complex.I) = algebraMap ℂ M Complex.I :=
  AlgHomClass.commutes conjugation Complex.I

section ZeroHilbertSpace

private abbrev H₀ := EuclideanSpace ℂ (Fin 0)
private abbrev M₀ : VonNeumannAlgebra H₀ := ⊤

example : (1 : M₀) = 0 := Subsingleton.elim _ _

example :
    (NormalStarAlgHom.id M₀).comp (NormalStarAlgHom.id M₀) (1 : M₀) = 0 := by
  simp only [NormalStarAlgHom.comp_apply, NormalStarAlgHom.id_apply]
  exact Subsingleton.elim _ _

example :
    ((NormalStarAlgEquiv.refl M₀).trans (NormalStarAlgEquiv.refl M₀)).symm
      (algebraMap ℂ M₀ Complex.I) = 0 :=
  Subsingleton.elim _ _

end ZeroHilbertSpace

end MathlibExtTest.NormalHomEquiv
