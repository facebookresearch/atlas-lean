/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.LinearAlgebra.Lagrange
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem

/-! # Normal operators whose adjoints are polynomials in the operator -/

open Module Polynomial Matrix
open scoped ComplexConjugate

namespace LinearMap

/-- **Normality is equivalent to the adjoint being a polynomial in the operator.**
An endomorphism $T$ of a finite-dimensional complex inner product space is normal if and only
if there exists a complex polynomial $p$ such that $T^*=p(T)$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§7B, Exercise 9, p. 248](https://linear.axler.net/LADR4e.pdf#page=262), for nonzero complex
inner product spaces. The zero-dimensional case is derived here. -/
public theorem isStarNormal_iff_exists_adjoint_eq_aeval {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) :
    IsStarNormal T ↔ ∃ p : ℂ[X], adjoint T = aeval T p := by
  classical
  constructor
  · intro hT
    let b := stdOrthonormalBasis ℂ E
    let e := toMatrixOrthonormal b
    have hm : IsStarNormal (e T) := ⟨by simpa only [map_star] using hT.star_comm_self.map e⟩
    obtain ⟨P, hP, d, hd⟩ := Matrix.exists_unitary_diagonal_of_isStarNormal hm
    let u : Matrix.unitaryGroup _ ℂ := ⟨P, hP⟩
    let f := e.trans (Unitary.conjStarAlgAut ℂ _ u).symm
    have hf : f T = diagonal d := hd
    -- Interpolate on distinct diagonal entries rather than their indices: eigenvalues may repeat.
    let s : Finset ℂ := Finset.univ.image d
    let p : ℂ[X] := Lagrange.interpolate s _root_.id (fun z : ℂ => conj z)
    have hp (i) : p.eval (d i) = conj (d i) :=
      Lagrange.eval_interpolate_at_node (v := _root_.id) (fun z : ℂ => conj z)
        (fun _ _ _ _ h => h) (Finset.mem_image_of_mem d (Finset.mem_univ i))
    have eval_diag : aeval (diagonal d) p = diagonal (fun i => conj (d i)) := by
      change aeval ((Matrix.diagonalAlgHom ℂ) d) p = _
      rw [aeval_algHom_apply]; apply congrArg diagonal; funext i
      exact (aeval_pi_apply₂ d p i).trans (hp i)
    refine ⟨p, f.injective ?_⟩
    change f (adjoint T) = f (aeval T p)
    rw [← star_eq_adjoint, map_star, ← aeval_algHom_apply f, hf, eval_diag]
    exact Matrix.diagonal_conjTranspose d
  · rintro ⟨p, hp⟩
    refine ⟨?_⟩; rw [star_eq_adjoint, hp]
    simpa only [aeval_X] using (Commute.all p X).map (aeval T)

end LinearMap
