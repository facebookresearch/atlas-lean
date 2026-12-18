/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.ControllerFormBlock
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum

open Matrix Polynomial
open scoped Kronecker

namespace ControlTheory.ControllerForm

/-! The denominator $s^2 + 3s + 2 = (s + 1)(s + 2)$, defined once over any semiring; the tests use
it over `ℚ` and over `ℝ`. -/

private noncomputable def den (R : Type*) [Semiring R] : R[X] := X ^ 2 + C 3 * X + C 2

private theorem den_monic (R : Type*) [Semiring R] : (den R).Monic := by
  unfold den
  monicity!

private theorem den_natDegree (R : Type*) [Semiring R] [Nontrivial R] :
    (den R).natDegree = 2 := by
  unfold den
  compute_degree!

private theorem sum_map_real (f : ℝ[X]) (s : ℂ) :
    (f.sum fun i x => RCLike.map ℝ ℂ x * s ^ i) = f.eval₂ Complex.ofRealHom s := by
  simp [Polynomial.eval₂_eq_sum]

/-- With two inputs the block state matrix of $s^2 + 3s + 2$ has determinant
$\det(-I - A) = 0$ at the root $-1$. -/
example : (scalar (Fin 2 × Fin 2) (-1 : ℚ) -
    MetaMathlibExt.LinearRecurrence.companionMatrix
      (⟨2, fun i => -(den ℚ).coeff i⟩ : LinearRecurrence ℚ) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℚ)).det = 0 := by
  rw [← Matrix.eval_charpoly, charpoly_eq_pow (den ℚ) (den_monic ℚ) (den_natDegree ℚ)]
  norm_num [den]

/-- The companion matrix of $s^2 + 3s + 2$ alone has that characteristic polynomial. -/
example : (MetaMathlibExt.LinearRecurrence.companionMatrix
    (⟨2, fun i => -(den ℚ).coeff i⟩ : LinearRecurrence ℚ)).charpoly = X ^ 2 + C 3 * X + C 2 :=
  charpoly_companionMatrix (den ℚ) (den_monic ℚ) (den_natDegree ℚ)

/-- Over `ℝ` with two inputs, $sI - A$ is singular at $s = -1$, a root of $s^2 + 3s + 2$. -/
example : ¬IsUnit (scalar (Fin 2 × Fin 2) (-1 : ℂ) -
    (MetaMathlibExt.LinearRecurrence.companionMatrix
      (⟨2, fun i => -(den ℝ).coeff i⟩ : LinearRecurrence ℝ) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (RCLike.map ℝ ℂ)) := by
  rw [(isUnit_scalar_sub_iff (m := 2) (den ℝ) (den_monic ℝ) (den_natDegree ℝ)).1
    (by norm_num) (-1)]
  simp only [sum_map_real]
  norm_num [den]

/-- ... and invertible at the complex point $s = \mathrm{i}$, where
$s^2 + 3s + 2 = 1 + 3\mathrm{i}$. -/
example : IsUnit (scalar (Fin 2 × Fin 2) Complex.I -
    (MetaMathlibExt.LinearRecurrence.companionMatrix
      (⟨2, fun i => -(den ℝ).coeff i⟩ : LinearRecurrence ℝ) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (RCLike.map ℝ ℂ)) := by
  rw [(isUnit_scalar_sub_iff (m := 2) (den ℝ) (den_monic ℝ) (den_natDegree ℝ)).1
    (by norm_num) Complex.I]
  simp only [sum_map_real]
  intro h
  have h' := congrArg Complex.im h
  norm_num [den] at h'

/-- Two inputs and the coefficients of $s^2 + 3s + 2$: every state reaches every state. -/
example (v w : Fin 2 × Fin 2 → ℚ) : ∃ (T : ℕ) (u : ℕ → Fin 2 → ℚ),
    ControlTheory.tvTraj
      (fun _ => MetaMathlibExt.LinearRecurrence.companionMatrix
        (⟨2, ![-2, -3]⟩ : LinearRecurrence ℚ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ))
      (fun _ => Matrix.of fun (i : Fin 2 × Fin 2) (b : Fin 2) =>
        if (i.1 : ℕ) + 1 = 2 ∧ i.2 = b then (1 : ℚ) else 0) u v T = w :=
  exists_tvTraj_eq ![-2, -3] v w

/-- A denominator of degree zero forces the numerator matrix $N$ to vanish. -/
example (D : Matrix (Fin 2) (Fin 1) ℝ) (N : Matrix (Fin 2) (Fin 1) ℝ[X])
    (hN : ∀ a b, (N a b).degree < 0) : N = 0 :=
  (realization_of_natDegree_eq_zero D 1 monic_one natDegree_one N hN _ (fun _ _ => rfl)).2.1

/-- For $q = s^2 + 1$ and $\pi = 3s^2 + s + 5$, the remainder $\pi - 3q = s + 2$ has degree less
than $2$. -/
example : ((C 3 * X ^ 2 + X + C 5 : ℚ[X]) -
    C ((C 3 * X ^ 2 + X + C 5 : ℚ[X]).coeff 2) * (X ^ 2 + 1)).degree < 2 :=
  degree_sub_C_coeff_mul_lt (X ^ 2 + 1) (by monicity!) (by compute_degree!) _
    (by compute_degree!)

/-- A scalar denominator of degree zero: for $q = 1$ and $\pi = 7$, the realization without
states has transfer matrix $\pi / q = 7$. -/
example : (1 : ℚ[X]) = 1 ∧ (C 7 : ℚ[X]) = C ((C 7 : ℚ[X]).coeff 0) :=
  ⟨(siso_realization_of_natDegree_eq_zero 1 monic_one natDegree_one (C 7)
      (natDegree_C 7).le).1,
    (siso_realization_of_natDegree_eq_zero 1 monic_one natDegree_one (C 7)
      (natDegree_C 7).le).2.1⟩

end ControlTheory.ControllerForm
