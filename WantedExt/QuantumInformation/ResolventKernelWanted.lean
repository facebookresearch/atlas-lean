/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

open scoped BigOperators ComplexOrder

namespace Matrix

/-- For square complex matrices `ρ, σ, X` on the same finite index type and real `t`,
the objective is `2 Re tr(Xᴴρ) − Re tr(XᴴσX) − t Re tr(XᴴXρ)`. -/
def resolventObjective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ X : Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  2 * (trace (Xᴴ * ρ)).re - (trace (Xᴴ * σ * X)).re -
    t * (trace (Xᴴ * X * ρ)).re

/-- For square complex matrices `ρ, σ` on the same finite index type and real `t`,
the kernel is the real supremum of `resolventObjective ρ σ X t` over all matrices
`X` of that shape, with value zero if the range is unbounded above. -/
noncomputable def resolventKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  sSup (Set.range fun X => resolventObjective ρ σ X t)

/-- Left multiplication by `σ` plus `t` times right multiplication by `ρ`. -/
def resolventOperator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  LinearMap.mulLeft ℂ σ + (t : ℂ) • LinearMap.mulRight ℂ ρ

/-- For positive semidefinite complex matrices `ρ, σ` and real `t > 0`, the resolvent
objective attains its maximum, `resolventKernel ρ σ t`.
In arbitrary orthonormal eigenbases `u`, `v` of `ρ`, `σ`, the matrix units `vᵢ uⱼᴴ`
form a Hilbert–Schmidt orthonormal basis diagonalizing `L_σ + t R_ρ`. Their coefficients
in `ρ` vanish on zero eigenvalues of this operator, and the kernel is the double sum
of squared coefficients divided by `μᵢ + t λⱼ`. Real division assigns zero to every
zero-denominator term. For positive definite `σ`, the operator is a linear equivalence;
its inverse applied to `ρ` attains the maximum, whose value is `Tr (ρ A⁻¹(ρ))`.

The finite index type expresses the finite-dimensional matrix setting of the source;
no trace normalization or nonemptiness of the index type is required.

Source: M. B. Ruskai, "Another short and elementary proof of strong subadditivity of
quantum entropy", Reports on Mathematical Physics 60(1):1–12 (2007), Section 2.1,
Section 2.2, statement (II), and Section 2.4, equations (16)–(17). These sections give the left and
right multiplication operators, the inverse quadratic form and the completion of the square. They do
not give the singular-case attainment and double-sum formula in the eigenbasis form stated here. -/
public theorem_wanted resolventKernel_variational {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) (t : ℝ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (ht : 0 < t) :
    let K := resolventKernel ρ σ t
    let A := resolventOperator ρ σ t
    IsGreatest (Set.range fun X => resolventObjective ρ σ X t) K ∧
    (∀ (u v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam mu : ι → ℝ),
      (∀ j, ρ *ᵥ ⇑(u j) = lam j • ⇑(u j)) →
      (∀ i, σ *ᵥ ⇑(v i) = mu i • ⇑(v i)) →
      let E := fun i j => vecMulVec (⇑(v i)) (star ⇑(u j))
      (∃ b : Module.Basis (ι × ι) ℂ (Matrix ι ι ℂ), ∀ p, b p = E p.1 p.2) ∧
      (∀ i j k l, trace ((E i j)ᴴ * E k l) = if (i, j) = (k, l) then 1 else 0) ∧
      (∀ i j, A (E i j) = ((mu i + t * lam j : ℝ) : ℂ) • E i j) ∧
      (∀ i j, trace ((E i j)ᴴ * ρ) = (lam j : ℂ) * inner ℂ (v i) (u j)) ∧
      (∀ i j, mu i + t * lam j = 0 → (lam j : ℂ) * inner ℂ (v i) (u j) = 0) ∧
      K = ∑ j, ∑ i, (lam j) ^ 2 * ‖inner ℂ (u j) (v i)‖ ^ 2 / (mu i + t * lam j)) ∧
    (σ.PosDef → ∃ e : Matrix ι ι ℂ ≃ₗ[ℂ] Matrix ι ι ℂ,
      e.toLinearMap = A ∧ resolventObjective ρ σ (e.symm ρ) t = K ∧
      trace (ρ * e.symm ρ) = (K : ℂ))

end Matrix
