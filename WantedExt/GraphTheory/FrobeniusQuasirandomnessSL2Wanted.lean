/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Basic

/-!
# Frobenius degree bound and quasirandomness of `SL₂(𝔽_p)`

Every nontrivial complex representation of `SL₂(𝔽_p)`, for an odd prime `p`, has dimension at
least `(p - 1)/2`. Every nontrivial eigenspace of a convolution operator on the group is such
a representation, so each nontrivial eigenvalue is repeated at least that often, and taking
the trace of an even power of the operator turns a bound on the `ℓ²` norm of a convolution
power into a spectral gap.

A measure on the group is a function `μ : G → ℝ`, symmetric and summing to one;
`convolutionOperator μ` sends `f` to `μ * f`, and `convolutionPower μ k` is the `k`-fold
convolution of `μ` with itself.

## References

* J. Bourgain and A. Gamburd, *Uniform expansion bounds for Cayley graphs of SL₂(𝔽_p)*,
  Ann. of Math. 167(2):625–642, 2008, Section 2, pp. 628–630,
  https://doi.org/10.4007/annals.2008.167.625.
* W. T. Gowers, *Quasirandom groups*, Combin. Probab. Comput. 17(3):363–387, 2008,
  Theorem 3.1 and Section 4, https://doi.org/10.1017/S0963548307008826.
-/

@[expose] public section

namespace WantedExt.GraphTheory.FrobeniusQuasirandomnessSL2

open scoped MatrixGroups

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **A symmetric probability measure on a finite group.** Nonnegative, summing to one, and
unchanged by inversion.

Source: J. Bourgain and A. Gamburd, *Uniform expansion bounds for Cayley graphs of SL₂(𝔽_p)*,
Ann. of Math. 167(2):625–642, 2008, Section 2, p. 629, where the measure is the uniform one on
a symmetric generating set; the condition is stated here for any such measure,
https://doi.org/10.4007/annals.2008.167.625. -/
def IsSymmetricProbability (μ : G → ℝ) : Prop :=
  (∀ g, 0 ≤ μ g) ∧ ∑ g, μ g = 1 ∧ ∀ g, μ g⁻¹ = μ g

/-- **Convolution of two functions on a finite group.** The value at `x` is the sum over `y`
of `μ y * f (y⁻¹ * x)`.

Source: J. Bourgain and A. Gamburd, *Uniform expansion bounds for Cayley graphs of SL₂(𝔽_p)*,
Ann. of Math. 167(2):625–642, 2008, Section 2, equation (8), p. 629, whose
`(μ * ν)(x) = ∑_g μ(x g⁻¹) ν(g)` is this sum after substituting `g = y⁻¹ x`,
https://doi.org/10.4007/annals.2008.167.625. -/
def convolution (μ f : G → ℝ) : G → ℝ :=
  fun x => ∑ y, μ y * f (y⁻¹ * x)

/-- **The convolution operator of a measure.** The linear map sending `f` to `μ * f`.

Source: J. Bourgain and A. Gamburd, *Uniform expansion bounds for Cayley graphs of SL₂(𝔽_p)*,
Ann. of Math. 167(2):625–642, 2008, Section 2, pp. 628–629, where the eigenvalues of the
adjacency operator of the Cayley graph, which is `|S|` times this operator for the uniform
measure on `S`, carry the argument, https://doi.org/10.4007/annals.2008.167.625. -/
def convolutionOperator (μ : G → ℝ) : (G → ℝ) →ₗ[ℝ] (G → ℝ) where
  toFun := convolution μ
  map_add' f g := by
    funext x; simp only [convolution, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  map_smul' c f := by
    funext x
    simp only [convolution, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring

/-- **The convolution powers of a measure.** The `k`-fold convolution of `μ` with itself, with
the indicator of the identity at `k = 0`.

Source: J. Bourgain and A. Gamburd, *Uniform expansion bounds for Cayley graphs of SL₂(𝔽_p)*,
Ann. of Math. 167(2):625–642, 2008, Section 2, p. 629, which writes `μ^{(l)}` for the `l`-fold
convolution; the value at `k = 0` is fixed here,
https://doi.org/10.4007/annals.2008.167.625. -/
def convolutionPower (μ : G → ℝ) : ℕ → G → ℝ
  | 0 => fun x => if x = 1 then 1 else 0
  | k + 1 => convolution μ (convolutionPower μ k)

/-- **Frobenius degree bound and the quasirandomness trace criterion for `SL₂(𝔽_p)`.**

Let `p` be an odd prime and `G = SL₂(𝔽_p)`.

* `G` has `p (p² - 1)` elements.
* Every nontrivial finite-dimensional complex representation of `G` has dimension at least
  `(p - 1)/2`.
* For a symmetric probability measure `μ` on `G` and every `k ≥ 1`, the trace of the `2k`-th
  power of the convolution operator is `|G|` times the squared `ℓ²` norm of the `k`-th
  convolution power, and every eigenvalue of the convolution operator on a function summing
  to zero satisfies `((p - 1)/2) λ^{2k} ≤ |G| ‖μ^{*k}‖₂² - 1`.

The eigenvalue clause is the page's `λ₁(μ)`, written as a bound on each eigenvalue of the
operator restricted to the functions orthogonal to the constants rather than on the operator
norm there; for a symmetric measure the operator is self-adjoint, so the two agree.

Source: J. Bourgain and A. Gamburd, *Uniform expansion bounds for Cayley graphs of SL₂(𝔽_p)*,
Ann. of Math. 167(2):625–642, 2008, Section 2: the degree bound is their equation (6) on
p. 628, attributed to Frobenius, the trace identity is their equation (7) on p. 629, and
`μ^{(2l)}(1) = ‖μ^{(l)}‖₂²` is the display on p. 630. W. T. Gowers, *Quasirandom groups*,
Combin. Probab. Comput. 17(3):363–387, 2008, states the bound as Theorem 3.1 for `PSL₂(q)`
and draws the quasirandomness consequences in Section 4. Neither source states the
eigenvalue inequality in the combined form given here,
https://doi.org/10.4007/annals.2008.167.625. -/
public theorem_wanted frobeniusDegreeBound_and_traceCriterion
    (p : ℕ) [Fact p.Prime] (hodd : Odd p) :
    Fintype.card SL(2, ZMod p) = p * (p ^ 2 - 1) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ SL(2, ZMod p) V), (∃ g, ρ g ≠ 1) →
      ((p : ℝ) - 1) / 2 ≤ (Module.finrank ℂ V : ℝ)) ∧
    (∀ μ : SL(2, ZMod p) → ℝ, IsSymmetricProbability μ → ∀ k : ℕ, 1 ≤ k →
      LinearMap.trace ℝ (SL(2, ZMod p) → ℝ) (convolutionOperator μ ^ (2 * k)) =
          (Fintype.card SL(2, ZMod p) : ℝ) * ∑ x, convolutionPower μ k x ^ 2 ∧
        ∀ (lam : ℝ) (f : SL(2, ZMod p) → ℝ), f ≠ 0 → ∑ x, f x = 0 →
          convolutionOperator μ f = lam • f →
            ((p : ℝ) - 1) / 2 * lam ^ (2 * k) ≤
              (Fintype.card SL(2, ZMod p) : ℝ) * ∑ x, convolutionPower μ k x ^ 2 - 1)

end WantedExt.GraphTheory.FrobeniusQuasirandomnessSL2
