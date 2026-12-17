/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.Pi

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coordinate response of a finite exponential tilt

Varying the external field at one coordinate differentiates each unnormalized weight by
multiplying it by that coordinate. Normalization subtracts the product of the tilted means.
The reference masses need not be strictly positive.
-/

@[expose] public section

open scoped BigOperators

namespace WantedExt.Probability.FiniteExponentialTiltWanted

/-- **Partition sum for a finite binary external field.** For real masses $\mu(x)$ on binary
configurations and a field $h$, the partition sum is $Z(h)=\sum_x\mu(x)e^{\sum_k h_kx_k}$.

Source: [Wainwright and Jordan, *Graphical Models, Exponential Families, and
Variational Inference*](https://people.eecs.berkeley.edu/~jordan/papers/wainwright-jordan-fnt.pdf),
§3.2, equations (3.5)–(3.7), pp. 39–40. The finite sum itself is defined for arbitrary real
weights. -/
noncomputable def partitionSum {F : Type*} [Fintype F] [DecidableEq F]
    (μ : (F → Fin 2) → ℝ) (h : F → ℝ) : ℝ :=
  ∑ x, μ x * Real.exp (∑ k, h k * ((x k : ℕ) : ℝ))

/-- **Mass at one configuration under an external field.** Assign the configuration $x$ weight
$\mu(x)e^{\sum_k h_kx_k}/Z(h)$, with value zero when $Z(h)=0$.

Source: [Wainwright and Jordan, *Graphical Models, Exponential Families, and
Variational Inference*](https://people.eecs.berkeley.edu/~jordan/papers/wainwright-jordan-fnt.pdf),
§3.2, equations (3.5)–(3.7), pp. 39–40, specialized to binary coordinate statistics. The
probability interpretation requires nonnegative base masses and positive partition sum. -/
noncomputable def tiltedMass {F : Type*} [Fintype F] [DecidableEq F]
    (μ : (F → Fin 2) → ℝ) (h : F → ℝ) (x : F → Fin 2) : ℝ :=
  μ x * Real.exp (∑ k, h k * ((x k : ℕ) : ℝ)) / partitionSum μ h

/-- **Tilted mean of a binary coordinate.** For binary configurations with tilted masses
$\mu_h(x)$, the mean of coordinate $i$ is $\sum_x\mu_h(x)x_i$.

Source: [Wainwright and Jordan, *Graphical Models, Exponential Families, and
Variational Inference*](https://people.eecs.berkeley.edu/~jordan/papers/wainwright-jordan-fnt.pdf),
Proposition 3.1(a), equation (3.41a), p. 62, with coordinate statistics. The expression is a
mean when the tilted masses form a probability law. -/
noncomputable def tiltedMean {F : Type*} [Fintype F] [DecidableEq F]
    (μ : (F → Fin 2) → ℝ) (h : F → ℝ) (i : F) : ℝ :=
  ∑ x, tiltedMass μ h x * ((x i : ℕ) : ℝ)

/-- **Tilted covariance of two binary coordinates.** With tilted masses $\mu_h(x)$ and
coordinate means $m_i(h)$, the centered second moment is
$\sum_x\mu_h(x)x_i x_j-m_i(h)m_j(h)$.

Source: [Wainwright and Jordan, *Graphical Models, Exponential Families, and
Variational Inference*](https://people.eecs.berkeley.edu/~jordan/papers/wainwright-jordan-fnt.pdf),
Proposition 3.1(a), equation (3.41b), p. 62, with coordinate statistics. The expression is a
covariance when the tilted masses form a probability law. -/
noncomputable def tiltedCovariance {F : Type*} [Fintype F] [DecidableEq F]
    (μ : (F → Fin 2) → ℝ) (h : F → ℝ) (i j : F) : ℝ :=
  (∑ x, tiltedMass μ h x * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ)) -
    tiltedMean μ h i * tiltedMean μ h j

section

variable {F : Type*} [Fintype F] [DecidableEq F]

private abbrev coord (i : F) (x : F → Fin 2) : ℝ := (x i : ℕ)

-- Unnormalized expectation of a test function; taking the constant one gives Z.
private noncomputable def moment (μ : (F → Fin 2) → ℝ) (h : F → ℝ)
    (f : (F → Fin 2) → ℝ) : ℝ :=
  ∑ x, μ x * Real.exp (∑ k, h k * coord k x) * f x

private lemma moment_one (μ : (F → Fin 2) → ℝ) (h : F → ℝ) :
    moment μ h (fun _ ↦ 1) = partitionSum μ h := by simp [moment, partitionSum, coord]

private lemma normalized_moment (μ : (F → Fin 2) → ℝ) (h : F → ℝ)
    (f : (F → Fin 2) → ℝ) :
    ∑ x, tiltedMass μ h x * f x = moment μ h f / partitionSum μ h := by
  simp only [tiltedMass, moment, coord, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _; ring

private lemma hasDerivAt_moment (μ : (F → Fin 2) → ℝ) (h : F → ℝ) (j : F)
    (f : (F → Fin 2) → ℝ) :
    HasDerivAt (fun t ↦ moment μ (Function.update h j t) f)
      (moment μ h (fun x ↦ f x * coord j x)) (h j) := by
  unfold moment
  apply HasDerivAt.fun_sum
  intro x _
  have slope (k : F) : HasDerivAt (fun t : ℝ ↦ Function.update h j t k * coord k x)
      (if k = j then coord j x else 0) (h j) := by
    by_cases eq : k = j
    · subst k
      simpa using (hasDerivAt_id (h j)).mul_const (coord j x)
    · simpa [Function.update_of_ne eq, eq] using hasDerivAt_const (h j) (h k * coord k x)
  have linear : HasDerivAt (fun t ↦ ∑ k, Function.update h j t k * coord k x)
      (coord j x) (h j) := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦ slope k)
  convert ((linear.exp.const_mul (μ x)).mul_const (f x)) using 1
  simp only [Function.update_eq_self]
  ring

private lemma partition_pos (μ : (F → Fin 2) → ℝ) (hn : ∀ x, 0 ≤ μ x)
    (hs : (∑ x, μ x) = 1) (h : F → ℝ) : 0 < partitionSum μ h := by
  obtain ⟨x, hx, pos⟩ := (Finset.sum_pos_iff_of_nonneg (fun x _ ↦ hn x)).mp
    (show 0 < ∑ x, μ x by rw [hs]; norm_num)
  exact Finset.sum_pos' (fun y _ ↦ mul_nonneg (hn y) (Real.exp_pos _).le)
    ⟨x, hx, mul_pos pos (Real.exp_pos _)⟩

end

/-- **Covariance derivative of a finite exponential tilt.** Let $F$ be finite and nonempty,
and let $\mu$ be a probability mass function on the binary configurations on $F$. For a real
field $h$, weight each $x$ proportionally to $\mu(x)e^{\sum_k h_kx_k}$ and write $m_i(h)$ for
the resulting mean of coordinate $i$. Varying $h_j$ alone, the derivative of $m_i$ at $h$ is
the covariance of coordinates $i$ and $j$ under these tilted masses. The nonemptiness assumption
is redundant once the coordinates $i,j\in F$ are given.

Source: [Wainwright and Jordan, *Graphical Models, Exponential Families, and
Variational Inference*](https://people.eecs.berkeley.edu/~jordan/papers/wainwright-jordan-fnt.pdf),
§3.2, equations (3.5)–(3.7), pp. 39–40, and Proposition 3.1(a), equations (3.41a)–(3.41b),
p. 62, with base measure $\mu$ and sufficient statistics $x\mapsto x_k$. -/
theorem finiteExponentialTilt_hasDerivAt_mean
    {F : Type*} [Fintype F] [_hF : Nonempty F] [DecidableEq F]
    (μ : (F → Fin 2) → ℝ) (hμ_nonneg : ∀ x, 0 ≤ μ x) (hμ_sum : (∑ x, μ x) = 1)
    (h : F → ℝ) (i j : F) :
    HasDerivAt (fun t : ℝ => tiltedMean μ (Function.update h j t) i)
      (tiltedCovariance μ h i j) (h j) := by
  have dZ : HasDerivAt (fun t ↦ partitionSum μ (Function.update h j t))
      (moment μ h (coord j)) (h j) := by
    simpa only [moment_one, one_mul] using hasDerivAt_moment μ h j (fun _ ↦ 1)
  have hZ := (partition_pos μ hμ_nonneg hμ_sum h).ne'
  have dN := hasDerivAt_moment μ h j (coord i)
  have quotient := dN.fun_div dZ (by rwa [Function.update_eq_self])
  simp only [Function.update_eq_self] at quotient
  have mixed : (∑ x, tiltedMass μ h x * coord i x * coord j x) =
      moment μ h (fun x ↦ coord i x * coord j x) / partitionSum μ h := by
    simpa only [mul_assoc] using normalized_moment μ h (fun x ↦ coord i x * coord j x)
  unfold tiltedCovariance tiltedMean
  change HasDerivAt (fun t ↦ ∑ x, tiltedMass μ (Function.update h j t) x * coord i x)
    ((∑ x, tiltedMass μ h x * coord i x * coord j x) -
      (∑ x, tiltedMass μ h x * coord i x) * ∑ x, tiltedMass μ h x * coord j x) (h j)
  simp_rw [mixed, normalized_moment]
  convert quotient using 1
  field_simp

end WantedExt.Probability.FiniteExponentialTiltWanted
