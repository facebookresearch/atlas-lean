/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Dissipative systems

Dissipativity of an ODE vector field in real Euclidean space is a pointwise inner-product
condition on a closed time half-line. It does not require regularity of the field or the
existence of solutions.

## References

* Endre Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes,
  Mathematical Institute, University of Oxford, 2 March 2022, §5, Definition 15,
  equation (93), p. 60. <https://people.maths.ox.ac.uk/suli/nsodes.pdf>
-/

@[expose] public section

namespace MathlibExt.Analysis.Numerical

open scoped InnerProductSpace

/-- **Dissipative system.** The vector field `f` of $y' = f(x,y)$ on $\mathbb R^m$ is
dissipative on $[x_0,\infty)$ if $\langle f(x,u)-f(x,v),u-v\rangle \le 0$ for every
$x \ge x_0$ and every $u,v \in \mathbb R^m$, with the Euclidean inner product.
The field is represented as a function of all real times, but values before $x_0$ are ignored.
No regularity or existence of solutions is assumed.
See Endre Süli, *Numerical Solution of Ordinary Differential Equations*, §5, Definition 15,
equation (93), p. 60. -/
def IsDissipativeSystem {m : ℕ} (x₀ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ x ≥ x₀, ∀ u v, ⟪f x u - f x v, u - v⟫_ℝ ≤ 0

/-- **Witness to failure of dissipativity.** The Euclidean vector field `f` fails to be
dissipative on $[x_0,\infty)$ exactly when there are a time $x \ge x_0$ and states
$u,v$ with $\langle f(x,u)-f(x,v),u-v\rangle > 0$. -/
theorem not_isDissipativeSystem_iff {m : ℕ} {x₀ : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} :
    ¬ IsDissipativeSystem x₀ f ↔ ∃ x ≥ x₀, ∃ u v, 0 < ⟪f x u - f x v, u - v⟫_ℝ := by
  simp only [IsDissipativeSystem, not_forall, exists_prop, not_le]

end MathlibExt.Analysis.Numerical
