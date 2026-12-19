/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.Contraction

/-! # Entrainment of contracting systems to periodic inputs

A system $\dot x = f(x, t)$ whose field is $T$-periodic in time and which contracts on a closed
set has exactly one $T$-periodic solution there, and every solution in the set converges to it
exponentially. The contraction itself, for a negative matrix measure of the Jacobian on a convex
set, is `MathlibExt.Analysis.ODE.Contraction.norm_sub_le_of_matrixMeasure_le`; this file states
the entrainment that follows from it.

## References

* G. Russo, M. di Bernardo and E. D. Sontag, "Global entrainment of transcriptional systems to
  periodic inputs", *PLoS Computational Biology* 6(4) (2010), e1000739,
  https://doi.org/10.1371/journal.pcbi.1000739, Introduction, "Mathematical tools" (Theorem 2),
  and Methods (Theorem 6).
-/

@[expose] public section

namespace WantedExt.Biology.Dynamics.PeriodicEntrainmentWanted

open Set MathlibExt.Analysis.ODE.Contraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Entrainment of contracting systems to periodic inputs.** Let $E$ be a real Banach space,
$s$ a nonempty closed convex subset, $T > 0$, and $\dot x = f(x, t)$ a system whose field is
$T$-periodic in time, $f(x, t + T) = f(x, t)$, and which has, for every $t \ge 0$, a derivative
$J(x, t)$ at every $x \in s$. Assume that $s$ is invariant in the sense that from every starting
point of $s$ at time $0$ there is a solution on $[0, \infty)$ staying in $s$
(`IsSolutionFrom`), that such a solution is determined by its value at time $0$, and that for
some continuous linear automorphism $\Theta$ of $E$ and some $c > 0$ the matrix measure of the
generalized Jacobian satisfies
$$\mu\bigl(\Theta\,J(x, t)\,\Theta^{-1}\bigr) \le -c \qquad (x \in s,\ t \ge 0).$$

Then there is exactly one solution $\alpha$ on $[0, \infty)$ that stays in $s$ and is
$T$-periodic, $\alpha(t + T) = \alpha(t)$ for every $t \ge 0$; and every solution $x$ on
$[0, \infty)$ that stays in $s$ converges to it exponentially:
$$\|\Theta(x(t) - \alpha(t))\| \le e^{-ct}\,\|\Theta(x(0) - \alpha(0))\| \qquad (t \ge 0),$$
so $\|x(t) - \alpha(t)\| \to 0$ as $t \to \infty$.

The source states this on a closed convex invariant subset of $\mathbb{R}^n$, for a field
continuous in $(t, x)$ and differentiable in $x$, with the matrix measure of a vector norm (the
case $\Theta = I$; a weighted norm $|Px|_1$ is the case $\Theta = P$). Completeness of $E$ and
closedness of $s$ give the fixed point of the period map, and the uniqueness of solutions from a
starting point is what makes that fixed point a periodic solution; the source has both from the
existence and uniqueness theory on $\mathbb{R}^n$. The source's $K$-reachable sets, which weaken
convexity at the cost of a factor $K$ in the contraction bound, are not stated here.

Source: G. Russo, M. di Bernardo and E. D. Sontag, "Global entrainment of transcriptional systems
to periodic inputs", *PLoS Computational Biology* 6(4) (2010), e1000739,
https://doi.org/10.1371/journal.pcbi.1000739, Introduction, "Mathematical tools", Theorem 2, and
Methods, Theorem 6. -/
public theorem_wanted entrainment_of_contracting [CompleteSpace E] {f : E → ℝ → E}
    {J : E → ℝ → E →L[ℝ] E} {s : Set E} (hs : Convex ℝ s) (hsc : IsClosed s) (hne : s.Nonempty)
    {T c : ℝ} (hT : 0 < T) (hc : 0 < c) (hper : ∀ x t, f x (t + T) = f x t)
    (hJ : ∀ t, 0 ≤ t → ∀ x ∈ s, HasFDerivAt (fun y => f y t) (J x t) x)
    (hexists : ∀ ξ ∈ s, ∃ x : ℝ → E, IsSolutionFrom f 0 x ∧ x 0 = ξ ∧ ∀ t, 0 ≤ t → x t ∈ s)
    (huniq : ∀ x y : ℝ → E, IsSolutionFrom f 0 x → IsSolutionFrom f 0 y →
      (∀ t, 0 ≤ t → x t ∈ s) → (∀ t, 0 ≤ t → y t ∈ s) → x 0 = y 0 → ∀ t, 0 ≤ t → x t = y t)
    (Θ : E ≃L[ℝ] E)
    (hμ : ∀ t, 0 ≤ t → ∀ x ∈ s,
      matrixMeasure ((Θ : E →L[ℝ] E) ∘L J x t ∘L (Θ.symm : E →L[ℝ] E)) ≤ -c) :
    ∃ α : ℝ → E, (IsSolutionFrom f 0 α ∧ (∀ t, 0 ≤ t → α t ∈ s) ∧
        ∀ t, 0 ≤ t → α (t + T) = α t) ∧
      (∀ β : ℝ → E, IsSolutionFrom f 0 β → (∀ t, 0 ≤ t → β t ∈ s) →
        (∀ t, 0 ≤ t → β (t + T) = β t) → ∀ t, 0 ≤ t → β t = α t) ∧
      ∀ x : ℝ → E, IsSolutionFrom f 0 x → (∀ t, 0 ≤ t → x t ∈ s) →
        (∀ t, 0 ≤ t → ‖Θ (x t - α t)‖ ≤ Real.exp (-(c * t)) * ‖Θ (x 0 - α 0)‖) ∧
          Filter.Tendsto (fun t => ‖x t - α t‖) Filter.atTop (nhds 0)

end WantedExt.Biology.Dynamics.PeriodicEntrainmentWanted
