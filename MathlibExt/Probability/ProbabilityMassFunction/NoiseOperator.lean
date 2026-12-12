/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.IIDRepeatProbability
public import Mathlib.Topology.UnitInterval

/-!
# The noise operator on a finite product probability space

Fix a probability mass function $\nu$ on a finite type $B$ and $n \in \mathbb{N}$. For
$\rho \in [0, 1]$ the noise operator $T_\rho$ acts on real functions on $B^n$: $T_\rho g(x)$ is the
expectation of $g(y)$ when, independently for each coordinate $i$, $y_i = x_i$ with probability
$\rho$ and otherwise $y_i$ is drawn from $\nu$. The noise stability of $g$ is
$\langle g, T_\rho g \rangle$ in $L^2(B^n, \nu^{\otimes n})$, and the influence of a coordinate on
$g$ is the expected variance of $g$ in that coordinate. The product law $\nu^{\otimes n}$ is
`PMF.iidTuple`.

## References

* A. Bhangale, S. Khot, D. Minzer, "On approximability of satisfiable k-CSPs: I", STOC (2022),
  ECCC TR22-061; journal version: computational complexity 34 (2025), article 8.
-/

@[expose] public section

namespace PMF

variable {B : Type*} [Fintype B] {n : ℕ}

open Classical in
/-- **Noise operator on a finite product space.** For a probability mass function $\nu$ on a
finite type $B$, $\rho \in [0, 1]$, $g : B^n \to \mathbb{R}$ and $x \in B^n$, $T_\rho g(x)$ is the
sum over $y \in B^n$ of $\prod_{i < n} (\rho \, [y_i = x_i] + (1 - \rho) \, \nu(y_i)) \cdot g(y)$,
where $[y_i = x_i]$ is $1$ if $y_i = x_i$ and $0$ otherwise. This is the expectation of $g(y)$ when,
independently for each coordinate $i$, $y_i = x_i$ with probability $\rho$ and otherwise $y_i$ is
drawn from $\nu$.

Source: A. Bhangale, S. Khot, D. Minzer, "On approximability of satisfiable k-CSPs: I", STOC
(2022), ECCC TR22-061; journal version: computational complexity 34 (2025), article 8,
Definition 2.4. -/
noncomputable def noiseOp (ν : PMF B) (ρ : unitInterval) (g : (Fin n → B) → ℝ)
    (x : Fin n → B) : ℝ :=
  ∑ y : Fin n → B,
    (∏ i, ((ρ : ℝ) * (if y i = x i then 1 else 0) + (1 - (ρ : ℝ)) * (ν (y i)).toReal)) * g y

/-- **Noise stability on a finite product space.** For a probability mass function $\nu$ on a
finite type $B$, $\rho \in [0, 1]$ and $g : B^n \to \mathbb{R}$, the noise stability
$\mathrm{Stab}_\rho(g) = \langle g, T_\rho g \rangle_{\nu^{\otimes n}}$ is the sum over
$x \in B^n$ of $\prod_{i < n} \nu(x_i) \cdot g(x) \, T_\rho g(x)$, where $T_\rho$ is the noise
operator of $\nu$ (`PMF.noiseOp`).

Source: A. Bhangale, S. Khot, D. Minzer, "On approximability of satisfiable k-CSPs: I", STOC
(2022), ECCC TR22-061; journal version: computational complexity 34 (2025), article 8,
Definition 2.5. -/
noncomputable def noiseStab (ν : PMF B) (ρ : unitInterval) (g : (Fin n → B) → ℝ) : ℝ :=
  ∑ x : Fin n → B, (ν.iidTuple n x).toReal * (g x * ν.noiseOp ρ g x)

/-- **Influence of a coordinate on a finite product space.** For a probability mass function
$\nu$ on a finite type $B$, a coordinate $i < n$ and $g : B^n \to \mathbb{R}$, the influence of $i$
on $g$ with respect to $\nu^{\otimes n}$ is the sum over $x \in B^n$ of
$\prod_{j < n} \nu(x_j) \cdot (g(x) - \sum_{a \in B} \nu(a) \, g(x^{i \to a}))^2$, where
$x^{i \to a}$ is $x$ with its $i$-th coordinate replaced by $a$: the expectation, over the other
coordinates drawn from $\nu$, of the variance of $g$ in the coordinate $i$ drawn from $\nu$.

Source: A. Bhangale, S. Khot, D. Minzer, "On approximability of satisfiable k-CSPs: I", STOC
(2022), ECCC TR22-061; journal version: computational complexity 34 (2025), article 8,
Definition 2.11. -/
noncomputable def influence (ν : PMF B) (i : Fin n) (g : (Fin n → B) → ℝ) : ℝ :=
  ∑ x : Fin n → B, (ν.iidTuple n x).toReal *
    (g x - ∑ a, (ν a).toReal * g (Function.update x i a)) ^ 2

end PMF
