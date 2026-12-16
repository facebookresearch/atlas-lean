/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Networking.RateAllocation
public import Mathlib.Data.EReal.Operations

/-!
# Utility-fair rate allocations

In a finite rate network, give each source a utility function, the value to it of a rate, and
each link a cost function, the cost of carrying an amount of flow on it. A utility-fair allocation
is a feasible allocation that maximizes the total utility of the sources minus the total cost of
the links over all feasible allocations.

## Main definitions

* `RateNetwork.IsUtilityFair`: `x` is a utility-fair allocation for the utilities `u` and the
  costs `g`.

## Implementation notes

Utilities and costs take values in the extended reals `EReal`. The source's example of
proportional fairness needs this: there every utility is the logarithm, and the cost of a link is
`0` below its capacity and `+∞` from the capacity on. A logarithmic utility also needs a value at
the rate `0`: the source allows `log 0 = -∞` when it proves that the proportionally fair allocation
exists (§1.2.2, proof of Theorem 1.2.6, p. 14), and the tests use this value. With `Real.log`,
which is `0` at `0`, a zero rate would instead look better than a small positive one.
The objective is computed with `EReal`'s operations: a sum with a term `⊥` is `⊥`, otherwise a sum
with a term `⊤` is `⊤`, and `a - b = a + -b`.

## References

* [J.-Y. Le Boudec, *Rate Adaptation, Congestion Control and Fairness: A Tutorial*
  (§§1.2.2 and 1.2.3)][leboudec2021rate]
-/

@[expose] public section

namespace Cslib.Algorithms.Networking

namespace RateNetwork

variable {L S : ℕ} (N : RateNetwork L S)

/-- **Utility-fair rate allocation.** Let $N$ be a network with links $l = 1, \dots, L$ of
capacities $c_l > 0$ and sources $s = 1, \dots, S$, where $A_{l,s} \ge 0$ is the traffic of
source $s$ on link $l$ per unit of its rate. A rate vector $x = (x_1, \dots, x_S)$ is feasible if
$x_s \ge 0$ for every source $s$ and $\sum_{s=1}^{S} A_{l,s} x_s \le c_l$ for every link $l$.
Give each source $s$ a utility function $u_s$, where $u_s(r) \in [-\infty, +\infty]$ is the value
to $s$ of a rate $r$, and each link $l$ a cost function $g_l$, where
$g_l(f) \in [-\infty, +\infty]$ is the cost of carrying an amount $f$ of flow on $l$. For a rate
vector $x$ let

$$
H(x) = \sum_{s=1}^{S} u_s(x_s) - \sum_{l=1}^{L} g_l(f_l), \qquad
f_l = \sum_{s=1}^{S} A_{l,s} x_s ,
$$

where a sum with a term $-\infty$ is $-\infty$, otherwise a sum with a term $+\infty$ is
$+\infty$, and $a - b = a + (-b)$. So $H(x) = -\infty$ when some $u_s(x_s) = -\infty$, or when
some $g_l(f_l) = +\infty$ and no cost is $-\infty$. A rate vector $x$ is utility-fair for the
utilities $u_s$ and the costs $g_l$ if it is feasible and $H(y) \le H(x)$ for every feasible
rate vector $y$.

Source: [J.-Y. Le Boudec, *Rate Adaptation, Congestion Control and Fairness: A Tutorial*
(§1.2.3, p. 16)][leboudec2021rate]. Its example of proportional fairness, with $u_s = \ln$ for
every source and $g_l(f) = 0$ for $f < c_l$, $g_l(f) = +\infty$ for $f \ge c_l$, needs the value
$+\infty$, and the value $-\infty$ once $\ln$ is extended to the rate $0$. -/
def IsUtilityFair (u : Fin S → ℝ → EReal) (g : Fin L → ℝ → EReal) (x : Fin S → ℝ) : Prop :=
  x ∈ N.feasible ∧ ∀ y ∈ N.feasible,
    ∑ s, u s (y s) - ∑ l, g l (∑ s, N.routing l s * y s) ≤
      ∑ s, u s (x s) - ∑ l, g l (∑ s, N.routing l s * x s)

end RateNetwork

end Cslib.Algorithms.Networking
