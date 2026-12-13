/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Metric TSP subtour-LP 4/3 integrality-gap conjecture

Records the conjecture that the worst-case integrality gap of the subtour-elimination linear
program for symmetric metric TSP is $4/3$ (optimization constant `75a`).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.MetricTspSubtourGapWanted

/-- **Symmetric metric cost function on $n$ vertices.** A function $c : \operatorname{Fin} n \to
\operatorname{Fin} n \to \mathbb{R}$
is a symmetric metric cost when $c(i, i) = 0$, $c(i, j) \ge 0$, $c(i, j) = c(j, i)$, and
$c(i, k) \le c(i, j) + c(j, k)$ for all $i, j, k$. -/
def IsMetricCost {n : ℕ} (c : Fin n → Fin n → ℝ) : Prop :=
  (∀ i, c i i = 0) ∧ (∀ i j, 0 ≤ c i j) ∧ (∀ i j, c i j = c j i) ∧
    (∀ i j k, c i k ≤ c i j + c j k)

/-- **Feasible solution of the subtour-elimination LP.** A symmetric nonnegative matrix
$x : \operatorname{Fin} n \to \operatorname{Fin} n \to \mathbb{R}$ with zero diagonal is
feasible for the symmetric TSP subtour-elimination LP (Held–Karp relaxation) when every vertex has
total incident weight $\sum_j x_{ij} = 2$ and every proper nonempty vertex subset $S$ has cut
weight $\sum_{i \in S, j \notin S} x_{ij} \ge 2$. -/
def IsSubtourLPFeasible {n : ℕ} (x : Fin n → Fin n → ℝ) : Prop :=
  (∀ i, x i i = 0) ∧ (∀ i j, 0 ≤ x i j) ∧ (∀ i j, x i j = x j i) ∧
    (∀ i, ∑ j : Fin n, x i j = 2) ∧
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      2 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j)

/-- **Cyclic edge cost of a permutation.** For $n \ge 1$ (`[NeZero n]`) and a permutation
$\pi \in S_n$, `tourCost c π` is the cyclic sum
$\sum_{i \in \operatorname{Fin} n} c(\pi(i), \pi(i + 1))$ where $i + 1$ wraps modulo $n$.
When $n \ge 3$, this is the cost of the simple Hamiltonian cycle
$\pi(0) \to \pi(1) \to \dots \to \pi(n - 1) \to \pi(0)$ (for $n = 1$ it scores a self-loop,
and for $n = 2$ it traverses the single edge twice). -/
def tourCost {n : ℕ} [NeZero n] (c : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, c (π i) (π (i + 1))

/-- **Metric TSP subtour-LP 4/3 integrality-gap conjecture.** For every $n \ge 3$, every symmetric
metric cost function $c$ on `Fin n`, and every feasible solution $x$ of the subtour-elimination LP,
there exists a Hamiltonian cycle $\pi$ whose cost is at most $4/3$ times the LP objective value
$\frac{1}{2} \sum_{i, j} c_{ij} x_{ij}$ (each undirected edge counted once).

Combined with the known asymptotic lower bound $4/3$ (classically via 3-path graphs, and for
Euclidean instances in Hougardy, 2014), this universal bound is equivalent to $C_{75} = 4/3$. As
of 13 December 2026, *Optimization Constants in Mathematics* (constant 75a, commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`) records the published upper bound
$3/2 - 2.18 \times 10^{-34}$ (Gurvits, Klein and Leake, ICALP 2024, sharpening Karlin, Klein
and Oveis Gharan, FOCS 2022) and a September 2026 preprint at $3/2 - 2.78621 \times 10^{-18}$
(Song, arXiv:2609.34600), while the $4/3$ conjecture remains open; this `theorem_wanted` target
neither proves nor assumes it.

Source: S. Hougardy, *On the integrality ratio of the subtour LP for Euclidean TSP*, Oper. Res.
Lett. **42**(8) (2014), 495–499, https://doi.org/10.1016/j.orl.2014.08.009; A. R. Karlin, N. Klein
and S. Oveis Gharan, *A (slightly) improved bound on the integrality gap of the subtour LP for
TSP*, FOCS 2022, 832–843, https://doi.org/10.1109/FOCS54457.2022.00084; L. Gurvits, N. Klein and
J. Leake, *From trees to polynomials and back again: new capacity bounds with applications to TSP*,
ICALP 2024, LIPIcs **297**, 79:1–79:20, https://doi.org/10.4230/LIPIcs.ICALP.2024.79; Z. Song,
*A sharper explicit bound on the subtour-LP integrality gap for metric TSP*, arXiv:2609.34600
(28 September 2026, preprint); D. Davis, P. Ivanisvili, T. Tao and contributors, *Optimization
Constants in Mathematics* (2026), constant 75a at commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/75a.md. -/
public theorem_wanted metricTspSubtourGapConjecture (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (c x : Fin n → Fin n → ℝ) (hc : IsMetricCost c) (hx : IsSubtourLPFeasible x) :
    ∃ π : Equiv.Perm (Fin n),
      tourCost c π ≤ (4 / 3 : ℝ) * ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, c i j * x i j)

end MathlibExt.Combinatorics.MetricTspSubtourGapWanted
