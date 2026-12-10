/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SetFamily.KahnKalai.Iteration
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Topology.UnitInterval

/-!
# Thresholds versus expectation-thresholds

The uniform Kahn–Kalai bound $p_c \le 6\, q_c \log_2(2\ell)$ for every family of sets of size at
most $\ell$, where $p_c$ is the supremum of the $p \in (0, 1)$ at which the $p$-biased product
measure (`ProbabilityTheory.setBernoulli`) gives the generated increasing family probability at
most $1/2$, and $q_c$ is the supremum of the $q \in (0, 1)$ at which the family has a cover of
cost $\sum_{S \in G} q^{|S|} \le 1/2$.

Source: B. Park and J. Vondrák, *A simple proof of the non-uniform Kahn–Kalai conjecture*
(arXiv:2306.12576v1), §2.3, pp. 5–6 (with `L = 6`), after J. Park and H. T. Pham, *A proof of
the Kahn–Kalai conjecture* (arXiv:2203.17207v2; J. Amer. Math. Soc. 37 (2024)).
-/

@[expose] public section

namespace KahnKalai

open Finset MeasureTheory ProbabilityTheory unitInterval

/-- The `p`-biased product measure of the subsets of `X` containing a member of a finite family
`H` of finite sets is `upProb p H`. -/
theorem setBernoulli_real_exists_subset {X : Type*} [Fintype X] [DecidableEq X] (p : I)
    (H : Finset (Finset X)) :
    setBer((Set.univ : Set X), p).real {s : Set X | ∃ S ∈ H, (S : Set X) ⊆ s} =
      upProb (p : ℝ) H := by
  sorry

/-- **Thresholds versus expectation-thresholds** (Park–Pham; Park–Vondrák, §2.3). Let $X$ be a
finite type, $r \ge 1$, and $H$ a family of subsets of $X$ with at most $r$ elements each; let
$\langle H \rangle$ be its upward closure. Then
$$p_c \le 6\, q_c \log_2(2r),$$
where $p_c$ is the supremum in $[0, 1]$ of the $p \in (0, 1)$ with
$\mu_p(\langle H \rangle) \le 1/2$, for the $p$-biased product measure $\mu_p$ on subsets of
$X$, and $q_c$ is the supremum in $[0, 1]$ of the $q \in (0, 1)$ for which some finite family
$G$ with $\sum_{S \in G} q^{|S|} \le 1/2$ covers $\langle H \rangle$ (every member of
$\langle H \rangle$ contains a member of $G$). -/
theorem threshold_le_six_mul_expectationThreshold {X : Type*} [Finite X] (H : Set (Set X))
    {r : ℕ} (hr : 1 ≤ r) (hH : ∀ S ∈ H, S.ncard ≤ r) :
    ((sSup {p : I | p ∈ Set.Ioo 0 1 ∧
        setBer(Set.univ, p).real (upperClosure H : Set (Set X)) ≤ 2⁻¹} : I) : ℝ) ≤
      6 * ((sSup {q : I | q ∈ Set.Ioo (0 : I) 1 ∧ ∃ G : Finset (Set X),
        (∀ T ∈ (upperClosure H : Set (Set X)), ∃ S ∈ G, S ⊆ T) ∧
          ∑ S ∈ G, (q : ℝ) ^ S.ncard ≤ 2⁻¹} : I) : ℝ) * Real.logb 2 (2 * (r : ℝ)) := by
  sorry

end KahnKalai
