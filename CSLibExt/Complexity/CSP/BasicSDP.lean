/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.CSP.Payoff
public import Mathlib.Algebra.Order.Interval.Set.Instances
public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The basic SDP relaxation of a generalized CSP

For an instance of a generalized CSP with payoff functions (`PayoffInstance`), a candidate
solution of the basic semidefinite programming relaxation consists of a vector $b_{v,a}$ for each
variable $v$ and label $a$, a vector $b_0$, and for each constraint a local distribution on the
labels of its $k$ positions. It is feasible when, on each constraint of positive probability, the
inner products of the vectors at two positions are the probabilities that the local distribution
gives the two labels, $\langle b_{v,a}, b_0 \rangle = \|b_{v,a}\|^2$ for all $v$ and $a$, and $b_0$
is a unit vector. Its objective is the expected payoff of the local distributions. The objective
is at most $1$ (`sdpObjective_le_one`), so a feasible solution with objective $1$ is optimal, and
the optimal value of the relaxation is then $1$.

For a predicate $P \subseteq [q]^k$, `predicatePayoff P` is the payoff family of $P$-CSP: its
single payoff is the indicator of $P$. A `PayoffInstance V (predicatePayoff P)` is a probability
distribution on ordered $k$-tuples of variables, which may repeat, each paired with the single
payoff index. The instances of $P$-CSP in Bhangale, Khot and Minzer apply each payoff to $k$
distinct variables (journal version, Definition 2.7 and Figure 2.2): they are the case of a
`PayoffInstance` whose constraints of positive probability have injective scopes.

Local distributions here are indexed by the positions of a constraint, not by its variables. On a
constraint with $k$ distinct variables the two are the same, and the relaxation is the one that
Bhangale, Khot and Minzer state for one predicate (journal version, Figure 2.1). When a constraint
of positive probability repeats a variable at two positions, feasibility forces its local
distribution to give both positions the same label.

## References

* P. Raghavendra, "Optimal algorithms and inapproximability results for every CSP?", STOC
  (2008), read in the author's copy: Section 3.1, Definitions 3.1 and 3.2, for
  generalized CSPs.
* A. Bhangale, S. Khot, D. Minzer, "On approximability of satisfiable k-CSPs: I",
  computational complexity 34 (2025), article 8 (the open-access version read): the relaxation
  for one predicate.
-/

@[expose] public section

namespace Cslib.Complexity.CSP

open scoped RealInnerProductSpace

open Classical in
/-- **Payoff family of P-CSP.** For a predicate $P \subseteq [q]^k$, the payoff family of $P$-CSP
has a single member, the indicator of $P$: it pays $1$ on $y \in P$ and $0$ on every other
$y \in [q]^k$.

Source: A. Bhangale, S. Khot, D. Minzer, "On approximability of satisfiable k-CSPs: I",
computational complexity 34 (2025), article 8, read in that open-access version:
Definition 2.7. -/
noncomputable def predicatePayoff {q k : ℕ} (P : Set (Fin k → Fin q)) :
    Unit → (Fin k → Fin q) → Set.Icc (0 : ℝ) 1 :=
  fun _ y ↦ if y ∈ P then 1 else 0

namespace PayoffInstance

variable {q k : ℕ} {V Λ : Type*} [NeZero q] [Fintype V] [Fintype Λ]
  {payoff : Λ → (Fin k → Fin q) → Set.Icc (0 : ℝ) 1}

open Classical in
/-- **Feasible solutions of the basic SDP relaxation.** Let $I$ be an instance of a generalized
CSP with payoff functions, on labels $[q]$ and a finite set $V$ of variables. A candidate solution
of its basic SDP relaxation consists of vectors $b_{v,a}$ ($v \in V$, $a \in [q]$) and $b_0$ in a
real inner product space and, for each constraint $c = (\lambda, (c_1, \dots, c_k))$, a
probability distribution $\mu_c$ on $[q]^k$, the labels of the $k$ positions of $c$. It is
feasible when

* $\langle b_{c_i, a}, b_{c_j, a'} \rangle = \Pr_{y \sim \mu_c}[y_i = a \wedge y_j = a']$ for every
  constraint $c$ of positive probability under $I$, all positions $i, j$ and all labels $a, a'$;
* $\langle b_{v,a}, b_0 \rangle = \|b_{v,a}\|^2$ for all $v \in V$ and $a \in [q]$;
* $\|b_0\| = 1$.

Sources:
- P. Raghavendra, *Optimal algorithms and inapproximability results for every CSP?*, STOC
  (2008), read in the author's copy: Section 3.1, Definitions 3.1 and 3.2, for
  generalized CSPs.
- A. Bhangale, S. Khot, D. Minzer, *On approximability of satisfiable k-CSPs: I*,
  computational complexity 34 (2025), article 8, read in that open-access version: Figure 2.1, for
  one predicate. -/
def IsBasicSDPSolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : PayoffInstance V payoff) (b : V → Fin q → E) (b₀ : E)
    (μ : Λ × (Fin k → V) → PMF (Fin k → Fin q)) : Prop :=
  (∀ c ∈ I.constraints.support, ∀ (i j : Fin k) (a a' : Fin q),
      ⟪b (c.2 i) a, b (c.2 j) a'⟫ = ∑ y with y i = a ∧ y j = a', (μ c y).toReal) ∧
    (∀ v a, ⟪b v a, b₀⟫ = ‖b v a‖ ^ 2) ∧ ‖b₀‖ = 1

/-- **Objective of the basic SDP relaxation.** Let $I$ be an instance of a generalized CSP with
payoff functions $P_\lambda$, on labels $[q]$, and let $\mu_c$ be a probability distribution on
$[q]^k$ for each constraint $c = (\lambda, (c_1, \dots, c_k))$. The objective of the basic SDP
relaxation is $\sum_c I(c) \sum_{y \in [q]^k} \mu_c(y) \, P_\lambda(y)$: the expected payoff
$P_\lambda(y)$ when $c$ is drawn from $I$ and $y$ from $\mu_c$.

Sources:
- P. Raghavendra, *Optimal algorithms and inapproximability results for every CSP?*, STOC
  (2008), read in the author's copy: Section 3.1, Definitions 3.1 and 3.2, for
  generalized CSPs.
- A. Bhangale, S. Khot, D. Minzer, *On approximability of satisfiable k-CSPs: I*,
  computational complexity 34 (2025), article 8, read in that open-access version: Figure 2.1, for
  one predicate. -/
noncomputable def sdpObjective (I : PayoffInstance V payoff)
    (μ : Λ × (Fin k → V) → PMF (Fin k → Fin q)) : ℝ :=
  ∑ c, (I.constraints c).toReal * ∑ y, (μ c y).toReal * (payoff c.1 y).val

-- The real masses of a probability mass function on a finite type sum to one. This is
-- `MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one`, kept as a private copy because
-- that module would bring Gaussian distributions and statistical models into this CSP module.
private theorem sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a, (p a).toReal = 1 := by
  have h : ∑ a, p a = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a, h, ENNReal.toReal_one]

/-- **The basic SDP objective is at most one.** For every instance of a generalized CSP with
payoff functions valued in $[0, 1]$ and every choice of local distributions, the objective of the
basic SDP relaxation is at most $1$.

Source: derived here, after the definitions of the relaxation in P. Raghavendra, *Optimal
algorithms and inapproximability results for every CSP?*, STOC (2008), read in the author's copy:
Section 3.1, Definitions 3.1 and 3.2, for generalized CSPs; and in A. Bhangale, S. Khot,
D. Minzer, *On approximability of satisfiable k-CSPs: I*, computational complexity 34 (2025),
article 8, read in that open-access version: Figure 2.1, for one predicate. -/
theorem sdpObjective_le_one (I : PayoffInstance V payoff)
    (μ : Λ × (Fin k → V) → PMF (Fin k → Fin q)) : I.sdpObjective μ ≤ 1 := by
  calc I.sdpObjective μ
      ≤ ∑ c, (I.constraints c).toReal * ∑ y, (μ c y).toReal * 1 := by
        refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (payoff c.1 y).2.2 ENNReal.toReal_nonneg
    _ = 1 := by simp only [mul_one, sum_toReal_eq_one]

end PayoffInstance

end Cslib.Complexity.CSP
