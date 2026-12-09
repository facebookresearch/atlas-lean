# Skew-supermodular requirements and the survivable network design LP

A skew-supermodular set function models edge-connectivity cut demands that remain closed under subtracting any fixed integral edge set, giving the canonical cut-covering linear relaxation of the survivable network design problem.

Let $G = (V, E)$ be a finite undirected multigraph with nonnegative edge costs $c : E \to \mathbb{R}_{\ge 0}$ and integer edge capacities $u : E \to \mathbb{Z}_{\ge 1}$.

1. A function $f : 2^V \to \mathbb{Z}$ is **skew-supermodular** (or **weakly supermodular**) if $f(\emptyset) = f(V) = 0$ and for every pair of subsets $A, B \subseteq V$, at least one of the following two inequalities holds:

$$
f(A) + f(B) \le f(A \cup B) + f(A \cap B), \qquad f(A) + f(B) \le f(A \setminus B) + f(B \setminus A).
$$

A **pairwise connectivity requirement** is defined from symmetric demands $r_{ab} = r_{ba} \in \mathbb{Z}_{\ge 0}$ by $f(S) = \max \{ r_{ab} : a \in S,\; b \notin S \}$ (with $\max \emptyset = 0$ for $S \in \{\emptyset, V\}$), and for an edge multiset $F$ its **residual requirement** is $f_F(S) = f(S) - |F \cap \delta(S)|$.

2. The **survivable network design problem (SNDP)** asks for a minimum-cost integer vector $x \in \mathbb{Z}^E$ with $0 \le x_e \le u_e$ meeting every cut requirement $x(\delta(S)) \ge f(S)$ ($S \subseteq V$). Its **cut-covering LP relaxation** is

$$
\min \; \sum_{e \in E} c_e x_e \quad \text{subject to} \quad x(\delta(S)) \ge f(S) \; (\forall S \subseteq V), \quad 0 \le x_e \le u_e \; (\forall e \in E).
$$

## Depends on

- [Proper requirement function](../../../ComputerScience/approximation-algorithms/primal-dual-method-for-constrained-forests/is-proper.md)

## Proof depends on

None.

## Sources

- K. Jain, "A factor 2 approximation algorithm for the generalized Steiner network problem", *Combinatorica* 21(1) (2001), 39–60, §2, <https://doi.org/10.1007/s004930170004>
- L. C. Lau, R. Ravi, and M. Singh, *Iterative Methods in Combinatorial Optimization*, Cambridge University Press, 2011, §10.1–10.2, <https://doi.org/10.1017/CBO9780511977152>
