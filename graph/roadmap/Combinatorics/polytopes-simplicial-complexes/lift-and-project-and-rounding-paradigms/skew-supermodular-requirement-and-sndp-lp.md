# Skew-supermodular requirements and the survivable network design LP

A skew-supermodular set function models edge-connectivity cut demands that remain closed under subtracting any fixed integral edge set, giving the canonical cut-covering linear relaxation of the survivable network design problem.

Let $G = (V, E)$ be an undirected multigraph with a finite edge set $E$, each edge having two endpoints in $V$ (loops and parallel edges allowed), with edge costs $c : E \to \mathbb{R}$ and integer edge capacities $u : E \to \mathbb{Z}$. For a finite set $S \subseteq V$, $\delta(S)$ is the set of edges with exactly one endpoint in $S$, and $x(\delta(S)) = \sum_{e \in \delta(S)} x_e$.

1. For finite $V$, a function $f : 2^V \to \mathbb{Z}$ is **skew-supermodular** (or **weakly supermodular**) if $f(\emptyset) = f(V) = 0$ and for every pair of subsets $A, B \subseteq V$, at least one of the following two inequalities holds:

$$
f(A) + f(B) \le f(A \cup B) + f(A \cap B), \qquad f(A) + f(B) \le f(A \setminus B) + f(B \setminus A).
$$

For finite $V$, the **pairwise connectivity requirement** of demands $r_{ab} \in \mathbb{Z}_{\ge 0}$ ($a, b \in V$) is $f(S) = \max \{ r_{ab} : a \in S,\; b \notin S \}$ (with $\max \emptyset = 0$ for $S \in \{\emptyset, V\}$); it is skew-supermodular when the demands are symmetric, $r_{ab} = r_{ba}$ for all $a, b \in V$. For a function $f$ assigning an integer $f(S)$ to each finite $S \subseteq V$ and an edge multiset $F$, the **residual requirement** is $f_F(S) = f(S) - |F \cap \delta(S)|$, where $|F \cap \delta(S)|$ counts the elements of $F$ in $\delta(S)$ with multiplicity; for finite $V$, if $f$ is skew-supermodular, then so is $f_F$.

2. For a function $f$ assigning an integer $f(S)$ to each finite $S \subseteq V$, the **survivable network design problem (SNDP)** asks for a minimum-cost integer vector $x \in \mathbb{Z}^E$ with $0 \le x_e \le u_e$ meeting every cut requirement $x(\delta(S)) \ge f(S)$ (finite $S \subseteq V$); its optimal value is the infimum of $\sum_{e \in E} c_e x_e$ over these vectors, $+\infty$ when there is none. Its **cut-covering LP relaxation** is

$$
\min \; \sum_{e \in E} c_e x_e \quad \text{subject to} \quad x(\delta(S)) \ge f(S) \; (\text{finite } S \subseteq V), \quad 0 \le x_e \le u_e \; (\forall e \in E),
$$

over real vectors $x \in \mathbb{R}^E$, with its optimal value defined in the same way; it is at most the optimal value of the SNDP.

## Depends on

- [Proper requirement function](../../../ComputerScience/algorithm-design-and-optimization/approximation-algorithms/primal-dual-method-for-constrained-forests/is-proper.md)

## Proof depends on

None.

## Sources

- K. Jain, "A factor 2 approximation algorithm for the generalized Steiner network problem", *Combinatorica* 21(1) (2001), 39–60, §2, <https://doi.org/10.1007/s004930170004>
- L. C. Lau, R. Ravi, and M. Singh, *Iterative Methods in Combinatorial Optimization*, Cambridge University Press, 2011, §10.1–10.2, <https://doi.org/10.1017/CBO9780511977152>; the capacities $u_e$ generalise its linear program (§10.1.1), which takes $0 \le x_e \le 1$, and its skew supermodularity (Definition 2.3.10) has no condition $f(\emptyset) = f(V) = 0$.
- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, numbering of the electronic edition on the authors' website, §11.3 (pp. 297–300): the integer program (p. 297), the linear program (11.17), Definition 11.19 and Lemma 11.20 (p. 298), and Lemma 11.23 (pp. 299–300), with costs $c_e \ge 0$ and $0 \le x_e \le 1$, <https://www.designofapproxalgs.com/book.pdf>
