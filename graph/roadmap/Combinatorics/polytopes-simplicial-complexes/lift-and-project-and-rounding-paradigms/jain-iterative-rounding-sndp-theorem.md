# Jain's iterative rounding 2-approximation for survivable network design

Iteratively solving the survivable network design cut LP, fixing every edge with value at least $1/2$ to $\lceil x^*_e \rceil$ copies and removing it from the residual graph, deleting zero-valued edges, and updating the residual cut requirement produces a feasible network of cost at most twice the LP optimum.

Let $G = (V, E)$ be a finite undirected graph with nonnegative edge costs $c : E \to \mathbb{R}_{\ge 0}$, positive integer edge capacities $u : E \to \mathbb{Z}_{\ge 1}$, and pairwise connectivity requirements $r_{a b} \in \mathbb{Z}_{\ge 0}$ ($a, b \in V$) defining the skew-supermodular function $f(S) = \max \{ r_{a b} : a \in S,\; b \notin S \}$ (with $\max \emptyset = 0$, assuming the problem is feasible).

Consider **Jain's iterative rounding algorithm**: initialize $F = \emptyset$ and residual requirement $f' = f$; while $f' \not\le 0$:

1. Compute an optimal extreme point $x^*$ of the current residual cut LP (via the ellipsoid method with a minimum-cut separation oracle).

2. Delete every edge $e$ with $x^*_e = 0$.

3. For every edge $e$ with $x^*_e \ge 1/2$, fix $x_e = \lceil x^*_e \rceil$ permanently by adding $\lceil x^*_e \rceil$ copies of $e$ to $F$, removing $e$ from the residual graph, and updating $f'(S) \leftarrow f'(S) - \lceil x^*_e \rceil$ for every cut $S$ crossed by $e$.

Then the algorithm terminates in at most $|E|$ iterations and returns an integral feasible solution $F$ satisfying

$$
c(F) \le 2 \, \mathrm{OPT}_{\mathrm{LP}} \le 2 \, \mathrm{OPT}_{\mathrm{IP}}.
$$

## Proof idea

First note that pairwise connectivity requirements $f(S) = \max_{a \in S, b \notin S} r_{ab}$ are skew-supermodular (if $f(A) = r_{ab}$ with $a \in A, b \notin A$ and $f(B) = r_{cd}$ with $c \in B, d \notin B$, checking which of $A \cap B, A \cup B, A \setminus B, B \setminus A$ separate $\{a, b\}$ and $\{c, d\}$ yields one of the two inequalities), and for any integral edge multiset $H_0$, subtracting its cut function $S \mapsto |H_0 \cap \delta(S)|$ (both submodular and posimodular) preserves skew-supermodularity, so every residual requirement $f''$ remains integer-valued and skew-supermodular. Proceed by induction on the number of remaining edges: if $f' \le 0$ initially, $F = \emptyset$ has cost $0$. Otherwise, let $x^*$ be an optimal extreme point of the first LP, and let $H = \{ e \in E : x^*_e \ge 1/2 \}$ (nonempty by Jain's extreme-point $1/2$-edge lemma, so each round removes at least one edge and at most $|E|$ iterations occur). Since $u_e \in \mathbb{Z}_{\ge 1}$, $\lceil x^*_e \rceil \le u_e$ is feasible, and $x^*_e \ge 1/2$ implies $\lceil x^*_e \rceil \le 2 x^*_e$. Thus the fixed-edge cost $c(H) = \sum_{e \in H} c_e \lceil x^*_e \rceil$ is at most $2 \sum_{e \in H} c_e x^*_e$. Moreover, the restriction $x^*|_{E \setminus H}$ is feasible for the residual LP with requirement $f''(S) = f'(S) - \sum_{e \in H \cap \delta(S)} \lceil x^*_e \rceil$, so $\mathrm{OPT}_{\mathrm{LP}}(f'') \le \sum_{e \notin H} c_e x^*_e$. By the induction hypothesis on the residual instance, the remaining rounded solution $F''$ satisfies $c(F'') \le 2 \, \mathrm{OPT}_{\mathrm{LP}}(f'')$, whence

$$
c(F) = c(H) + c(F'') \le 2 \sum_{e \in H} c_e x^*_e + 2 \sum_{e \notin H} c_e x^*_e = 2 \, \mathrm{OPT}_{\mathrm{LP}}.
$$

## Depends on

- [Pairwise connectivity requirement](survivable-network-design/pairwise-requirement.md)
- [Skew-supermodular requirement function](survivable-network-design/is-skew-supermodular.md)
- [Residual requirement of an edge multiset](survivable-network-design/residual-requirement.md)
- [Solutions of the survivable network design problem](survivable-network-design/is-solution.md)
- [Optimal value of the survivable network design problem](survivable-network-design/optimal-value.md)
- [Solutions of the cut-covering linear relaxation](survivable-network-design/is-lp-solution.md)
- [Optimal value of the cut-covering linear relaxation](survivable-network-design/lp-optimal-value.md)
- [Jain's extreme-point 1/2-edge lemma for survivable network design](jain-half-integrality-lemma.md)

## Proof depends on

- [Symmetric pairwise requirements are skew-supermodular](survivable-network-design/is-skew-supermodular-pairwise-requirement.md)
- [Residual requirements stay skew-supermodular](survivable-network-design/is-skew-supermodular-residual-requirement.md)
- [The cut-covering relaxation bounds the survivable network design optimum](survivable-network-design/lp-optimal-value-le-optimal-value.md)
- [Jain's extreme-point 1/2-edge lemma for survivable network design](jain-half-integrality-lemma.md)
- [A linear program attaining its minimum attains it at a basic point](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/basic-feasible-solutions/exists-basic-optimal.md)

## Sources

- K. Jain, "A factor 2 approximation algorithm for the generalized Steiner network problem", *Combinatorica* 21(1) (2001), 39–60, <https://doi.org/10.1007/s004930170004>
- L. C. Lau, R. Ravi, and M. Singh, *Iterative Methods in Combinatorial Optimization*, Cambridge University Press, 2011, Ch. 10 (§10.2), <https://doi.org/10.1017/CBO9780511977152>
- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, Ch. 11 (§11.3), <https://doi.org/10.1017/CBO9780511921735>
