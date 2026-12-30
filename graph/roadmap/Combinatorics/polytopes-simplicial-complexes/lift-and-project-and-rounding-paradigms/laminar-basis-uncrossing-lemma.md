# Laminar basis uncrossing lemma for survivable network design

For any extreme point of the survivable network design cut LP whose surviving coordinates are strictly fractional, there exists a laminar family of tight cuts whose cut-incidence vectors form a basis of the row space of all tight cut constraints.

Let $G = (V, E)$ be a finite undirected graph with positive integer capacities $u \in \mathbb{Z}_{\ge 1}^E$, let $f : 2^V \to \mathbb{Z}$ be a skew-supermodular requirement function, and let $x$ be an extreme point of the survivable network design LP such that $0 < x_e < u_e$ for every $e \in E$. Let $\mathcal{F} = \{ S \subseteq V : x(\delta(S)) = f(S) \}$ be the family of tight cuts.

Then there exists a **laminar** subfamily $\mathcal{L} \subseteq \mathcal{F}$ (meaning that for all $A, B \in \mathcal{L}$, either $A \cap B = \emptyset$, $A \subseteq B$, or $B \subseteq A$) such that:

1. The cut-incidence vectors $\{ \chi^{\delta(S)} : S \in \mathcal{L} \}$ are linearly independent in $\mathbb{R}^E$.
2. The span of $\{ \chi^{\delta(S)} : S \in \mathcal{L} \}$ equals the span of $\{ \chi^{\delta(S)} : S \in \mathcal{F} \}$.
3. $|\mathcal{L}| = |E|$, and $x$ is the unique solution to the linear system $x(\delta(S)) = f(S)$ ($S \in \mathcal{L}$).

## Proof idea

First note the uncrossing property for tight sets $A, B \in \mathcal{F}$: because $x \ge 0$, the cut function $g(S) = x(\delta(S))$ is both submodular and posimodular:

$$
g(A) + g(B) \ge g(A \cup B) + g(A \cap B), \qquad g(A) + g(B) \ge g(A \setminus B) + g(B \setminus A).
$$

Using $x_e > 0$ on all surviving edges, equality in the first forces $\chi^{\delta(A)} + \chi^{\delta(B)}$ to equal $\chi^{\delta(A \cup B)} + \chi^{\delta(A \cap B)}$, and equality in the second forces $\chi^{\delta(A)} + \chi^{\delta(B)}$ to equal $\chi^{\delta(A \setminus B)} + \chi^{\delta(B \setminus A)}$. Combining with skew-supermodularity of $f$ implies that either $A \cup B, A \cap B \in \mathcal{F}$ with the first vector identity, or $A \setminus B, B \setminus A \in \mathcal{F}$ with the second. Choosing a maximal linearly independent laminar subfamily $\mathcal{L} \subseteq \mathcal{F}$, any $S \in \mathcal{F}$ whose vector is not in $\operatorname{span}(\mathcal{L})$ and that crosses the fewest sets of $\mathcal{L}$ can be uncrossed against a crossing $L \in \mathcal{L}$ to yield a tight set with strictly fewer crossings outside $\operatorname{span}(\mathcal{L})$, a contradiction. Since no bound $0 \le x_e \le u_e$ is tight, extremality of $x$ forces $|\mathcal{L}| = |E|$.

## Depends on

- [Skew-supermodular requirement function](survivable-network-design/is-skew-supermodular.md)
- [Solutions of the cut-covering linear relaxation](survivable-network-design/is-lp-solution.md)
- [Basic feasible points are the extreme points](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/basic-feasible-solutions/is-basic-pt-iff-mem-extreme-points.md)

## Proof depends on

- [Skew-supermodular requirement function](survivable-network-design/is-skew-supermodular.md)
- [Solutions of the cut-covering linear relaxation](survivable-network-design/is-lp-solution.md)
- [Basic feasible points are the extreme points](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/basic-feasible-solutions/is-basic-pt-iff-mem-extreme-points.md)

## Sources

- K. Jain, "A factor 2 approximation algorithm for the generalized Steiner network problem", *Combinatorica* 21(1) (2001), 39–60 (§3), <https://doi.org/10.1007/s004930170004>
- L. C. Lau, R. Ravi, and M. Singh, *Iterative Methods in Combinatorial Optimization*, Cambridge University Press, 2011, Ch. 10 (§10.2), <https://doi.org/10.1017/CBO9780511977152>
