# Jain's extreme-point 1/2-edge lemma for survivable network design

Every nonzero extreme point of the survivable network design cut LP with an integer skew-supermodular requirement function has at least one edge variable with value at least $1/2$.

Let $G = (V, E)$ be a finite undirected graph with $E \ne \emptyset$, integer capacities $u : E \to \mathbb{Z}_{\ge 1}$, and an integer skew-supermodular requirement function $f : 2^V \to \mathbb{Z}$. Let $x$ be any extreme point of the survivable network design LP

$$
\bigl\{ x \in \mathbb{R}^E : x(\delta(S)) \ge f(S) \; (\forall S \subseteq V),\; 0 \le x_e \le u_e \; (\forall e \in E) \bigr\}
$$

such that $x \ne 0$. Then there exists at least one edge $e \in E$ with

$$
x_e \ge \frac{1}{2}.
$$

## Proof idea

Delete all edges with $x_e = 0$, and suppose for contradiction that $0 < x_e < 1/2$ for every surviving edge $e \in E$ (so no upper bound $x_e \le u_e$ is tight, since $u_e \ge 1$). By the laminar basis uncrossing lemma, there is a laminar family $\mathcal{L}$ of tight cuts with $|\mathcal{L}| = |E|$ and linearly independent cut vectors $\chi^{\delta(S)}$ ($S \in \mathcal{L}$). Assign $2$ tokens to each surviving edge $e \in E$ ($1$ token to each of its two endpoints), for a total supply of $2 |E| = 2 |\mathcal{L}|$ tokens. Give each endpoint token to the smallest set $S \in \mathcal{L}$ containing that endpoint (if any). By bottom-up induction on the laminar forest of $\mathcal{L}$, prove that every subtree rooted at $S \in \mathcal{L}$ collects at least $2$ tokens for each proper descendant plus at least $3$ tokens for $S$ itself: for a leaf $S \in \mathcal{L}$, $f(S) = x(\delta(S)) \ge 1$ and $x_e < 1/2$ force $|\delta(S)| \ge 3$ endpoints in $S$; for an internal node $S$ with children $C_1, \dots, C_k$, linear independence of $\chi^{\delta(S)}$ from $\sum_i \chi^{\delta(C_i)}$ and integrality of $f(S) - \sum_i f(C_i)$ force either an extra endpoint in $S \setminus \bigcup_i C_i$ or enough excess tokens from children to keep a surplus of $3$ at $S$. Summing over the roots of $\mathcal{L}$ requires strictly more than $2 |\mathcal{L}| = 2 |E|$ tokens, a contradiction.

## Depends on

- [Skew-supermodular requirement function](survivable-network-design/is-skew-supermodular.md)
- [Solutions of the cut-covering linear relaxation](survivable-network-design/is-lp-solution.md)
- [Laminar basis uncrossing lemma for survivable network design](laminar-basis-uncrossing-lemma.md)

## Proof depends on

- [Laminar basis uncrossing lemma for survivable network design](laminar-basis-uncrossing-lemma.md)

## Sources

- K. Jain, "A factor 2 approximation algorithm for the generalized Steiner network problem", *Combinatorica* 21(1) (2001), 39–60 (§3), <https://doi.org/10.1007/s004930170004>
- L. C. Lau, R. Ravi, and M. Singh, *Iterative Methods in Combinatorial Optimization*, Cambridge University Press, 2011, Ch. 10 (§10.2), <https://doi.org/10.1017/CBO9780511977152>
- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, Ch. 11 (§11.3), <https://doi.org/10.1017/CBO9780511921735>
