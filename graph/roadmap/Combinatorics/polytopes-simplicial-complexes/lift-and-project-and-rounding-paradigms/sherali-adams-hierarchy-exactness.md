# Monotonicity and exactness of the Sherali–Adams hierarchy

The Sherali–Adams relaxations of any polytope $K \subseteq [0, 1]^n$ form a nested descending chain of polytopes that always contain the $0/1$ integer hull and coincide with it by level $n$, with polynomial-size linear extended formulations at every fixed level $t$.

Let $n \ge 1$ and let $K \subseteq [0, 1]^n$ be the polytope defined by $a_\ell^\top x \le b_\ell$ ($\ell = 1, \dots, m$), with $0/1$ integer hull $K_I = \operatorname{conv}(K \cap \{0, 1\}^n)$. Then:

1. (**Valid nested relaxations**)

$$
K = \mathrm{SA}_0(K) \supseteq \mathrm{SA}_1(K) \supseteq \cdots \supseteq \mathrm{SA}_n(K) = K_I.
$$

2. (**Local distribution interpretation**) For every $t \in \{0, \dots, n\}$, every vector $y \in \widetilde{\mathrm{SA}}_t(K)$ induces, on each subset $U \subseteq \{1, \dots, n\}$ of size $|U| \le t + 1$, a probability distribution over $\{0, 1\}^U$ whose marginals agree across overlapping subsets and such that conditioning on any assignment to $U$ of size at most $t$ yields conditional expectations satisfying $a_\ell^\top x \le b_\ell$.
3. (**Extended formulation size**) At level $t$, $\widetilde{\mathrm{SA}}_t(K)$ is defined by $\sum_{k=0}^{t+1} \binom{n}{k} = O(n^{t+1})$ variables and $O(m \, 3^t \binom{n}{t})$ linear inequalities, so optimizing any linear objective over $\mathrm{SA}_t(K)$ runs in time polynomial in $m$ and $n^t$ for fixed $t$.

## Proof idea

Validity $K_I \subseteq \mathrm{SA}_t(K)$ holds because every $x \in K \cap \{0, 1\}^n$ lifts to $y_I = \prod_{i \in I} x_i$, which satisfies $x_i^2 = x_i$ and every nonnegative junta product. Nesting $\mathrm{SA}_{t+1}(K) \subseteq \mathrm{SA}_t(K)$ holds because restricting $y$ to subsets of size $\le t + 1$ keeps every level-$t$ constraint. For exactness at level $n$, given $y \in \widetilde{\mathrm{SA}}_n(K)$ define for each $S \subseteq \{1, \dots, n\}$ the inclusion–exclusion weight $\lambda_S = \sum_{T : S \subseteq T} (-1)^{|T \setminus S|} y_T$, which equals the linearized value of $\prod_{i \in S} x_i \prod_{j \notin S} (1 - x_j) \ge 0$. Möbius inversion shows $\sum_S \lambda_S = y_\emptyset = 1$ and $\sum_{S \ni i} \lambda_S = y_{\{i\}}$. Moreover, if $\lambda_S > 0$, then for every $\ell \in \{1, \dots, m\}$ the level-$n$ constraint $(b_\ell - a_\ell^\top \chi^S) \lambda_S \ge 0$ forces $\chi^S \in K$, writing $(y_{\{1\}}, \dots, y_{\{n\}}) = \sum_S \lambda_S \chi^S \in K_I$.

## Depends on

- [Sherali–Adams polyhedral lift-and-project hierarchy](sherali-adams-polyhedral-hierarchy.md)

## Proof depends on

- [Sherali–Adams polyhedral lift-and-project hierarchy](sherali-adams-polyhedral-hierarchy.md)
- [Sherali-Adams proof system](../../../Logic/proof-theory/proof-complexity/algebraic-and-semialgebraic-proof-systems/semialgebraic-proof-systems/sherali-adams-proof-system.md)

## Sources

- H. D. Sherali and W. P. Adams, "A hierarchy of relaxations between the continuous and convex hull representations for zero-one programming problems", *SIAM Journal on Discrete Mathematics* 3(3) (1990), 411–430 (§2–3), <https://doi.org/10.1137/0403036>
- M. Laurent, "A comparison of the Sherali–Adams, Lovász–Schrijver, and Lasserre relaxations for 0-1 programming", *Mathematics of Operations Research* 28(3) (2003), 470–496 (§3), <https://doi.org/10.1287/moor.28.3.470.16391>
