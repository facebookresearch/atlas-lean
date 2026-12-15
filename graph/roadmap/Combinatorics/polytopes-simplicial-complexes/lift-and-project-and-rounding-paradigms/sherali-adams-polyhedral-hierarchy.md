# Sherali–Adams polyhedral lift-and-project hierarchy

For a $0/1$ polytope relaxation $P \subseteq [0, 1]^n$, the level-$t$ Sherali–Adams operator multiplies every defining inequality by nonnegative products of up to $t$ variables and their complements, linearizes multilinear monomials using lifted variables $y_I$, and projects back to $\mathbb{R}^n$.

Let $n \ge 1$, let $K \subseteq [0, 1]^n$ be the polytope defined by $a_\ell^\top x \le b_\ell$ ($\ell = 1, \dots, m$) given by $m$ linear inequalities (including $0 \le x_i \le 1$), and let $t \in \{0, 1, \dots, n\}$.

1. For every pair of disjoint subsets $J, H \subseteq \{1, \dots, n\}$ with $|J \cup H| \le t$, form the polynomial inequalities

$$
(b_\ell - a_\ell^\top x) \prod_{i \in J} x_i \prod_{j \in H} (1 - x_j) \ge 0 \qquad (\ell = 1, \dots, m),
$$

together with $\prod_{i \in J} x_i \prod_{j \in H} (1 - x_j) \ge 0$ for $|J \cup H| \le t + 1$.

2. Expand each product, reduce every power $x_i^k \mapsto x_i$ ($k \ge 1$) using the $0/1$ identity $x_i^2 = x_i$, and replace each square-free monomial $\prod_{i \in I} x_i$ ($|I| \le t + 1$) by a real variable $y_I$ with $y_\emptyset = 1$.
3. The **level-$t$ lifted Sherali–Adams polytope** $\widetilde{\mathrm{SA}}_t(K)$ is the set of vectors $y = (y_I)_{|I| \le t + 1}$ satisfying all resulting linear inequalities, and its projection onto the singleton variables is the **level-$t$ Sherali–Adams relaxation**

$$
\mathrm{SA}_t(K) = \bigl\{ (y_{\{1\}}, \dots, y_{\{n\}}) \in \mathbb{R}^n : y \in \widetilde{\mathrm{SA}}_t(K) \bigr\}.
$$

## Depends on

- [Extended formulations and extension complexity](../../../ComputerScience/algorithm-design-and-optimization/approximation-algorithms/extended-formulations-and-extension-complexity/extended-formulation.md)
- [Sherali-Adams proof system](../../../Logic/proof-theory/algebraic-and-semialgebraic-proof-systems/semialgebraic-proof-systems/sherali-adams-proof-system.md)

## Proof depends on

None.

## Sources

- H. D. Sherali and W. P. Adams, "A hierarchy of relaxations between the continuous and convex hull representations for zero-one programming problems", *SIAM Journal on Discrete Mathematics* 3(3) (1990), 411–430, §2, <https://doi.org/10.1137/0403036>
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in Mathematics 271, Springer, 2014, Ch. 10, <https://doi.org/10.1007/978-3-319-11008-0>
