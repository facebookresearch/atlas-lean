# Chen–Dai–Du–Teng: Arrow–Debreu equilibria with additively separable PLC utilities are PPAD-complete

Finding an $n^{-13}$-approximate equilibrium, in the sense of exact individual optimality and approximate clearing, of a strongly connected exchange market with additively separable piecewise-linear concave utilities and $n$ goods is PPAD-complete, even under strong sparsity restrictions.

**Theorem (Chen, Dai, Du and Teng, 2009).** An exchange market has traders $T_1, \dots, T_m$ and divisible goods $G_1, \dots, G_n$; trader $T_i$ has a rational endowment $w_i \in \mathbb Q_{\ge 0}^{n}$ and an *additively separable piecewise-linear concave* (PLC) utility $u_i(x) = \sum_{j} r_{i,j}(x_j)$, where each $r_{i,j}$ is continuous with $r_{i,j}(0) = 0$ and is given by finitely many rational breakpoints $0 < a_1 < \dots < a_t$ and slopes $\theta_0 > \theta_1 > \dots > \theta_t \ge 0$ (slope $\theta_k$ on $[a_k, a_{k+1}]$, with $a_0 = 0$ and $a_{t+1} = \infty$); $r_{i,j}$ is *strictly monotone* if $\theta_t > 0$. A price vector $p \in \mathbb R_{\ge 0}^{n} \setminus \{0\}$ is *normalized* if its smallest nonzero entry equals $1$, and $\mathrm{OPT}(i, p)$ is the set of bundles $x \ge 0$ maximizing $u_i$ subject to $x \cdot p \le w_i \cdot p$. For $\epsilon \ge 0$, a normalized $p$ is an *$\epsilon$-approximate market equilibrium* if there is an allocation $(x_i)_{i \le m}$ with $x_i \in \mathrm{OPT}(i, p)$ for every $i$ and, for every good $j$,

$$
\Bigl| \sum_{i} x_{i,j} - \sum_{i} w_{i,j} \Bigr| \le \epsilon \sum_{i} w_{i,j} .
$$

The *economy graph* has an arc $T_i \to T_k$ when $T_i$ owns a good $G_j$ ($w_{i,j} > 0$) for which $r_{k,j}$ is strictly monotone; the market is *strongly connected* if this graph is. Every strongly connected market with rational data has an exact equilibrium with rational prices of bit length polynomial in the input size. Let *Sparse Market* be the search problem whose input is a strongly connected market in which every $r_{i,j}$ is either identically $0$ or has at most two linear pieces with all slopes in $[1, 27]$, every trader owns at most $23$ goods and is interested in at most $23$ goods, and whose output is an $n^{-13}$-approximate market equilibrium, $n$ being the number of goods. Then Sparse Market is $\mathrm{PPAD}$-complete. In particular, computing an exact equilibrium of such markets is $\mathrm{PPAD}$-hard, and the problem has no fully polynomial-time approximation scheme unless every problem in $\mathrm{PPAD}$ is solvable in polynomial time.

## Expansion

Hardness reduces Sparse Bimatrix, the problem of finding an $n^{-6}$-well-supported Nash equilibrium of an $n \times n$ normalized two-player game whose rows and columns each have at most $10$ nonzero entries, which Chen, Deng and Teng proved $\mathrm{PPAD}$-complete. The construction starts from a price-regulating market on $2n + 2$ goods, whose approximate equilibria keep the normalized prices of the first $2n$ goods in a fixed range, and adds traders whose two-piece utilities, with breakpoints determined by the payoff matrices, implement the best-response conditions. From an $n^{-13}$-approximate equilibrium $p$ one reads off $x'_k = p_k - 1$ and $y'_k = p_{n+k} - 1$ for $k \le n$ and normalizes them to probability vectors $(x, y)$, which form an $n^{-6}$-well-supported Nash equilibrium. Membership in $\mathrm{PPAD}$ is argued through a Lipschitz continuous map whose fixed points are the market equilibria, reducing approximate equilibrium to an approximate fixed point.

Key unstated prerequisites needed before this node is ready for formalization:

- Exchange markets with additively separable PLC utilities, normalized prices, optimal bundles and the approximate-clearing notion above.
- Existence and rationality of equilibria of strongly connected PLC markets.
- The $\mathrm{PPAD}$-completeness of Sparse Bimatrix and of discrete fixed-point problems for Lipschitz maps.
- The price-regulating market and the gadget lemmas of the reduction.

## Depends on

- [Arrow–Debreu exchange market and competitive equilibrium](../exchange-economies/arrow-debreu-exchange-market-and-competitive-equilibrium.md)
- [Fisher and Arrow–Debreu markets with separable piecewise-linear concave utilities](../../../Economics/general-equilibrium/computational-market-equilibrium/markets-with-separable-piecewise-linear-concave-utilities/splc-fisher-and-arrow-debreu-markets.md)

## Proof depends on

- [Arrow–Debreu exchange market and competitive equilibrium](../exchange-economies/arrow-debreu-exchange-market-and-competitive-equilibrium.md)
- [Fisher and Arrow–Debreu markets with separable piecewise-linear concave utilities](../../../Economics/general-equilibrium/computational-market-equilibrium/markets-with-separable-piecewise-linear-concave-utilities/splc-fisher-and-arrow-debreu-markets.md)
- [Computing a Nash equilibrium of a two-player game is PPAD-complete](../../noncooperative-games/nash-s-theorem/complexity-of-nash-equilibria-ppad-and-cls/two-player-nash-ppad-complete.md)

## Sources

- Xi Chen, Decheng Dai, Ye Du and Shang-Hua Teng, "Settling the complexity of Arrow–Debreu equilibria in markets with additively separable utilities", *Proceedings of the 50th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2009)*, IEEE, 2009, 273–282, [https://doi.org/10.1109/FOCS.2009.29](https://doi.org/10.1109/FOCS.2009.29) (main theorem).
- Xi Chen, Decheng Dai, Ye Du and Shang-Hua Teng, "Settling the complexity of Arrow–Debreu equilibria in markets with additively separable utilities", [arXiv:0904.0644v1](https://arxiv.org/abs/0904.0644v1) (Section 2: Definitions 1 to 10, Theorem 1 for Sparse Bimatrix, Theorem 2 for existence and rationality, and the problem Sparse Market with its membership argument; Theorem 3, the main theorem; Section 4.2 and Theorem 4 for recovering the well-supported equilibrium; numbering may differ in the proceedings version).
