# Lasserre moment semidefinite relaxation hierarchy

The level-$t$ Lasserre relaxation ($t \in \{0, \dots, n\}$) of a $0/1$ constraint system requires positive semidefiniteness of the moment matrix indexed by subsets of size at most $t + 1$ and of each linear constraint's localizing matrix indexed by subsets of size at most $t$.

Let $n \ge 1$, let $K \subseteq [0, 1]^n$ be defined by linear inequalities $g_\ell(x) = b_\ell - a_\ell^\top x \ge 0$ ($\ell = 1, \dots, m$, including $0 \le x_i \le 1$), and let $t \in \{0, 1, \dots, n\}$. Write $\mathcal{P}_k = \{ I \subseteq \{1, \dots, n\} : |I| \le k \}$.

1. For a real vector $y = (y_I)_{I \in \mathcal{P}_{2t+2}}$ with $y_\emptyset = 1$, the **order-$(t+1)$ truncated moment matrix** $M_{t+1}(y)$ indexed by $\mathcal{P}_{t+1} \times \mathcal{P}_{t+1}$ has entries

$$
\bigl(M_{t+1}(y)\bigr)_{I, J} = y_{I \cup J} \qquad (I, J \in \mathcal{P}_{t+1}).
$$

2. For each affine constraint $g_\ell(x) = b_\ell - \sum_{k=1}^n a_{\ell k} x_k \ge 0$, the **order-$t$ shifted localizing matrix** $M_t(g_\ell * y)$ indexed by $\mathcal{P}_t \times \mathcal{P}_t$ has entries

$$
\bigl(M_t(g_\ell * y)\bigr)_{I, J} = b_\ell y_{I \cup J} - \sum_{k=1}^n a_{\ell k} y_{I \cup J \cup \{k\}} \qquad (I, J \in \mathcal{P}_t).
$$

3. Following Laurent's indexing $Q_t(K)$ for $0/1$ linear systems, the **level-$t$ Lasserre SDP relaxation** is the projection onto singleton coordinates:

$$
\mathrm{Las}_t(K) = \bigl\{ (y_{\{1\}}, \dots, y_{\{n\}}) \in \mathbb{R}^n : y_\emptyset = 1,\; M_{t+1}(y) \succeq 0,\; M_t(g_\ell * y) \succeq 0 \; (\ell = 1, \dots, m) \bigr\}.
$$

## Depends on

- [Extended formulations and extension complexity](../../../ComputerScience/algorithm-design-and-optimization/approximation-algorithms/extended-formulations-and-extension-complexity/extended-formulation.md)
- [Sums-of-Squares proof system](../../../Logic/proof-theory/algebraic-and-semialgebraic-proof-systems/sums-of-squares-proof-system.md)

## Proof depends on

None.

## Sources

- J. B. Lasserre, "Global optimization with polynomials and the problem of moments", *SIAM Journal on Optimization* 11(3) (2001), 796–817, <https://doi.org/10.1137/S1052623400366802>
- M. Laurent, "A comparison of the Sherali–Adams, Lovász–Schrijver, and Lasserre relaxations for 0-1 programming", *Mathematics of Operations Research* 28(3) (2003), 470–496, §3.3 (eq. 22), <https://doi.org/10.1287/moor.28.3.470.16391>
