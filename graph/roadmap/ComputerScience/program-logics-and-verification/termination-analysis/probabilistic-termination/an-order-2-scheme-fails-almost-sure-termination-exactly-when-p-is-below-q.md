# An order-2 recursion scheme fails to terminate almost surely exactly when one polynomial falls below another

For polynomials $P, Q$ in $x_1, \ldots, x_k$ with non-negative integer coefficients there is an order-$2$ [probabilistic higher-order recursion scheme](probabilistic-higher-order-recursion-schemes.md) $\mathcal G^2_{P,Q}$, computable from $P$ and $Q$, whose termination probability is less than $1$ if and only if $P(n_1, \ldots, n_k) < Q(n_1, \ldots, n_k)$ for some $n_1, \ldots, n_k \in \mathbb N$.

## Depends on

- [Probabilistic higher-order recursion schemes](probabilistic-higher-order-recursion-schemes.md)

## Proof depends on

None.

## Expansion

- Prove that the order-$1$ scheme with rules $S = F\,\mathtt e$ and $F\,x = x \oplus_p F(F\,x)$ terminates with probability $p / (1 - p)$ if $p < \frac12$ and with probability $1$ if $p \ge \frac12$ (Kobayashi, Dal Lago and Grellois, Example 2.1).
- Prove that the termination probability of the scheme with rules $S = F\,\mathtt e$ and $F\,x = x \oplus_p F(F\,x)$ is the least solution in $[0, 1]$ of $r = p + (1 - p) r^2$ (Kobayashi, Dal Lago and Grellois, Examples 2.1 and 4.3).

## Sources

- N. Kobayashi, U. Dal Lago and C. Grellois, "On the Termination Problem for Probabilistic Higher-Order Recursive Programs", *Logical Methods in Computer Science* 16(4), 2020, Article 2, doi:10.23638/LMCS-16(4:2)2020; read as arXiv:1811.02133v5, <https://arxiv.org/abs/1811.02133v5>: Examples 2.1 and 4.3, Sections 3.1 and 3.2 with Figure 3, Theorem 3.2.
