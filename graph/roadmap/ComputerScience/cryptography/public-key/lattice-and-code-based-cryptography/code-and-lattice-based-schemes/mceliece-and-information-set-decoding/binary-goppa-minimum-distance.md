# Minimum distance of separable binary Goppa codes

If the Goppa polynomial $g \in \mathbb{F}_{2^m}[X]$ of degree $t \ge 1$ is square-free and has no root in the support $L$, then the binary Goppa code $\Gamma(L, g)$ has minimum Hamming distance at least $2t + 1$.

Let $m \ge 1$, $t \ge 1$, and $1 \le n \le 2^m$. Let $L = (\alpha_1, \dots, \alpha_n)$ consist of distinct elements of $\mathbb{F}_{2^m}$, and let $g \in \mathbb{F}_{2^m}[X]$ be a monic polynomial of degree $t$ with $g(\alpha_i) \ne 0$ for all $1 \le i \le n$.

1. For arbitrary such $g$, every nonzero codeword $c \in \Gamma(L, g)$ satisfies $\mathrm{wt}_H(c) \ge t + 1$.
2. If in addition $g$ is square-free in $\mathbb{F}_{2^m}[X]$ (in particular, if $g$ is irreducible), then every nonzero codeword $c \in \Gamma(L, g)$ satisfies

$$
\mathrm{wt}_H(c) \ge 2t + 1.
$$

Consequently, $\Gamma(L, g)$ uniquely corrects every binary error pattern of Hamming weight at most $t$.

## Proof sketch

For a nonzero codeword $c \in \Gamma(L, g)$ with support $S = \{i : c_i = 1\}$, define the locator polynomial $\sigma_c(X) = \prod_{i \in S} (X - \alpha_i)$ of degree $w = |S| = \mathrm{wt}_H(c)$. Its formal derivative satisfies $\sigma_c'(X) / \sigma_c(X) = \sum_{i \in S} (X - \alpha_i)^{-1}$. Since $\gcd(g, \sigma_c) = 1$, the Goppa parity-check condition is equivalent to $g(X) \mid \sigma_c'(X)$. Because $\sigma_c$ has $w \ge 1$ distinct roots in $\mathbb{F}_{2^m}$, evaluating $\sigma_c'(\alpha_i) = \prod_{j \ne i} (\alpha_i - \alpha_j) \ne 0$ for each $i \in S$ shows $\sigma_c' \ne 0$; in characteristic $2$, every surviving monomial of $\sigma_c'(X)$ has even degree, so $\sigma_c'(X)$ is a perfect square in $\mathbb{F}_{2^m}[X]$. Since $g$ is square-free, $g \mid \sigma_c'$ implies $g^2 \mid \sigma_c'$. Hence $2t = \deg(g^2) \le \deg(\sigma_c') \le w - 1$, giving $w \ge 2t + 1$.

## Depends on

- [Binary Goppa codes](binary-goppa-codes.md)

## Proof depends on

- [Binary Goppa codes](binary-goppa-codes.md)

## Sources

- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland, 1977, Chapter 12, Section 3, Theorem 5.
- N. J. Patterson, "The algebraic decoding of Goppa codes", *IEEE Transactions on Information Theory* 21(2), 1975, Section I ([DOI 10.1109/tit.1975.1055350](https://doi.org/10.1109/tit.1975.1055350)).
