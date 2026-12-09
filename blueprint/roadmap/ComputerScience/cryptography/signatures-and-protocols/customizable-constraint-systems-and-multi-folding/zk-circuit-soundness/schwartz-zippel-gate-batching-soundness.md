# Soundness of random linear combination batching of circuit constraints

Batching $L \ge 1$ polynomial gate constraints $C_0, \dots, C_{L-1}$ over a finite field $\mathbb{F}$ into a single constraint $\sum_{k=0}^{L-1} \alpha^k C_k(w) = 0$ with a fresh uniform challenge $\alpha \in \mathbb{F}$ has soundness error at most $(L - 1)/|\mathbb{F}|$.

Let $\mathbb{F}$ be a finite field, $L \ge 1$, and let $C_0, \dots, C_{L-1} \in \mathbb{F}[Z_1, \dots, Z_N]$ be circuit constraint polynomials evaluated on a committed assignment $z \in \mathbb{F}^N$ (or committed polynomial identities over a domain $H$, where each $C_k(X)$ must vanish identically on $H$). After the prover commits to $z$, the verifier samples a uniform random challenge $\alpha \in \mathbb{F}$ and checks the single batched constraint

$$
\sum_{k=0}^{L-1} \alpha^k C_k(z) = 0.
$$

**Theorem.**

1. **Completeness:** If $C_k(z) = 0$ for all $0 \le k < L$, then $\sum_{k=0}^{L-1} \alpha^k C_k(z) = 0$ holds with probability $1$ over $\alpha \in \mathbb{F}$.
2. **Soundness:** If there exists at least one index $k^* \in \{0, \dots, L - 1\}$ such that $C_{k^*}(z) \neq 0$, then

$$
\Pr_{\alpha \leftarrow \mathbb{F}}\left[\sum_{k=0}^{L-1} \alpha^k C_k(z) = 0\right] \le \frac{L - 1}{|\mathbb{F}|}.
$$

The same bound $(L - 1)/|\mathbb{F}|$ holds when batching $L$ vanishing-polynomial checks $C_k(X) \equiv 0 \pmod{Z_H(X)}$ into $\sum_{k=0}^{L-1} \alpha^k C_k(X) \equiv 0 \pmod{Z_H(X)}$ before invoking a single quotient or zero-check argument.

## Proof sketch

Fix $z \in \mathbb{F}^N$ and view $P(Y) = \sum_{k=0}^{L-1} C_k(z) Y^k$ as a univariate polynomial in $\mathbb{F}[Y]$ of degree at most $L - 1$. If some $C_{k^*}(z) \neq 0$, then $P(Y)$ is not the zero polynomial in $\mathbb{F}[Y]$. Because $\mathbb{F}$ is a field (hence an integral domain), a nonzero univariate polynomial of degree at most $L - 1$ has at most $L - 1$ roots in $\mathbb{F}$. Hence a uniform $\alpha \in \mathbb{F}$ satisfies $P(\alpha) = 0$ with probability at most $(L - 1)/|\mathbb{F}|$. In the polynomial-identity case, evaluate at any point $h \in H$ where some $C_{k^*}(h) \neq 0$ and apply the same root bound.

## Depends on

- [Plonkish custom gates and permutation copy constraints](plonkish-custom-gate-and-copy-constraints.md)
- [Zero-check reduction to sum-check via the equality polynomial](../../plonkish-polynomial-iops/zerocheck-reduction.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)

## Proof depends on

- [A polynomial over an integral domain has at most as many roots as its degree](../../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)

## Sources

- J. Thaler, *Proofs, Arguments, and Zero-Knowledge*, Foundations and Trends in Privacy and Security 4(2–4), Now Publishers, 2022, Sections 3.5 and 4.1 ([DOI 10.1561/3300000030](https://doi.org/10.1561/3300000030)).
- B. Chen, B. Bünz, D. Boneh, and Z. Zhang, "HyperPlonk: Plonk with Linear-Time Prover and High-Degree Custom Gates", *EUROCRYPT 2023*, LNCS 14005, Springer, 2023, Section 3 ([DOI 10.1007/978-3-031-30617-4_17](https://doi.org/10.1007/978-3-031-30617-4_17)).
