# Univariate grand-product check over a multiplicative subgroup

Two polynomials $f, g$ non-vanishing on a multiplicative subgroup $H = \langle \omega \rangle$ have equal products over $H$ if and only if a univariate accumulator polynomial $Z$ satisfies two degree-$O(n)$ identities modulo $X^n - 1$.

Let $\mathbb{F}$ be a finite field, let $H = \langle \omega \rangle \subset \mathbb{F}^\times$ be a multiplicative subgroup of order $n \ge 1$, let $Z_H(X) = X^n - 1$, and let $L_1 \in \mathbb{F}_{<n}[X]$ be the Lagrange basis polynomial satisfying $L_1(1) = 1$ and $L_1(\omega^i) = 0$ for $1 \le i < n$. Let $f, g \in \mathbb{F}[X]$ satisfy $g(h) \ne 0$ for all $h \in H$.

**Theorem.** The grand-product equality

$$
\prod_{i=0}^{n-1} f(\omega^i) = \prod_{i=0}^{n-1} g(\omega^i)
$$

holds if and only if there exists a polynomial $Z \in \mathbb{F}_{<n}[X]$ satisfying both congruences

$$
L_1(X)\bigl(Z(X) - 1\bigr) \equiv 0 \pmod{Z_H(X)}, \qquad Z(\omega X) g(X) - Z(X) f(X) \equiv 0 \pmod{Z_H(X)}.
$$

When $g(h) \ne 0$ for all $h \in H$, this accumulator $Z$ is uniquely determined on $H$ by $Z(1) = 1$ and $Z(\omega^k) = \prod_{i=0}^{k-1} f(\omega^i) / g(\omega^i)$ for $1 \le k < n$.

## Proof sketch

Because $Z_H(X) = \prod_{h \in H} (X - h)$ has simple roots, the two congruences hold modulo $Z_H(X)$ if and only if $Z(1) = 1$ and $Z(\omega^{i+1}) g(\omega^i) = Z(\omega^i) f(\omega^i)$ for every $0 \le i < n$. Multiplying the $n$ transition equations over $i = 0, \dots, n - 1$ gives

$$
\left(\prod_{i=0}^{n-1} Z(\omega^i)\right) \prod_{i=0}^{n-1} g(\omega^i) = \left(\prod_{i=0}^{n-1} Z(\omega^i)\right) \prod_{i=0}^{n-1} f(\omega^i)
$$

since $\omega^n = 1$. Moreover, since $Z(1) = 1$ and $g(\omega^i) \ne 0$, telescoping directly computes $Z(\omega^n) = Z(1) \prod_{i=0}^{n-1} f(\omega^i)/g(\omega^i) = 1$ if $Z$ exists; conversely, if the products are equal, interpolating the partial products defines the unique $Z \in \mathbb{F}_{<n}[X]$.

## Depends on

- [Univariate PLONK arithmetization over a multiplicative subgroup](univariate-plonk-arithmetization.md)
- [Polynomial interactive oracle proofs](polynomial-iop.md)

## Proof depends on

- [Univariate PLONK arithmetization over a multiplicative subgroup](univariate-plonk-arithmetization.md)

## Sources

- S. Bayer and J. Groth, "Efficient Zero-Knowledge Argument for Correctness of a Shuffle", *EUROCRYPT 2012*, LNCS 7237, Section 5 ([DOI 10.1007/978-3-642-29011-4_17](https://doi.org/10.1007/978-3-642-29011-4_17)).
- B. Chen, B. Bünz, D. Boneh, and Z. Zhang, "HyperPlonk: Plonk with Linear-Time Prover and High-Degree Custom Gates", *EUROCRYPT 2023*, LNCS 14005, Section 2 ([DOI 10.1007/978-3-031-30617-4_17](https://doi.org/10.1007/978-3-031-30617-4_17)).
