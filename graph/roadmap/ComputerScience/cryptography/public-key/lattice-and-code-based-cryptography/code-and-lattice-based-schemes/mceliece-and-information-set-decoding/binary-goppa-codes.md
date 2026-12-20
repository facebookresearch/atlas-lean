# Binary Goppa codes

A binary Goppa code $\Gamma(L, g) \subseteq \mathbb{F}_2^n$ is the linear code of binary words whose rational syndrome over a finite field $K$ of order $2^m$ vanishes modulo a fixed monic polynomial $g$ evaluated outside a tuple $L$ of $n$ field elements (in the classical setting the entries of $L$ are pairwise distinct).

Let $m, t, n \in \mathbb{N}$, let $K$ be a finite field of cardinality $2^m$ (so $m \ge 1$ automatically, since every field has at least two elements), and let $L = (\alpha_1, \dots, \alpha_n) \in K^n$ (the classical setting takes $t \ge 1$, $1 \le n \le 2^m$, and pairwise distinct $\alpha_i$; the parity-check and dimension construction below works without those restrictions), and let $g \in \mathbb{F}_{2^m}[X]$ be a monic polynomial of degree $t$ such that $g(\alpha_i) \ne 0$ for every $1 \le i \le n$.

The *binary Goppa code* $\Gamma(L, g)$ is the $\mathbb{F}_2$-linear subspace

$$
\Gamma(L, g) = \left\{ c = (c_1, \dots, c_n) \in \mathbb{F}_2^n : \sum_{i=1}^n \frac{c_i}{X - \alpha_i} \equiv 0 \pmod{g(X)} \right\}.
$$

Writing $H_{L,g} \in \mathbb{F}_{2^m}^{t \times n}$ with $(j, i)$-entry $\alpha_i^j g(\alpha_i)^{-1}$ for $0 \le j < t$ and expanding each entry in an $\mathbb{F}_2$-basis of $\mathbb{F}_{2^m}$ yields an $mt \times n$ binary parity-check matrix $H \in \mathbb{F}_2^{mt \times n}$ for $\Gamma(L, g)$, so the dimension $k = \dim_{\mathbb{F}_2} \Gamma(L, g)$ satisfies $k \ge \max(0, n - mt)$. When $g$ is irreducible over $\mathbb{F}_{2^m}$, $\Gamma(L, g)$ is called an *irreducible binary Goppa code*.

## Expansion

Statement prerequisites:

- [Dual of the code with a given parity-check matrix](../../../../../../InformationTheory/error-correcting-codes/linear-codes/dual-of-parity-check.md)

Proof prerequisites:

- [Dual of the code with a given parity-check matrix](../../../../../../InformationTheory/error-correcting-codes/linear-codes/dual-of-parity-check.md)

## Sources

- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland, 1977, Chapter 12, Section 3 (ISBN 978-0-444-85193-2).
- R. Overbeck and N. Sendrier, "Code-based cryptography", in *Post-Quantum Cryptography*, Springer, 2009, Chapter 4, Section 2 ([DOI 10.1007/978-3-540-88702-7_4](https://doi.org/10.1007/978-3-540-88702-7_4)).
