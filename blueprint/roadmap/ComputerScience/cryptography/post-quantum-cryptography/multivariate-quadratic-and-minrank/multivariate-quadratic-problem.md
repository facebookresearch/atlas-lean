# Multivariate Quadratic (MQ) problem over a finite field

We define the Multivariate Quadratic ($\mathrm{MQ}$) problem over a finite field $\mathbb{F}_q$ as deciding existence of or finding a solution $x \in \mathbb{F}_q^n$ to $m$ quadratic equations $p_1(x) = y_1, \dots, p_m(x) = y_m$.

Let $\mathbb{F}_q$ be a finite field of order $q$, and let $n, m \ge 1$ be positive integers. A *multivariate quadratic map* $\mathcal{P} = (p_1, \dots, p_m) : \mathbb{F}_q^n \to \mathbb{F}_q^m$ consists of $m$ polynomials of total degree at most $2$:

$$
p_k(x_1, \dots, x_n) = \sum_{1 \le i \le j \le n} a_{ij}^{(k)} x_i x_j + \sum_{i=1}^n b_i^{(k)} x_i + c^{(k)} \in \mathbb{F}_q[x_1, \dots, x_n] \quad (1 \le k \le m).
$$

1. **Decision $\mathrm{MQ}(\mathbb{F}_q, n, m)$:** Given $(\mathcal{P}, y)$ with $y \in \mathbb{F}_q^m$, decide whether there exists $x \in \mathbb{F}_q^n$ such that $\mathcal{P}(x) = y$.
2. **Search $\mathrm{MQ}(\mathbb{F}_q, n, m)$:** Given $(\mathcal{P}, y)$ promised to lie in the image of $\mathcal{P}$ (or with $\mathcal{P}$ sampled uniformly at random and $y = \mathcal{P}(s)$ for uniform $s \in \mathbb{F}_q^n$), output any $x \in \mathbb{F}_q^n$ satisfying $\mathcal{P}(x) = y$.

When $q = 2$, the field identities $x_i^2 = x_i$ absorb diagonal quadratic terms into the linear part, so each $p_k$ has $\binom{n}{2} + n + 1$ distinct coefficients. The average-case search $\mathrm{MQ}$ problem with $m \approx n$ (for encryption) or $m < n$ (for signatures) is the primary hardness assumption of multivariate post-quantum cryptography.

## Depends on

- [Boolean Ideal](../../../../Algebra/polynomials/multilinearization-of-multivariate-polynomials/boolean-ideal.md)

## Proof depends on

None.

## Sources

- J. Patarin and L. Goubin, "Trapdoor One-Way Permutations and Multivariate Polynomials", *ICICS 1997*, LNCS 1334, Springer, 1997, Section 2 ([DOI 10.1007/BFb0028491](https://doi.org/10.1007/BFb0028491)).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman, 1979, Appendix A7.2, Problem AN9 (Algebraic Equations over $\mathrm{GF}[2]$).
