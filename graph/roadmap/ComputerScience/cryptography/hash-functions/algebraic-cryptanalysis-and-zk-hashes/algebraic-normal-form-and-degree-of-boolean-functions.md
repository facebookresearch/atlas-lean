# Algebraic normal form and algebraic degree of a Boolean function

Every Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ has a unique representation as a multilinear polynomial in $\mathbb{F}_2[x_1, \dots, x_n] / \langle x_1^2 - x_1, \dots, x_n^2 - x_n \rangle$ called its Algebraic Normal Form (ANF), whose total degree is the algebraic degree $\deg(f)$.

Let $n \ge 1$ and write $\mathcal{B}_n = \mathbb{F}_2[x_1, \dots, x_n] / \langle x_1^2 - x_1, \dots, x_n^2 - x_n \rangle$ for the ring of $n$-variable Boolean functions. Every function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ admits a unique *Algebraic Normal Form (ANF)*

$$
f(x_1, \dots, x_n) = \bigoplus_{I \subseteq \{1, \dots, n\}} a_I \prod_{i \in I} x_i, \qquad a_I \in \mathbb{F}_2,
$$

where the coefficients $a_I$ are computed from the truth table of $f$ via the binary Möbius transform $a_I = \bigoplus_{u \preceq \mathbf{1}_I} f(u)$ (summing over all vectors $u \in \mathbb{F}_2^n$ whose support is contained in $I$).

1. **Algebraic degree:** For a nonzero Boolean function $f$, its *algebraic degree* is $\deg(f) = \max \{ |I| : a_I = 1 \} \in \{0, 1, \dots, n\}$ (with $\deg(0) = -\infty$ by convention).
2. **Vectorial extension:** For a vectorial Boolean map $F = (f_1, \dots, f_m) : \mathbb{F}_2^n \to \mathbb{F}_2^m$, its algebraic degree is $\max_{1 \le j \le m} \deg(f_j)$ (equivalently $\max_{v \in \mathbb{F}_2^m \setminus \{0\}} \deg(v \cdot F)$). Note that the set of functions in $\mathcal{B}_n$ of algebraic degree at most $r$ equals the binary Reed–Muller code $\mathrm{RM}(r, n)$ of dimension $\sum_{i=0}^r \binom{n}{i}$.

## Depends on

- [Boolean Ideal](../../../../Algebra/polynomials/multivariate-polynomials/multilinearization-of-multivariate-polynomials/boolean-ideal.md)
- [Boolean Axiom](../../../../Algebra/polynomials/multivariate-polynomials/multilinearization-of-multivariate-polynomials/boolean-axiom.md)
- [Multilinear eq of eval on cube](../../../../Algebra/polynomials/multivariate-polynomials/multilinearization-of-multivariate-polynomials/multilinear-eq-of-eval-on-cube.md)
- [Dimension and distance of binary Reed–Muller codes](../../../../InformationTheory/error-correcting-codes/reed-muller-codes-dimension-and-distance.md)

## Proof depends on

None.

## Sources

- C. Carlet, *Boolean Functions for Cryptography and Coding Theory*, Cambridge University Press, 2021, Section 2.2 ([DOI 10.1017/9781108606806](https://doi.org/10.1017/9781108606806)).
