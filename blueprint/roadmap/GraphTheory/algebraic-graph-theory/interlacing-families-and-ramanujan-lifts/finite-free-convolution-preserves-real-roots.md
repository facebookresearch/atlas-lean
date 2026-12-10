# Finite free convolution preserves real roots

This page concerns the finite free additive convolution $p \boxplus_d q$ of two polynomials of degree $d$. It asks whether this convolution keeps the property that all roots are real.

Let $d \ge 1$. For polynomials of degree at most $d$, written $p(x) = \sum_{i=0}^{d} x^{d-i}(-1)^i a_i$ and $q(x) = \sum_{i=0}^{d} x^{d-i}(-1)^i b_i$, their $d$th finite free (symmetric additive) convolution is the polynomial

$$
p \boxplus_d q\,(x) = \sum_{k=0}^{d} x^{d-k}(-1)^k \sum_{i+j=k} \frac{(d-i)!\,(d-j)!}{d!\,(d-k)!}\, a_i b_j .
$$

A polynomial is real-rooted when all of its roots are real numbers.

**Theorem.** Let $p$ and $q$ be polynomials of degree $d$. If $p$ and $q$ are real-rooted then $p \boxplus_d q$ is real-rooted.

## Proof sketch

Write $\partial_x$ for differentiation with respect to $x$. Real-rootedness follows from the identity $p \boxplus_d q = \hat q(\partial_x)\, p$, where $\hat q$ is the polynomial with $\hat q(\partial_x) x^d = q(x)$. For real-rooted $q$, the operator $\hat q(\partial_x)$ preserves real-rootedness of degree-$d$ polynomials by the Laguerre-Pólya-Schur theory.

## Depends on

- [Finite free additive convolution of polynomials](finite-free-additive-convolution.md)

## Proof depends on

None.

## Sources

- Adam W. Marcus, Daniel A. Spielman, Nikhil Srivastava, "Finite free convolutions of polynomials", Probability Theory and Related Fields 182 (2022); arXiv:1504.00350. Theorem thm:symmetricAdditiveRR in Section 1.1, where the source credits the result to Walsh.
