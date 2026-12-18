# Irreducible quadratic iterates with reducible reductions

Fix an integer $n\ge2$ and any $m\in\mathbb Z$. Starting with $a_0=0$, set $a_{j+1}=a_j^2+m$ for $j\ge0$. Choose $s\in\mathbb Z$ subject to all of the following:

- $s$ is the square of an integer;
- $s>a_{n-1}^2$;
- $s$ is odd when $m$ is even or $n$ is odd, and is even in the remaining case.

Put $\gamma=s-a_n$ and define the integer polynomial

$$
f(X)=(X-\gamma)^2+\gamma+m.
$$

Write $f^{\circ 0}(X)=X$ and $f^{\circ(i+1)}=f\circ f^{\circ i}$, so the exponent records composition. For a prime $p$, the bar in $\overline{f^{\circ i}}$ means reduction of every integer coefficient modulo $p$.

**Theorem.** For each $i\ge n$, the polynomial $f^{\circ i}$ is irreducible in $\mathbb Q[X]$, whereas for every prime $p$ its reduction $\overline{f^{\circ i}}$ is a product of two positive-degree polynomials in $\mathbb F_p[X]$.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md) gives the primes $p$ over which the reductions range.
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) gives the polynomial rings over $\mathbb Z$, $\mathbb Q$ and $\mathbb F_p$, and [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md) specializes to substitution of one polynomial in another.
- [Reduction of an integer polynomial map modulo a natural number](../../../../NumberTheory/integer-sequences/iterated-self-referential/integer-polynomial-maps-modulo-primes/to-fun-reduce.md) describes reducing coefficients before evaluation; the factorization here is in the formal polynomial ring for a prime modulus.
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md) supplies irreducibility for polynomial multiplication, with nonzero constants as the units over either field.

## Proof depends on

- Theorem 2.5 applies over $\mathbb Z$ with no denominator primes to exclude and $f^{\circ n}(\gamma)=s$, giving reducibility modulo every prime at the specified iterate.
- Theorem 3.1 gives irreducibility over $\mathbb Q$ using the prime $2$: the parity condition makes $\gamma+m=s-a_{n-1}^2$ odd, and the strict inequality makes $-(\gamma+m)$ negative and therefore not a rational square.
- Corollary 3.2 combines these tests and carries a factorization modulo $p$ from the $n$th to each later iterate by substituting $f^{\circ(i-n)}$ in the factors.

## Expansion

Formalize Jones’s Theorem 1.1 in its integer form, using the parameter construction in Corollary 3.3 and keeping the iteration index distinct from the prime of reduction.

## Sources

- Rafe Jones, [*An iterative construction of irreducible polynomials reducible modulo every prime*](https://doi.org/10.1016/j.jalgebra.2012.05.020), *Journal of Algebra* **369** (2012), 114–128. Locators for [arXiv:1012.2857v4](https://arxiv.org/abs/1012.2857v4): iterate and reduction conventions, p. 1; Theorem 1.1, p. 2; Theorem 2.5, p. 6; Theorem 3.1 and Corollary 3.2, p. 7; Corollary 3.3 and its proof, p. 8.
