# The prime witness set of an integer polynomial

For an integer polynomial $f=\sum_{i=0}^d a_iX^i$ of degree $d\ge1$, set

$$
W(f)=\{p\text{ prime}:p\nmid a_d,\quad p\mid a_i\ (0\le i<d),\quad p^2\nmid a_0\}.
$$

Primes are positive. The existence of an Eisenstein witness means $W(f)\ne\varnothing$.
Neither a height bound nor monicity enters this predicate.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Divisibility in a semigroup](../../../divisibility-and-gcd/divisibility-in-a-semigroup/statement.md)

## Proof depends on

None; this is a definition.

## Expansion

Compare the three tests with conditions (i)–(iii) of Heyman and Shparlinski. For a
prime $p$, interpret them using the ideal $(p)$ in $\mathbb Z$ and its square.

## Sources

For the counting conventions see R. Heyman and I. E. Shparlinski, *On the Number of
Eisenstein Polynomials of Bounded Height*, arXiv:1302.6094v1, §1, pp. 1–2.

Mathlib: [Eisenstein condition at an ideal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Eisenstein/Basic.lean#L53-L59).
