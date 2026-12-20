# Rising factorial values are divisible by the length factorial

Let $m\ge 1$ be an integer and let $B_m(X)=\prod_{i=1}^{m}(X+i)$ in $\mathbb Z[X]$. For every nonnegative integer $x$,

$$B_m(x)=m!\binom{x+m}{m},$$

where $\binom{x+m}{m}$ is the binomial coefficient counting the $m$-element subsets of an $(x+m)$-element set. In particular, $m!\mid B_m(x)$ in $\mathbb Z$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Binomial polynomials form an integral basis in one variable](../../../../RingTheory/ideals-and-constructions/witt-vectors-delta-rings-and-prisms/witt-vectors/binomial-rings-and-integer-valued-polynomials/binomial-polynomial-basis.md)

## Proof

In $\mathbb Q[X]$, multiplying the binomial polynomial of index $m$, evaluated at $X+m$, by $m!$ gives the factors $X+m,X+m-1,\ldots,X+1$. The binomial polynomial is integer-valued, and its value at the integer $x+m$ is $\binom{x+m}{m}$. This gives the identity and the divisibility in $\mathbb Z$.

## Sources

- E. Specker, N. Hungerbühler, and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), *Communications in Algebra* 51 (2023), 116–134. The product identity is used in arXiv:2106.11788v2, §2.1, proof of Theorem 2, p. 5; the product-to-binomial identity for arbitrary positive length is the one-variable specialization of the identity in §4.1, proof of Lemma 24(ii), p. 22.
