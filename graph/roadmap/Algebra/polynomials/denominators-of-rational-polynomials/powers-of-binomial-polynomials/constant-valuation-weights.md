# The shifted valuation equations force constant weights

Let $n\ge1$ be an integer and $w=(w_1,\ldots,w_n)\in\mathbb Q^n$. For a prime $p$ and
a positive integer $b$, let $v_p(b)$ denote the exponent of $p$ in $b$.

The following are equivalent:

1. For every prime $p\le n$ and every integer $0\le t\le n$ with $p\nmid\binom{n+t}{n}$,

    $$
    \sum_{j=1}^n w_j\bigl(v_p(j+t)-v_p(j)\bigr)=0.
    $$

2. $w_1=\cdots=w_n$.

For $n=1$ the system has no rows and every vector is constant.

## Depends on

- [Shifted valuation tests](shifted-valuation-tests.md), for the admissible shifts and weighted sums.

## Proof depends on

- [A prime greater than twice the length of a short product](large-prime-in-a-short-product.md)
- [Breusch's theorem on primes between $x$ and $9x/8$](../../../../NumberTheory/distribution-of-primes/prime-gaps-short-intervals/breusch-s-theorem-on-primes-between-x-and-9x-8/part-10/breusch-prime-interval.md)
- [Additivity of the valuation of a product](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md)

## Expansion

Separate the central interval of equal weights from its extension by one position at each
end. Treat the last pair of positions for powers of two and the small lengths $n=9,10$
separately.

## Sources

The equivalence is derived here for the [specified shifts](shifted-valuation-tests.md).
