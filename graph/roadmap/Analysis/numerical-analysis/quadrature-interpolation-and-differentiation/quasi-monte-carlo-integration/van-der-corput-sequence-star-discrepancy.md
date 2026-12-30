# Star discrepancy of the van der Corput sequence

Let $b\ge2$ and $n\ge1$ be integers. The first $n$ points $\phi_b(0),\phi_b(1),\ldots,\phi_b(n-1)$ of the [van der Corput sequence](radical-inverse-and-van-der-corput-sequence.md) in base $b$ have [star discrepancy](star-discrepancy.md) $D_n^*$ with

$$
nD_n^*\le\frac{\lfloor b/2\rfloor\log n}{\log b}+1+b.
$$

In particular, for a fixed base, $D_n^*=O(n^{-1}\log n)$ as $n\to\infty$. This is the case of dimension one of the bound for the [Halton sequence](halton-sequence-star-discrepancy.md).

## Depends on

- [Radical inverse and the van der Corput sequence](radical-inverse-and-van-der-corput-sequence.md)
- [Star discrepancy](star-discrepancy.md)

## Proof depends on

- [Consecutive Halton points fill elementary boxes evenly](consecutive-halton-points-in-elementary-boxes.md)
- [Signed splitting of an anchored box](signed-splitting-of-an-anchored-box.md)
- [Nearest truncations in base b have digits of size at most b/2](nearest-truncations-give-signed-digits.md)

## Expansion

A good expansion starts by checking the statement against the source at the locator below, for one base. It then has a page for the count of points in an interval whose end points
are multiples of $b^{-a}$, and one for the last interval of the splitting, which is shorter than $1/n$ up to a factor that depends on $b$.

## Sources

- H. Faure, P. Kritzer and F. Pillichshammer, From van der Corput to modern constructions of sequences for quasi-Monte Carlo rules, *Indagationes Mathematicae* 26 (2015), 760–822, author version <https://arxiv.org/abs/1506.03764v1>: §4.2, Theorem 48, p. 52, for one base (not read; unverified).
- The bound is derived here.
