# The Halton sequence is uniformly distributed exactly for coprime bases

Let $d\ge1$ and let $b_1,\ldots,b_d\ge2$ be integers. The [Halton sequence](halton-sequence.md) in the bases $b_1,\ldots,b_d$ is uniformly distributed in $[0,1]^d$ if and only if $b_1,\ldots,b_d$ are pairwise coprime.

## Depends on

- [Halton sequence](halton-sequence.md)
- [Star discrepancy](star-discrepancy.md): the definition of a uniformly distributed sequence.

## Proof depends on

- [Star discrepancy of the Halton sequence](halton-sequence-star-discrepancy.md), for $d\ge2$
- [Star discrepancy of the van der Corput sequence](van-der-corput-sequence-star-discrepancy.md), for $d=1$

## Expansion

A good expansion starts by checking the statement against the source at the locator below, including the condition on the bases. One direction is the discrepancy bound. The
other needs a page for a box of positive volume that contains no point of the sequence when two of the bases have a common divisor.

## Sources

- H. Faure, P. Kritzer and F. Pillichshammer, From van der Corput to modern constructions of sequences for quasi-Monte Carlo rules, *Indagationes Mathematicae* 26 (2015), 760–822, author version <https://arxiv.org/abs/1506.03764v1>: §4.2, Theorem 45, p. 51 (not read; unverified).
