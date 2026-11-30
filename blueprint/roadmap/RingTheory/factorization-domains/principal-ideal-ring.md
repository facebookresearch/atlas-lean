# Principal ideal ring and principal ideal domain

Mathlib calls a semiring $R$ with identity a *principal ideal ring* if every ideal of $R$ is principal, that is, of the form $Ra$ for some $a \in R$; when $R$ is not commutative this refers to left ideals. A *principal ideal domain* is an integral domain that is a principal ideal ring: a commutative ring with identity, with $0 \ne 1$ and without zero divisors, in which every ideal is principal. Examples are $\mathbb{Z}$, the polynomial ring $F[X]$ over a field $F$, and every field. The ring $\mathbb{Z}[X]$ is an integral domain but not a principal ideal domain, because the ideal $(2, X)$ of polynomials with even constant term is not principal.

## Sources

- Keith Conrad, *Notes on ideals*, expository notes, https://kconrad.math.uconn.edu/blurbs/ringtheory/ideals.pdf, Definition 6.9, Theorem 2.1 and Example 6.10.
- Keith Conrad, *Standard definitions for rings*, expository notes, https://kconrad.math.uconn.edu/blurbs/ringtheory/ringdefs.pdf, Example 4.3.
- The Stacks Project Authors, *The Stacks Project*, Section 10.120, Factorization (Tag 034O), Definition 10.120.12 (Tag 034U), https://stacks.math.columbia.edu/tag/034O.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for principal ideal rings, in which every (left) ideal is principal: [IsPrincipalIdealRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Span.lean#L33 "IsPrincipalIdealRing").
