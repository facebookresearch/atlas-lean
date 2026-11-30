# Domain: a nontrivial ring in which nonzero elements can be cancelled

Mathlib calls a semiring $R$ with identity a *domain* if $0 \ne 1$ in $R$ and multiplication by a nonzero element can be cancelled on both sides: if $a \ne 0$ and $ab = ac$ then $b = c$, and if $b \ne 0$ and $ab = cb$ then $a = c$. Commutativity is not required. For a ring this is the same as $0 \ne 1$ together with the absence of zero divisors: $ab = 0$ implies $a = 0$ or $b = 0$. An *integral domain* is a commutative ring with identity that is a domain; in particular the zero ring is not an integral domain. Examples are $\mathbb{Z}$, every field, every subring containing the identity of a field, and, for an integer $n$, $\mathbb{Z}/n\mathbb{Z}$ exactly when $n = 0$ or $|n|$ is a prime number.

## Sources

- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 1.
- The Stacks Project Authors, *The Stacks Project*, Section 10.3, Basic notions (Tag 00AR), https://stacks.math.columbia.edu/tag/00AR, for (integral) domains among the basic notions.
- Keith Conrad, *Notes on ideals*, expository notes, https://kconrad.math.uconn.edu/blurbs/ringtheory/ideals.pdf, Example 6.2.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for a domain as a nontrivial semiring with two-sided cancellation by nonzero elements, an integral domain being a commutative ring that is a domain: [IsDomain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L437 "IsDomain").
