# Quotient ring of a commutative ring by an ideal

Let $R$ be a commutative ring with identity and $I$ an ideal of $R$. The additive quotient group $R/I$, whose elements are the cosets $r + I$ with $r \in R$, is a commutative ring with identity under $(r + I) + (s + I) = (r + s) + I$ and $(r + I)(s + I) = rs + I$, with zero $0 + I$ and identity $1 + I$. The product is well defined because $I$ is an ideal: if $r - r' \in I$ and $s - s' \in I$ then $rs - r's' = (r - r')s + r'(s - s') \in I$. This is the *quotient ring* of $R$ modulo $I$, and $r \mapsto r + I$ is a surjective ring homomorphism $R \to R/I$ whose kernel is $I$. For example $\mathbb{Z}/(m)$ is the ring of integers modulo $m$, $R/(0)$ is isomorphic to $R$, and $R/R$ is the zero ring.

## Sources

- Keith Conrad, *Notes on ideals*, expository notes, https://kconrad.math.uconn.edu/blurbs/ringtheory/ideals.pdf, Theorem 3.4, Definition 3.5 and Examples 3.6–3.7.
- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 2.
- The Stacks Project Authors, *The Stacks Project*, Section 10.3, Basic notions (Tag 00AR), https://stacks.math.columbia.edu/tag/00AR, for the quotient ring $R/I$.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the commutative ring structure on the quotient of a commutative ring by an ideal: [Ideal.Quotient.commRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Defs.lean#L73 "Ideal.Quotient.commRing").
