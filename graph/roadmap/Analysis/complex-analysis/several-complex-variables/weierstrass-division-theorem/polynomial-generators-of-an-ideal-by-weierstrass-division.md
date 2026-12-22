# Polynomial generators of a holomorphic germ ideal by Weierstrass division

Write $B=\mathcal O_{\mathbb C^n,0}$ for the ring of holomorphic germs in $(z',w)$, with $n\ge2$, and $A=\mathcal O_{\mathbb C^{n-1},0}$ for the ring in the $z'$ variables. Suppose $A$ is Noetherian. Let $I$ be a nonzero proper ideal of $B$, in coordinates in which $I$ contains a Weierstrass polynomial $P\in A[w]$ of positive degree in $w$.

The ideal $J=I\cap A[w]$ of the polynomial ring has a finite set of generators. If $h_1,\ldots,h_s$ generate $J$ over $A[w]$ as an ideal, the same $h_1,\ldots,h_s$ generate $I$ over $B$:

$$I=Bh_1+\cdots+Bh_s.$$

The elements $h_j$ are polynomials in $w$; in the displayed equality their coefficients range over the full germ ring $B$.

## Depends on

- [Holomorphic Germs At](../rings-of-convergent-power-series/holomorphic-germs-at.md): the two local rings refer to the origin in different dimensions.
- [Poly Embed](../weierstrass-preparation-theorem/poly-embed.md): view a polynomial with coefficients in the smaller germ ring as a germ in all variables.
- [Is Weierstrass Polynomial](../weierstrass-preparation-theorem/is-weierstrass-polynomial.md): the chosen divisor is monic, and its lower coefficients vanish at the parameter origin.
- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md): generating an ideal means taking finite linear combinations with coefficients from the indicated ring.
- [Noetherian ring](../../../../RingTheory/noetherian-and-artinian-rings/noetherian-ring.md): the induction hypothesis is on the coefficient ring, not on the larger ring whose ideal is being generated.

## Proof depends on

- [Hilbert basis theorem: a polynomial ring over a commutative Noetherian ring is Noetherian](../../../../RingTheory/noetherian-and-artinian-rings/hilbert-basis-theorem.md): $A[w]$ is Noetherian, so its ideal $J$ has a finite generating set.
- [Weierstrass division, polynomial form](../rings-of-convergent-power-series/exists-weierstrass-division-poly-embed.md): for $f\in I$, divide by $P$ to write $f=qP+r$ with $q\in B$ and $r\in A[w]$. The identity $r=f-qP$ puts $r$ in $I$, so both $P$ and $r$ are in $J$. If $P=\sum c_j h_j$ and $r=\sum d_j h_j$ in $A[w]$, then $f=\sum(qc_j+d_j)h_j$ in $B$. The reverse inclusion follows from $h_j\in I$.

## Related topics

- [Fg of is Regular In Z1 mem](../rings-of-convergent-power-series/fg-of-is-regular-in-z1-mem.md): finite generation for an ideal containing a regular germ does not identify which prescribed generators suffice. Here the divisor itself belongs to the polynomial ring, so it does not need to be adjoined to the generators of the contraction.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=181), v4.5 (December 9, 2026), §6.4, proof of Theorem 6.4.1, printed p. 181, specifically the last two paragraphs on the intersection ideal and the division remainder.
