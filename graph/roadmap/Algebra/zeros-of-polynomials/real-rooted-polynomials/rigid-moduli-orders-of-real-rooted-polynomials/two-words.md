# Reading coefficient signs and root signs in their respective orders

Let $Q(x)=a_dx^d+\cdots+a_0$ have real coefficients with $a_d>0$ and no zero coefficient. Assume all its roots are real, both positive and negative roots occur, and the absolute values of the $d$ roots are pairwise distinct. Associate two words to $Q$:

- Its **coefficient sign pattern** is $(\operatorname{sgn}a_d,\operatorname{sgn}a_{d-1},\ldots,\operatorname{sgn}a_0)$, read in **descending powers**, starting with $+$.
- Its **moduli order** is read in **increasing absolute value of the roots**. Put $P$ in a position if the root there is positive, and $N$ if it is negative.

Thus the second word has length $d$, while the first has length $d+1$. Let $w$ be a word of length $d$ in $P,N$, and let $\sigma$ be a word of length $d+1$ in $+,-$. Then $w$ **realizes** $\sigma$ when some polynomial $Q$ in this class has moduli order $w$ and coefficient sign pattern $\sigma$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for $\mathbb R[x]$ and the coefficients $a_k$.
- [Leading coefficient of a polynomial](../../../polynomials/univariate-polynomial-arithmetic/degree-from-the-largest-exponent/leading-coefficient-of-a-polynomial.md), for the degree $d$ and the coefficient $a_d$.
- [The multiset of polynomial roots in the coefficient domain](../../polynomial-root-multiset.md), for the $d$ real roots, counted with multiplicity.
- [Real-rooted polynomials](../is-real-rooted.md), for $Q$ viewed as a complex polynomial.
- [Number of sign changes of a sign pattern](../../descartes-rule-of-signs/sign-changes.md), for sign patterns, which that page indexes by ascending powers.
- [Strict total order](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md), for the usual order $<$ of the real numbers, which sorts the absolute values.

## Proof depends on

None; this is a definition.

## Related results

- [Pairs realizable for a sign pattern](../../descartes-rule-of-signs/is-realizable.md)

## Sources

- Vladimir P. Kostov, *Hyperbolic polynomials and rigid orders of moduli*, Publ. Math. Debrecen 100 (2022), 119–128; preprint version [*Hyperbolic polynomials and rigid moduli orders*](https://arxiv.org/pdf/2008.11415v1), arXiv:2008.11415v1, §1, standing hypotheses and Definition 1(1)–(3), p. 1, with the mixed-sign convention following Definition 2, p. 2.
