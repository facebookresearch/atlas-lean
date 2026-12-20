# Counting monic multiples with prescribed support over a finite field

Let $\mathbb F_q$ be a finite field with $q$ elements and characteristic $p$, and let $1\le k\le n<p$. For a positive integer $w$ define

$$M_w=\sum_{v=k}^{w-1}(-1)^{w-1-v}\binom{w-1}{v}\,q^{v-k},$$

with an empty sum equal to zero. Fix $J\subseteq\{0,\ldots,n-1\}$ of size $w-1$. Exactly $M_w$ polynomials of the form

$$X^n+\sum_{j\in J} c_j X^j,\qquad c_j\in\mathbb F_q\setminus\{0\},$$

are divisible by $(X+1)^k$. Thus the count for a prescribed support depends on its size, not on its positions. Summing over supports, the number of monic degree-$n$ multiples of $(X+1)^k$ of weight exactly $w$ is $\binom{n}{w-1}M_w$. Divisibility here requires multiplicity **at least** $k$ at $-1$, not exactly $k$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md), for the finite field with $q$ elements of characteristic $p$.
- [Number of fixed-cardinality subsets](../../../../SetTheory/finite-sets/card-powerset-card.md)

## Proof depends on

- [One monic multiple of minimum weight for each support](minimum-weight.md), for the nonsingularity argument for the coefficient system (3) in degree $n<p$.
- In the proof of Theorem 4 (v2, p. 5), first allow coefficients at the permitted lower positions to be zero. For a set of $v$ such positions the linear system has no solutions if $v<k$, and has $q^{v-k}$ solutions if $v\ge k$.
- [Möbius inversion formula](../../../../Order/ordered-sets/incidence-algebras-and-the-m-bius-function/moebius-inversion-iff.md), on the subsets of $J$, to pass from support contained in a set to support equal to it (v2, pp. 5–6).
- [Möbius function of the poset of finite subsets](../../../../Order/ordered-sets/incidence-algebras-and-the-m-bius-function/mu-finset-of-subset.md), for $\mu(S,J)=(-1)^{|J|-|S|}$ when $S\subseteq J$; this gives the sign in $M_w$.
- [Number of fixed-cardinality subsets](../../../../SetTheory/finite-sets/card-powerset-card.md), to group subsets of equal size in the inversion and to count the supports in Corollary 5.

## Expansion

Formalize the prescribed-support formula and its sum over supports in Mattarei, Theorem 4 and Corollary 5 (v2, pp. 2–3).

## Related results

- [Double root criterion in divisibility form](../sq-dvd-iff-eval-and-derivative-eval-eq-z.md)

## Sources

- Sandro Mattarei, [*Root multiplicities and number of nonzero coefficients of a polynomial*](https://doi.org/10.1142/S0219498807002338), *Journal of Algebra and Its Applications* 6 (2007), no. 3, 469–475. Read as [arXiv:math/0512239v2](https://arxiv.org/abs/math/0512239v2); locators are for that version: Theorem 4, pp. 2–3, and Corollary 5, p. 3; proofs, pp. 5–6.
