# Counting monic multiples with prescribed support over a finite field

Let $\mathbb F_q$ be a finite field with $q$ elements and characteristic $p$, and let $1\le k\le n<p$. For a positive integer $w$ define

$$M_w=\sum_{v=k}^{w-1}(-1)^{w-1-v}\binom{w-1}{v}\,q^{v-k},$$

with an empty sum equal to zero. Fix $J\subseteq\{0,\ldots,n-1\}$ of size $w-1$. Exactly $M_w$ polynomials of the form

$$X^n+\sum_{j\in J} c_j X^j,\qquad c_j\in\mathbb F_q\setminus\{0\},$$

are divisible by $(X+1)^k$. Thus the count for a prescribed support depends on its size, not on its positions. Summing over supports, the number of monic degree-$n$ multiples of $(X+1)^k$ of weight exactly $w$ is $\binom{n}{w-1}M_w$. Divisibility here requires multiplicity **at least** $k$ at $-1$, not exactly $k$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Cardinality of a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md), for the field size and the sizes of sets of exponents.
- The support consists of the exponents with nonzero coefficient, including the leading exponent $n$ for a monic polynomial of degree $n$. Weight is its cardinality. The binomial coefficient $\binom{n}{w-1}$ is zero for $w>n+1$.

## Proof depends on

- [Counting multiples with zeros allowed at the chosen positions](count-with-allowed-lower-positions.md), for the count with lower support contained in each subset of $J$.
- [Möbius inversion formula](../../../../Order/ordered-sets/incidence-algebras-and-the-m-bius-function/moebius-inversion-iff.md), over the integers on the subsets of $\{0,\ldots,n-1\}$, to recover the count with lower support exactly $J$.
- [Möbius function of the poset of finite subsets](../../../../Order/ordered-sets/incidence-algebras-and-the-m-bius-function/mu-finset-of-subset.md), for the sign $(-1)^{|J|-|S|}$ when $S\subseteq J$.
- [Number of fixed-cardinality subsets](../../../../SetTheory/finite-sets/card-powerset-card.md), to group subsets of $J$ by size and then to count the possible sets $J$.

## Related results

- [Double root criterion in divisibility form](../sq-dvd-iff-eval-and-derivative-eval-eq-z.md)

## Sources

- Sandro Mattarei, [*Root multiplicities and number of nonzero coefficients of a polynomial*](https://arxiv.org/pdf/math/0512239v2), arXiv:math/0512239v2 (20 January 2006), §1, weight on p. 1, Theorem 4, pp. 2–3, and Corollary 5, p. 3; §2, the subset count, inversion with $w=|J|+1$ and deduction of the corollary, pp. 5–6. The [arXiv record](https://arxiv.org/abs/math/0512239v2) gives the journal reference, *J. Algebra Appl.* 6 (2007), no. 3, 469–475.
- [Journal edition](https://doi.org/10.1142/S0219498807002338), *Journal of Algebra and Its Applications* 6 (2007), no. 3, 469–475 (not read; unverified).
- Mathlib, [`Polynomial.mem_support_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Basic.lean#L532-L534 "Polynomial.mem_support_iff") for support and [`Finset.card_sdiff_of_subset`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Card.lean#L598-L600 "Finset.card_sdiff_of_subset") for the size of a set difference.
