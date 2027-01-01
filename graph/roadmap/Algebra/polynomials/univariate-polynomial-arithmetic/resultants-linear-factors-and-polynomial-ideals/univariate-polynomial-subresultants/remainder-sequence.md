# Polynomial remainder sequences up to scalar factors

Work over a unique factorization domain $R$. For nonzero polynomials $A,B$ with $a=\deg A\ge b=\deg B$, write $\operatorname{prem}(A,B)$ for the remainder $H$ in pseudo-division: for some $Q\in R[X]$,

$$
\operatorname{lc}(B)^{a-b+1}A=QB+H,\qquad H=0\ \text{or}\ \deg H<b.
$$

Call two nonzero polynomials similar if multiplying each by a suitable nonzero scalar of $R$ makes them equal. A **polynomial remainder sequence** for nonzero $f,g$ with $\deg f\ge\deg g$ is a finite list $F_1=f,F_2=g,\ldots,F_k$ of nonzero polynomials, $k\ge2$, such that each $F_i$ for $3\le i\le k$ is similar to $\operatorname{prem}(F_{i-2},F_{i-1})$ and $\operatorname{prem}(F_{k-1},F_k)=0$.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../rings-and-fields/domain.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Unique factorization tested by products of primes](../../../../../RingTheory/factorization-domains/criteria-for-unique-factorization/prime-factor-test.md), for the multiplicative monoid of $R$.
- [Degree from the largest exponent](../../degree-from-the-largest-exponent/statement.md)
- [Leading coefficient of a polynomial](../../degree-from-the-largest-exponent/leading-coefficient-of-a-polynomial.md), for $\operatorname{lc}(B)$ in the prescribed multiplier.

## Proof depends on

- [Degree drop for equal leading terms](../../degree-from-the-largest-exponent/degree-drop-for-equal-leading-terms.md), for one cancellation of leading terms in pseudo-division.
- [Degree bound for a difference of polynomials](../../degree-from-the-largest-exponent/degree-bound-for-a-difference-of-polynomials.md), for the difference of two candidate remainders.
- [Natural degree of a product](../../natural-degree-of-a-product/statement.md), for nonzero multiples of $B$.

## Expansion

Existence and uniqueness of the pseudo-remainder in $R[X]$ for the prescribed multiplier $\operatorname{lc}(B)^{a-b+1}$.

## Related results

- [Degree gives Euclidean division over a field](https://github.com/facebookresearch/atlas-lean/blob/2927f7ac04e896c75318a8f8ec0f34e4b10d1f75/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/euclidean-division-over-a-field.md)

## Sources

- W. S. Brown and J. F. Traub, [*On Euclid’s Algorithm and the Theory of Subresultants*](https://iiif.library.cmu.edu/file/Traub_box00027_fld00059_bdl0001_doc0001/Traub_box00027_fld00059_bdl0001_doc0001.pdf), *Journal of the ACM* 18 (October 1971), 505–514, §3, p. 506, pseudo-division, similarity and the definition preceding (2).
