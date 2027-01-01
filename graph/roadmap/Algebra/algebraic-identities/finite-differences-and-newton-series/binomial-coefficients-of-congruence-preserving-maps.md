# Binomial coefficients of congruence-preserving maps between residue rings

Let $n,m\ge 1$ be integers and let $f:\mathbb Z/n\mathbb Z\to\mathbb Z/m\mathbb Z$ be a function. Write $[x]_n$ for the class of $x$ modulo $n$. Call $f$ **congruence preserving** if, for every positive divisor $d$ of $m$ and all $x,y\in\{0,\ldots,n-1\}$, the following implication holds:

$$
x\equiv y\pmod d\quad\Longrightarrow\quad f([x]_n)\equiv f([y]_n)\pmod d.
$$

The conclusion compares the images after reduction from $\mathbb Z/m\mathbb Z$ to $\mathbb Z/d\mathbb Z$. On the input side the comparison uses the indicated representatives; $d$ need not divide $n$.

Let $a_0,\ldots,a_{n-1}\in\mathbb Z/m\mathbb Z$ be the unique coefficients in the expansion

$$
f([x]_n)=\sum_{k=0}^{n-1} a_k\left[\binom{x}{k}\right]_m
\qquad (0\le x<n).
$$

Evaluate $\binom{x}{k}$ as an integer first, then reduce it modulo $m$; there is no division by $k!$ in the residue ring. Put $L_0=1$ and $L_k=\operatorname{lcm}(1,\ldots,k)$ for $k\ge 1$.

Then $f$ is congruence preserving **if and only if** $[L_k]_m$ divides $a_k$ in $\mathbb Z/m\mathbb Z$ for every $0\le k<n$. This divisibility means that $a_k=[L_k]_m b_k$ for some $b_k\in\mathbb Z/m\mathbb Z$.

## Depends on

- [Quotient ring of a commutative ring by an ideal](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md), for the residue rings and reduction modulo a divisor of $m$.
- [Binomial polynomial](../../../Combinatorics/polytopes-simplicial-complexes/ehrhart-polynomials-with-roots-on-the-canonical/binomial-polynomial.md), with shift zero and degree $k$, evaluated at the nonnegative representative before reduction.
- [Least common multiple of $1, \dots, n$](../../../NumberTheory/algebraic-number-theory/discriminants-ramification/discriminants-of-truncated-logarithmic-polynomia/truncated-log-lcm.md), including the empty least common multiple $L_0=1$.
- [Unique binomial expansion on finite residue representatives](unique-binomial-expansion-on-finite-residue-representatives.md), for existence and uniqueness of the coefficients.

## Proof depends on

- Cégielski–Grigorieff–Guessarian, arXiv v1, Theorem 2.5, p. 3: evaluation at $0,\ldots,n-1$ determines the coefficients successively, since $\binom{x}{k}=0$ for $x<k$ and $\binom{k}{k}=1$.
- Cégielski–Grigorieff–Guessarian, v1, Lemmas 3.3–3.5, p. 5, supply the divisibility estimates for weighted binomial coefficients and their differences used in the proof of Theorem 3.2, pp. 5–7.
- [Bézout’s identity for a greatest common divisor](../../../RingTheory/factorization-domains/euclidean-domains/bezout.md), over $\mathbb Z$, for the least-common-multiple divisibility step in $\mathbb Z/m\mathbb Z$ (v1, Lemma 3.6, p. 5).
- [Weighted binomial divisibility for a short gap](weighted-binomial-divisibility-for-a-short-gap.md), for indices above the smaller representative.
- [Divisibility of differences of weighted binomial coefficients](divisibility-of-differences-of-weighted-binomial-coefficients.md), for indices at or below the smaller representative.
- [Combining integer divisors in a residue ring](combining-integer-divisors-in-a-residue-ring.md), for passing from individual divisors to their least common multiple.

## Expansion

Use the unique binomial expansion, the two weighted-binomial estimates, and the residue-ring least-common-multiple lemma to prove the coefficient criterion. For necessity, derive the coefficient divisibilities from congruence preservation by induction. For sufficiency, treat every positive divisor of $m$ that divides the difference of the chosen representatives, not only pairs whose difference itself divides $m$. Keep coefficient divisibility in $\mathbb Z/m\mathbb Z$, including when $m=1$.

## Sources

- Patrick Cégielski, Serge Grigorieff and Irène Guessarian, [*Characterizing congruence preserving functions $\mathbb Z/n\mathbb Z\to\mathbb Z/m\mathbb Z$ via rational polynomials*](https://zbmath.org/1377.11005), *Integers* **16** (2016), Paper A50. Locators refer to [arXiv:1506.00133v1](https://arxiv.org/pdf/1506.00133v1): Definition 1.1, p. 1; Theorem 2.5 and Remark 2.6, p. 3; Definition 3.1 and Theorem 3.2, p. 4.
