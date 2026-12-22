# Two lower bounds for irreducibility with consecutive coefficients

Let $H\ge 1$, and let $S\subseteq[-H,H]\cap\mathbb Z$ consist of $N\ge 2$ consecutive integers. For an integer $n\ge1$, form the monic polynomial

$$
A(T)=T^n+\sum_{j=0}^{n-1}a_j T^j\in\mathbb Z[T].
$$

Draw the coefficients independently: $a_0$ is uniform on $S\setminus\{0\}$, and each $a_j$ for $1\le j<n$ is uniform on $S$. In particular, the leading coefficient is fixed at $1$, whether or not $1\in S$. This gives the uniform law on the monic degree-$n$ polynomials with nonleading coefficients in $S$ and nonzero constant term.

**Theorem (Bary-Soroker–Koukoulopoulos–Kozma, Theorem 1).** There exist absolute constants $c>0$, $\delta>0$ and $n_0\ge1$, independent of $S$, $H$ and $n$, such that for $n\ge\max\{n_0,(\log H)^3\}$ the following estimates hold:

- If $N\ge35$, then $\Pr(A\text{ is irreducible in }\mathbb Q[T])\ge1-n^{-c}$.
- If $2\le N\le34$, then $\Pr(A\text{ is irreducible in }\mathbb Q[T])\ge\delta$.

Here $\log$ is the natural logarithm. Irreducibility means that $A$ cannot be written over $\mathbb Q$ as a product of two positive-degree polynomials. For the shorter intervals the stated estimate is a lower bound, not a limit of one.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) identifies a polynomial by its coefficient sequence. Here monic means that the coefficient of its highest power is $1$.
- [Uniform distribution on a finite set](../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-finset.md) specifies the coefficient laws, and [Joint law of a finite independent family of random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md) gives their product as the law of the coefficient vector.
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md) gives the natural logarithm in the degree threshold $(\log H)^3$.
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md) defines irreducibility, applied to $A$ in $\mathbb Q[T]$.
- [Irreducible elements of the polynomial ring over a unique factorization domain](../../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/irreducible-elements-of-the-polynomial-ring.md) identifies irreducibility in $\mathbb Z[T]$ with irreducibility in $\mathbb Q[T]$ for the sampled polynomials: they are nonconstant and primitive because they are monic.

## Proof depends on

- Propositions 2.2–2.3, combined on p. 14, use joint reduction modulo four primes to bound the conditional probability, given $a_0\ne 0$, that $A$ has a divisor in $\mathbb Z[T]$ of degree $d$ with $1\le d\le\theta n$, where $\theta n$ is the chosen cutoff.
- For $N\ge35$, the Fourier bound in §3.1 for the four primes with product $210$ allows the cutoff $n/2$, which detects every reducible polynomial in the sample.
- For $2\le N\le34$, §3.2 excludes the small divisor degrees with probability tending to one, and Lemma 3.2 gives a positive proportion avoiding the remaining degrees through $n/2$.

## Expansion

Formalize the finite law of the nonleading coefficients and the two bounds for the event of irreducibility, retaining the same absolute constants across the allowed intervals.

## Related results

- [The asymptotic count of monic Eisenstein polynomials](https://github.com/facebookresearch/atlas-lean/blob/e54a956697d102793857e72f8b71c23ca72d82d9/graph/roadmap/Algebra/polynomials/irreducibility-criteria-for-integer-polynomials/eisenstein-polynomials-of-bounded-height/monic-eisenstein-count.md) keeps the degree fixed and enlarges a coefficient box, counting polynomials certified by Eisenstein’s criterion. The theorem here bounds the proportion of all irreducibles in the specified sample as the degree grows.

## Sources

- Lior Bary-Soroker, Dimitris Koukoulopoulos and Gady Kozma, *Irreducibility of random polynomials: general measures*, *Inventiones Mathematicae* **233** (2023), no. 3, 1041–1120. DOI: `10.1007/s00222-023-01193-6`; Zbl 1556.11133. Locators for [arXiv:2007.14567v3](https://arxiv.org/pdf/2007.14567v3): Theorem 1(a,b) on p. 2 and sampling conventions on pp. 2–3; Propositions 2.2–2.3 and their application on pp. 12–14; §§3.1–3.2 and Lemma 3.2 on pp. 17–20.
