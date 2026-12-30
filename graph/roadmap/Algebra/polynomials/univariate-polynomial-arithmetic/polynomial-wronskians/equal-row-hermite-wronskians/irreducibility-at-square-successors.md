# Irreducibility of an equal-row Hermite Wronskian

Use the monic probabilists’ Hermite polynomials in $\mathbb Z[x]$, normalized by $\mathrm{He}_0=1$, $\mathrm{He}_1=x$ and

$$
\mathrm{He}_{k+1}(x)=x\mathrm{He}_k(x)-k\mathrm{He}_{k-1}(x)\qquad(k\ge 1).
$$

Let $n\ge 1$ be an integer. For the partition $(n,n)$ of $2n$, the increasing degree indices in Definition 1 are $n,n+1$, so the normalizing Vandermonde factor is $(n+1)-n=1$. One index is even and one is odd, so the power of $x$ removed at the origin in the authors’ remainder convention is $x^0$. Thus, with primes denoting formal derivatives,

$$
R_{(n,n)}(x)=\mathrm{He}_n(x)\,\mathrm{He}'_{n+1}(x)-\mathrm{He}'_n(x)\,\mathrm{He}_{n+1}(x).
$$

**Theorem (Grosu–Grosu).** If $n+1$ is a perfect square, then $R_{(n,n)}(x)$ is irreducible in $\mathbb Z[x]$. This is the degree-$2n$ polynomial in the variable $x$, not the degree-$n$ polynomial obtained by treating $x^2$ as a new variable. The square condition is sufficient; no converse is asserted.

## Depends on


- [Polynomials in one variable over a semiring](../../polynomial-ring.md) specializes here to $\mathbb Z[x]$, where `Polynomial.hermite` uses the probabilists’ normalization.
- [Integer partition as a list of row lengths](../../../../../Combinatorics/tilings-board-placements/tilings-of-the-symmetric-group-by-transpositions/partition-shape.md) specifies the two rows, both of length $n$; [Wronskian of a finite family of polynomials](../polynomial-wronskian.md) gives the determinant with derivative orders zero and one.
- [Irreducible elements in a monoid](../../../../divisibility-and-gcd/irreducible-elements.md) gives the conclusion for multiplication in $\mathbb Z[x]$: the polynomial is a nonunit and every factorization has a unit factor.
- [Normalized equal-row Hermite remainder](equal-row-hermite-remainder.md)

## Proof depends on


- Lemma 33 reports the authors’ computer verification of the equal-row cases through $n=1000$, which covers the initial range of Theorem 1.
- For $n\ge 1000$, the short-interval prime result of Cullinan and Hajir, as recalled in Theorem 19, supplies a prime $q\equiv 3\pmod 4$ with $n/1.048<q\le n$.
- Under the square hypothesis, Lemma 34 rules out factor degrees from $1$ through $10$ in the large-$n$ range.
- Lemma 35 rules out degrees from $11$ through one less than the largest prime at most $n$, hence through $q-1$ for the chosen prime.
- Lemma 37 rules out degrees from $q$ through $n$ for this prime, which exceeds $2n/3$.
- [Hermite derivative congruence at the reduced index](hermite-derivatives-mod-odd-integer.md)
- [An odd prime divisor for a large integer with square successor](square-successor-odd-prime-divisor.md)
- [Testing irreducibility by monic divisors up to half the degree](../../monic-polynomials-of-fixed-degree/monic-divisors-up-to-half-the-degree.md)

## Expansion

Use the equal-row remainder definition to identify the normalized determinant with the displayed polynomial in $\mathbb Z[x]$. For factor exclusion, pass from the entrywise derivative congruence to the normalized Wronskian congruence of Theorem 8, and establish the Newton polygon slope bounds and factor-degree criteria used in §6. Certify the finite verification of Lemma 33 for $1\le n\le 1000$ and for the exceptional lengths $2401$ and $4375$ used in Lemma 34. For $n\ge 1000$, obtain from Theorem 19 a prime $q\equiv 3\pmod 4$ with $n/1.048<q\le n$. Under the square condition, complete the exclusion of degrees $1$ through $10$ using Lemma 34, including its consecutive-integer prime estimate and its use of an odd prime divisor of $n$. Then exclude degrees $11$ through $P-1$ by Lemma 35, where $P$ is the largest prime at most $n$ and $P\ge q$. Finally, establish the constant-term formula of Lemma 36 and the Newton polygon and quadratic-residue argument of Lemma 37 to exclude degrees $q$ through $n$. Combine the ranges using the fact that a nontrivial factorization of the monic degree-$2n$ polynomial has a nonconstant factor of degree at most $n$.

## Related results

- [Factorization of a Hermite Wronskian at the origin](https://github.com/facebookresearch/atlas-lean/blob/cf1962400edd72e325af676c000f1db8ef91dc75/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-wronskians/hermite-wronskians-and-partition-cores/core-factorization.md) uses a remainder in the squared variable: after removing the power at zero it writes the remaining factor as a polynomial evaluated at $x^2$. Here $R_{(n,n)}(x)$ denotes the whole remaining factor in $x$.

## Sources

- Codruţ Grosu and Corina Grosu, [*The irreducibility of some Wronskian Hermite polynomials*](https://doi.org/10.1016/j.indag.2020.12.004), *Indagationes Mathematicae* (N.S.) **32** (2021), no. 2, 456–497; Zbl 1456.11206. Locators for [arXiv:2007.00065v1](https://arxiv.org/pdf/2007.00065v1): Hermite normalization on pp. 1–2; Definition 1, the remainder convention and Theorem 1 on p. 2; Theorem 19 on p. 8; Lemmas 33–35 and 37 and the proof of Theorem 1 in §6, pp. 19–22.
- For the Lean normalization only: [`Polynomial.hermite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Hermite/Basic.lean#L47).
