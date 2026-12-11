# Basic null polynomials from consecutive linear factors

Fix an integer $n\geq2$ and write $R=\mathbb Z/n\mathbb Z$. Let $\beta_1>\cdots>\beta_t$ be the factorial degree sequence for $n$. For $1\leq i\leq t$ put

$$g_i=\gcd(n,\beta_i!),\qquad \alpha_i=n/g_i,\qquad b_i(X)=\alpha_i\prod_{j=1}^{\beta_i}(X+j)\in R[X].$$

These are null polynomials. The first is monic with degree $s(n)$. The last is a nonzero formal polynomial of the least possible degree among **all nonzero** null polynomials, namely the least prime divisor of $n$. It need not be monic.

## Depends on

- [The factorial degree sequence of a modulus](factorial-degrees.md)
- [Least degree of a monic null polynomial](factorial-threshold.md)
- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)

## Proof depends on

- [Least degree of a monic null polynomial](factorial-threshold.md)
- [The factorial degree sequence of a modulus](factorial-degrees.md)
- [Vanishing on consecutive residues annihilates every coefficient after factorial scaling](consecutive-residues.md)

## Expansion

The product of $d$ consecutive integers is divisible by $d!$. For degrees below the least prime divisor the factorial is invertible modulo $n$, so the coefficient annihilation test forces the zero polynomial.

## Related results

- [A finite generating set from factorial valuations at every exponent](https://github.com/facebookresearch/atlas-lean/blob/bc8b37a809b87aeb701b219a989a5bff56a592bd/graph/roadmap/Algebra/polynomials/denominators-of-rational-polynomials/prime-power-fixed-divisors-of-integer-polynomial/factorial-cutoff.md)
- [Binomial polynomials form an integral basis in one variable](https://github.com/facebookresearch/atlas-lean/blob/671d2a87932e902d49d399a99905116451732395/graph/roadmap/RingTheory/ideals-and-constructions/witt-vectors/binomial-rings-and-integer-valued-polynomials/binomial-polynomial-basis.md)

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, §2.2, equations (4)–(6), pp. 7–8, and the paragraph immediately before Theorem 8, p. 9, for the least degree without monicity.
