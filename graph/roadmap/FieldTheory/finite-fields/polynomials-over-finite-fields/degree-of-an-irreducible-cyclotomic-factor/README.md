# Degree of an irreducible cyclotomic factor

Let $K$ be a finite field of cardinality $p^f$ with $p$ prime and $f$ a natural number. Let $n$ be a natural number coprime to $p$. If $P\in K[X]$ is irreducible and divides the $n$th cyclotomic polynomial over $K$, then its degree is the least positive integer $r$ such that $(p^f)^r\equiv1\pmod n$. This is the multiplicative order of the invertible residue class of $p^f$ modulo $n$. The factor $P$ need not be monic.

## Idea

Track a primitive root under successive Frobenius powers. The multiplicative order records when its exponent returns to the starting residue class. See the [pinned proof](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Cyclotomic/Factorization.lean#L87 "Polynomial.natDegree_of_dvd_cyclotomic_of_irreducible").

## Statements

- [The multiplicative order gives the factor degree](the-multiplicative-order-gives-the-factor-degree.md) — `Polynomial.natDegree_of_dvd_cyclotomic_of_irreducible`.
