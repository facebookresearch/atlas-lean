# The discriminant of a monic trinomial

Let $F$ be a field and $a,b\in F$. For integers $n>m>0$, let $d$ be their greatest common divisor and put $N=n/d$ and $M=m/d$. Then $f(X)=X^n+aX^m+b$ has discriminant

$$
D(f)=(-1)^{n(n-1)/2} b^{m-1}
\left(n^N b^{N-M}-(-1)^N(n-m)^{N-M}m^M a^N\right)^d.
$$

Here $D(f)$ is the product of the squared differences of the roots over all unordered pairs of positions in a root list with multiplicities. The exponents are integers, and the bases $n$, $m$ and $n-m$ in the formula are read in $F$. Neither coefficient needs to be nonzero; for $m=1$ the factor $b^{m-1}$ is $1$ even if $b=0$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Every polynomial over a field has a splitting field](../../../../FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md), for the root list.
- [The discriminant as a symmetric function of the roots](../../multivariate-polynomials-and-their-coefficients/symmetric-polynomials/discriminant.md)

## Proof depends on

- [The fundamental theorem of symmetric polynomials](../../multivariate-polynomials-and-their-coefficients/symmetric-polynomials/fundamental-theorem.md), for the use of a universal polynomial in the coefficients.
- [Coefficients of the formal derivative](../../univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/coefficients-of-the-formal-derivative/statement.md)
- [Resultant as a Sylvester determinant](../../univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md)
- [Degree gives Euclidean division over a field](../../univariate-polynomial-arithmetic/euclidean-division-over-a-field.md)

## Expansion

Link the signed relation between $D(f)$ and the resultant of $f$ with its derivative (Swan, §4, p. 1104, before Lemma 2). Also link the rules for exchanging arguments, taking remainders and multiplying factors (Lemma 2 and Corollary 4), and the resultant of two binomials (Lemma 3, pp. 1104–1105). For monic $f$, Swan's $R(g,f)$ evaluates $g$ at the roots of $f$; the Sylvester determinant convention here puts $f$ first.

## Sources

- Richard G. Swan, [*Factorization of polynomials over finite fields*](https://msp.org/pjm/1962/12-3/pjm-v12-n3-p27-s.pdf), *Pacific Journal of Mathematics* 12 (1962), no. 3, 1099–1106, §1, p. 1099, for the root convention, and §4, pp. 1104–1105, Theorem 2 and its proof on p. 1105.
- Pinned Mathlib: [Polynomial.resultant_eq_prod_eval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L474-L476 "Polynomial.resultant_eq_prod_eval"), for the order of the arguments when the first polynomial splits.
