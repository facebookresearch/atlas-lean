# Counting irreducibles preserved by a cubic substitution

Let $\mathbb F_q$ have characteristic at least five, let $n>1$ be an integer, and fix $\tau\in\mathbb F_q^\times$. Count the monic irreducible polynomials $f\in\mathbb F_q[x]$ of degree $n$ for which $f(x^3-\tau x)$ is irreducible over the same field.

Let $n_3$ be the largest power of three dividing $n$, put $m=n/n_3$, and let $\varepsilon=\left(\frac{q}{3}\right)$, so that $\varepsilon=1$ for $q\equiv1\pmod 3$ and $\varepsilon=-1$ for $q\equiv2\pmod 3$. For a positive integer $k$ define the polynomial

$$
I(k,z)=\frac{1}{k}\sum_{d\mid k}\mu(d)\,z^{k/d},
$$

where the sum is over positive divisors and $\mu$ is the Möbius function. Then the number of such $f$ is

$$
\frac{I(m,q^{n_3})-I(m,\varepsilon)}{3n_3}.
$$

In the second term, $I(m,\varepsilon)$ is evaluated by the same polynomial formula at $1$ or $-1$; it is not a count over a field of that size.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md) supplies the field of prime-power size $q$.
- $\mathbb F_q$ is a [Field](../../../../../Algebra/rings-and-fields/field.md) whose [characteristic](../../../../extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) is a prime at least five.
- In the ring of [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) with coefficients in $\mathbb F_q$, monicity means leading coefficient one, and [Irreducible elements in a monoid](../../../../../Algebra/divisibility-and-gcd/irreducible-elements.md) gives the factorization condition on both $f$ and its composition; [Composition of regular functions](../../../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/comp.md) specializes in one variable to the substitution $x\mapsto x^3-\tau x$.
- The [Möbius function](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md) supplies the divisor weights in $I$; the [Legendre symbol](../../../../../NumberTheory/congruences/power-residues-reciprocity/legendre-symbol-and-euler-s-criterion/legendre-symbol.md) is taken with denominator $3$ and numerator $q$.

## Proof depends on

- Capelli’s lemma, recalled as Lemma 4 (v1, p. 6), says that for a root $\beta$ of a degree-$n$ irreducible $f$, the composition is irreducible over $\mathbb F_q$ exactly when $x^3-\tau x-\beta$ is irreducible over $\mathbb F_{q^n}$.
- Lemma 8 (v1, p. 8) in its odd-characteristic form gives the number $U_r$ of $\beta\in\mathbb F_{q^r}$ with irreducible cubic fiber as $U_r=(q^r-\varepsilon^r)/3$: the denominator is $1$, there is no triple root, and the discriminant conic $y^2=4\tau^3-27\beta^2$ has $q^r+1$ projective points, of which $1+\varepsilon^r$ are at infinity (proof of Theorem 13, p. 12).
- Equation (1) (v1, p. 6) uses the [Möbius inversion formula for divisor sums](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md) on the part of the degree prime to three to count degree-$n$ roots, which contribute $n$ per monic irreducible; equation (3) (p. 9) rewrites the resulting sum over $d\mid n$, $3\nmid d$, in terms of $m$ and $n_3$.

## Expansion

Formalize the count for the specified cubic substitution, including the divisor-polynomial evaluation at the sign $\varepsilon$.

## Sources

- Sandro Mattarei and Marco Pizzato, [*Irreducible polynomials from a cubic transformation*](https://doi.org/10.1016/j.ffa.2022.102111), *Finite Fields and Their Applications* **84** (2022), article 102111. Locators for [arXiv:2111.04166v1](https://arxiv.org/abs/2111.04166v1): counted inputs, p. 2; Lemma 4 and (1), p. 6; Lemma 8, p. 8; (2)–(3) and the convention for $n_3$, p. 9; Theorem 13 and proof, p. 12. As Mattarei and Pizzato recall immediately before the theorem, W. M. Chu’s Theorem 4 treats the special case $\tau=3$.
