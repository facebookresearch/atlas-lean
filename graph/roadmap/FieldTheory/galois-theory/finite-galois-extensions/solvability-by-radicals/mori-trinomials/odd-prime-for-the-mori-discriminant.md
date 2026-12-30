# A prime of odd valuation in the Mori discriminant

Take $g\ge1$, $n=2g+1$, an odd prime $p$ not dividing $g$, and integers $b,c$ with $p\nmid b$, $c$ odd and $\gcd(b,c)=\gcd(b,n)=\gcd(c,g)=1$. Let $f=X^n-bX-pc/4$ and $u=2^n f(X/2)$. Assume $\Delta(f)$ is not a square in $\mathbb Q$.

Then

$$
\Delta(u)=2^{2g(2g-1)} D_0,\quad
D_0=(-1)^g\big(n^n(pc)^{2g}-2^{6g}g^{2g} b^n\big)\equiv1\pmod4.
$$

There is an odd prime $\ell$ with odd valuation in $\Delta(u)$, not dividing $gnbpc$. Modulo each such prime $u$ has exactly one double root and otherwise simple roots over the algebraic closure.

## Depends on

- [The discriminant as a symmetric function of the roots](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/discriminant.md)

## Proof depends on

- [The discriminant of a monic trinomial](../../../../../Algebra/polynomials/irreducibility-criteria-for-integer-polynomials/factorization-of-integer-trinomials-with-prime-p/trinomial-discriminant.md)
- Unique prime factorization of a nonzero integer up to sign.
- Over a field, a polynomial has a repeated root exactly where it and its derivative vanish; a nonzero second derivative there forces multiplicity two.

## Expansion

Check the source for the scaling convention. Rule out both signs of a square when selecting the odd prime. Work with $f$ modulo that prime before rescaling its roots.

## Sources

- Yuri G. Zarhin, *Galois groups of Mori trinomials and hyperelliptic curves with big monodromy*, DOI 10.1007/s40879-015-0048-2, for the Mori trinomial setting.
