# Finite exceptional set for the Hoshi–Miyake quadratic transform

**Lemma (Hoshi–Miyake, equation (3.3) and the calculation preceding Corollary 3.5).** Let $M$ be an infinite field of characteristic different from two, fix an algebraic closure of $M$, and take $a,b\in M$ for which $f(X)=X^4+aX^2+bX+b$ is separable. Put

$$
\begin{aligned}
P(p)&=-2(a^2-4b)+6bp+ap^2,\\
Q(p)&=-8b^2-8abp-2(a^2-4b)p^2+bp^3,\\
R(p)&=a^4-8a^2b+16b^2+8ab^2+2b(a^2-4b)p\\
&\quad+a(a^2-4b)p^2-abp^3+bp^4.
\end{aligned}
$$

For $p\in M$ with $Q(p)R(p)\ne0$, define

$$
h_p(X)=X^4+\frac{P(p)Q(p)^2}{R(p)^2}X^2+\frac{Q(p)^4}{R(p)^3}(X+1).
$$

For all but finitely many $p\in M$, the quartic $h_p$ is defined and separable, and its splitting field inside the chosen algebraic closure equals that of $f$.

**Proof.** The quadratic coefficient formulas realize $h_p$ by a root substitution over $M$. Write $D$ for the discriminant of $f$ and put

$$
S(p)=p^6+8ap^4+16(a^2-4b)p^2-64b^2.
$$

The calculation on p. 13 gives the discriminant of $h_p$ as

$$
\frac{D\,Q(p)^{12}S(p)^2}{R(p)^{12}}.
$$

Thus $Q(p)R(p)S(p)\ne0$ ensures that $h_p$ is defined and separable. The specialization argument on the same page gives equality of the splitting fields for those inputs. Separability of $f$ forces $b\ne0$: if $b=0$, then $X^2$ divides $f$. Consequently $Q$ and $R$ have nonzero leading terms $bp^3$ and $bp^4$, respectively, and $S$ is monic of degree six. Hence $QRS$ is a nonzero polynomial in $M[p]$, so its roots exclude only finitely many inputs.

## Depends on

- [Every polynomial over a field has a splitting field](../../../../extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)

## Proof depends on

- [Quadratic coefficient formulas for the Hoshi–Miyake quartic](quadratic-coefficient-formulas.md)
- [The discriminant as a symmetric function of the roots](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/discriminant.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)

## Sources

- Akinari Hoshi and Katsuya Miyake, *On the field intersection problem of quartic generic polynomials via formal Tschirnhausen transformation*, *Commentarii Mathematici Universitatis Sancti Pauli* **58** (2009), no. 1, 51–89 (Zbl 1236.11090). [arXiv:0812.4807v3](https://arxiv.org/pdf/0812.4807v3), Theorem 3.3(i) and (3.3), p. 12; §3.1, discriminant and specialization calculation immediately preceding Corollary 3.5, p. 13.
