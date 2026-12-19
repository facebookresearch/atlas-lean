# Quadratic coefficient formulas for the Hoshi–Miyake quartic

**Lemma (Hoshi–Miyake, Theorem 3.3(i), equation (3.3), and §3.2(i)).** Let $M$ be an infinite field of characteristic different from two. Fix $a,b\in M$ such that $f(X)=X^4+aX^2+bX+b$ has nonzero discriminant, and let $T_1,\ldots,T_4$ be its roots in an algebraic closure of $M$. For a parameter $p\in M$, put

$$
\begin{aligned}
P(p)&=-2(a^2-4b)+6bp+ap^2,\\
Q(p)&=-8b^2-8abp-2(a^2-4b)p^2+bp^3,\\
R(p)&=a^4-8a^2b+16b^2+8ab^2+2b(a^2-4b)p\\
&\quad+a(a^2-4b)p^2-abp^3+bp^4.
\end{aligned}
$$

If $Q(p)R(p)\ne0$, set $z=2Q(p)/R(p)$ and replace each $T_i$ by $U_i=z(a/2+pT_i/2+T_i^2)$. The monic polynomial with these transformed roots, counted with multiplicity, is

$$
\prod_{i=1}^4(X-U_i)=X^4+\frac{P(p)Q(p)^2}{R(p)^2}X^2+\frac{Q(p)^4}{R(p)^3}(X+1).
$$

**Derivation.** In §3.2(i), the vanishing cubic coefficient forces $x=az/2$ in the root substitution $x+yT_i+zT_i^2$. Writing $p=2y/z$, the authors equate the linear and constant coefficients to obtain $z=2Q(p)/R(p)$. Substituting this scale gives the two coefficients in (3.3).

## Depends on

- [The discriminant as a symmetric function of the roots](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/discriminant.md): the nonzero discriminant means the input has four distinct roots.

## Sources

- Akinari Hoshi and Katsuya Miyake, *On the field intersection problem of quartic generic polynomials via formal Tschirnhausen transformation*, *Commentarii Mathematici Universitatis Sancti Pauli* **58** (2009), no. 1, 51–89 (Zbl 1236.11090). [arXiv:0812.4807v3](https://arxiv.org/pdf/0812.4807v3), Theorem 3.3(i) and (3.3), p. 12; §3.2, (3.5) and case (i), pp. 15–16.
