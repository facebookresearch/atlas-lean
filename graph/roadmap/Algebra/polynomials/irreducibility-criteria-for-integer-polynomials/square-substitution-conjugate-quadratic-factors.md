# Conjugate quadratic factors after square substitution

Let $c,d\in\mathbb Z$ with $d>0$. Set $f(x)=x^2+dx+c$ and $F(x)=f(x^2)$. Suppose $f$ is irreducible in $\mathbb Q[x]$ but $F$ is a product of two positive-degree polynomials in $\mathbb Q[x]$. Then there exist $u,t\in\mathbb Z$ such that

$$
F(x)=(x^2+ux+t)(x^2-ux+t).
$$

## Depends on

- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md), for polynomial substitution and factorization.
- [Irreducible elements in a monoid](../../divisibility-and-gcd/irreducible-elements.md), applied in $\mathbb Q[x]$.

## Proof depends on

- [Field theory reading route](../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), §1 for minimal polynomials, degrees of generated fields, the tower law, and the two conjugate roots of an irreducible quadratic over $\mathbb Q$.
- [Integrality via the coefficients of the minimal polynomial](../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/is-integral-iff-coeff-mem-range.md), for the integer coefficients of the monic minimal polynomial of a root of $F$.

## Proof

Choose a root $\beta$ of a positive-degree proper factor of $F$ in an algebraic closure of $\mathbb Q$. Its degree over $\mathbb Q$ is at most three. Put $\alpha=\beta^2$, so $f(\alpha)=0$. Since $f$ is irreducible of degree two, the field $K=\mathbb Q(\alpha)$ has degree two over $\mathbb Q$. The inclusion $K\subseteq\mathbb Q(\beta)$ forces the degree of $\mathbb Q(\beta)$ over $\mathbb Q$ to be a multiple of two. It is therefore two, so $\mathbb Q(\beta)=K$. This is the needed direction of the composition criterion in this quadratic case.

Let $z\mapsto z'$ denote the nonidentity $\mathbb Q$-automorphism of $K$. The other root of $f$ is $\alpha'=-d-\alpha$, and $(\beta')^2=\alpha'$. Thus

$$
\begin{aligned}
F(x)&=(x^2-\alpha)(x^2-\alpha')\\
&=\bigl((x+\beta)(x+\beta')\bigr)\bigl((x-\beta)(x-\beta')\bigr)\\
&=(x^2+ux+t)(x^2-ux+t),
\end{aligned}
$$

where $u=\beta+\beta'$ and $t=\beta\beta'$. These are the two quadratic norm factors. The polynomial $x^2-ux+t$ has rational coefficients because $u$ and $t$ are fixed by conjugation. It is the monic minimal polynomial of $\beta$ over $\mathbb Q$, since it vanishes at $\beta$ and $\beta$ has degree two. Moreover, $\beta$ is integral over $\mathbb Z$ because it is a root of the monic integer polynomial $F$. The minimal-polynomial integrality criterion gives $u,t\in\mathbb Z$.

## Sources

- Lenny Jones and Alicia Lamarche, [*The irreducibility of polynomials related to a question of Schur*](https://msp.org/involve/2016/9-3/involve-v9-n3-p09-s.pdf), *Involve* **9** (2016), no. 3, 453–464. Theorem 2.1, printed p. 455, gives the composition criterion and norm factorization; the proof of Theorem 3.2(2), equations (3-1)–(3-2), printed p. 457, specializes it to these quadratic factors.
