# When squaring the variable makes an irreducible quadratic reducible

Let $c,d\in\mathbb Z$ with $d>0$. For the indeterminate $x$, set

$$
f(x)=x(x+d)+c,\qquad F(x)=f(x^2)=x^4+dx^2+c.
$$

Reducibility is over $\mathbb Q$: a polynomial is reducible here if it factors into two polynomials of positive degree in $\mathbb Q[x]$.

1. The quadratic $f$ is reducible if and only if there exists $r\in\mathbb Z$ such that $c=-r(r+d)$.
2. The quadratic $f$ is irreducible and the quartic $F$ is reducible if and only if there exists $s\in\mathbb Z$ such that

$$
s>0,\qquad s^2\equiv d\pmod{2},\qquad c=\left(\frac{s^2+d}{2}\right)^2.
$$

The congruence makes the quotient in the last condition an integer. The second test describes loss of irreducibility under substitution. If $f$ is already reducible, substituting $x^2$ into its factors also makes $F$ reducible.

## Depends on

- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md), for polynomials over $\mathbb Z$ and $\mathbb Q$ and substitution of $x^2$.
- [Irreducible elements in a monoid](../../divisibility-and-gcd/irreducible-elements.md), applied in $\mathbb Q[x]$, where the units are the nonzero constants.

## Proof depends on

- [Rational roots of a monic integer quadratic are integers](monic-integer-quadratic-rational-roots.md), for passing from a rational root to an integer root in part 1.
- [Conjugate quadratic factors after square substitution](square-substitution-conjugate-quadratic-factors.md), for the form of the factors in the forward direction of part 2.
- [Rational roots at the square-substitution parameters](square-substitution-zero-parameter-roots.md), for ruling out $s=0$ in the forward direction and ruling out all rational roots in the converse.

## Proof

A quadratic over $\mathbb Q$ is reducible exactly when it has a rational root: a nontrivial factorization must have a linear factor, and a rational root gives a linear factor by the factor theorem. Every rational root of $f$ is an integer by the monic root lemma. For an integer $r$, evaluating $f$ at $r$ gives $f(r)=0$ exactly when $c=-r(r+d)$. This proves part 1, including $c=0$ by taking $r=0$.

For part 2, suppose $f$ is irreducible and $F$ is reducible. The conjugate-factor lemma gives integers $u,t$ with

$$
F(x)=(x^2+ux+t)(x^2-ux+t)=x^4+(2t-u^2)x^2+t^2.
$$

Comparing coefficients gives $2t-u^2=d$ and $t^2=c$. With $s=|u|$, this yields $t=(s^2+d)/2$ and $s^2\equiv d\pmod{2}$. If $s=0$, the root lemma for these parameters gives the rational root $-d/2$ of $f$, contradicting irreducibility. Thus $s>0$.

Conversely, suppose $s$ satisfies the three conditions in part 2 and set $t=(s^2+d)/2$. The root lemma for these parameters says that $f=x(x+d)+t^2$ has no rational root, since $s>0$. Hence $f$ is irreducible. The product $(x^2+sx+t)(x^2-sx+t)$ equals $F$ because $2t-s^2=d$ and $t^2=c$, so $F$ is reducible.

## Sources

- Lenny Jones and Alicia Lamarche, [*The irreducibility of polynomials related to a question of Schur*](https://doi.org/10.2140/involve.2016.9.453), *Involve* **9** (2016), no. 3, 453–464. [Publisher PDF](https://msp.org/involve/2016/9-3/involve-v9-n3-p09-s.pdf): Theorem 3.2(1)–(2) and equations (3-1)–(3-3), printed p. 457; the reducibility convention is on printed p. 453 and $F(x)=f(x^2)$ is defined on printed p. 454.
