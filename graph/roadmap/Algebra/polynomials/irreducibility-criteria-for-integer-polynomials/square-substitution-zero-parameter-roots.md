# Rational roots at the square-substitution parameters

Let $d,s\in\mathbb Z$ with $d>0$ and $s^2\equiv d\pmod{2}$. Set $t=(s^2+d)/2\in\mathbb Z$ and $f(x)=x(x+d)+t^2\in\mathbb Z[x]$. For every $r\in\mathbb Q$, one has

$$
f(r)=0\quad\Longleftrightarrow\quad s=0\ \text{and}\ r=-d/2.
$$

When $s=0$, the congruence forces $d$ to be even, and $-d/2$ is a double root.

## Depends on

- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md), for the quadratic and its evaluation over $\mathbb Q$.

## Proof depends on

- [Rational roots of a monic integer quadratic are integers](monic-integer-quadratic-rational-roots.md), to reduce to the integer equation in the source.

## Proof

If $f(r)=0$, the monic root lemma gives $r\in\mathbb Z$. From $t^2=-r(r+d)$ and $2t=s^2+d$, we obtain $(s^2+d)^2=-4r(r+d)$. Completing the square rewrites this equation as

$$
(2r+d)^2+s^2(s^2+2d)=0.
$$

Both terms are nonnegative, and $s^2+2d>0$, so the second term vanishes only when $s=0$. The first then forces $2r+d=0$. Conversely, if $s=0$, then $d$ is even and $t=d/2$, so $f(x)=(x+d/2)^2$. In particular $-d/2$ is a double root.

## Sources

- Lenny Jones and Alicia Lamarche, [*The irreducibility of polynomials related to a question of Schur*](https://msp.org/involve/2016/9-3/involve-v9-n3-p09-s.pdf), *Involve* **9** (2016), no. 3, 453–464. The proof of Theorem 3.2(2), equation (3-3) and the paragraph immediately following it, printed p. 457, identifies the unique integer-root case.
