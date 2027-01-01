# Constant continuation at a finite zero endpoint

**Lemma (Teschl, §1.3, discussion after (1.25), pp. 9–10).** Let $f:\mathbb R\to\mathbb R$ be continuous, let $u_0\in\mathbb R$ satisfy $f(u_0)\ne0$, and let $J$ be the maximal open interval containing $u_0$ on which $f$ has no zero. Define the reciprocal time coordinate by

$$
F(u)=\int_{u_0}^{u}\frac{dv}{f(v)},\qquad u\in J.
$$

Since $1/f$ has constant sign on $J$, $F$ is strictly monotone and maps $J$ bijectively onto the open interval $F(J)$. Suppose $c$ is a finite endpoint of $J$ with $f(c)=0$ and $\tau=\lim_{u\to c,\,u\in J}F(u)$ is finite. Then $\tau$ is an endpoint of $F(J)$. Set $I=F(J)\cup[\tau,\infty)$ if $\tau=\sup F(J)$, and $I=(-\infty,\tau]\cup F(J)$ if $\tau=\inf F(J)$. On this open interval, the function $x:I\to\mathbb R$ given by $x(t)=F^{-1}(t)$ for $t\in F(J)$ and $x(t)=c$ for $t\in I\setminus F(J)$ is a $C^1$ solution of $x'=f(x)$.

## Depends on

- [Reciprocal time coordinate](reciprocal-time-coordinate.md)

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): gives $F'(u)=1/f(u)$ on $J$.
- [Inverse function theorem](../../../../calculus-in-normed-spaces/inverse-function-theorem.md): gives $x'(t)=f(x(t))$ for $t\in F(J)$, since $x(t)\in J$ and $F'(x(t))=1/f(x(t))\ne0$.
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): once the inverse is extended continuously by $x(\tau)=c$, the difference quotient between $\tau$ and an interior time equals the derivative at an intermediate time. That derivative tends to $f(c)=0$, matching the derivative of the constant piece.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=20), AMS Graduate Studies in Mathematics 140, §1.3, (1.20)–(1.25), p. 9, for the inverse solution and its endpoint limits; discussion immediately after (1.25), pp. 9–10, for continuation by a constant at a finite zero endpoint. The mean value theorem check at the join is not worked out there.
