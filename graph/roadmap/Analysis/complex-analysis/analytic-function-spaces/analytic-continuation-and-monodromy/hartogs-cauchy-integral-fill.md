# Cauchy integral on the inner Hartogs polydisc

For $r>0$ let $D_r=\{\zeta\in\mathbb C:|\zeta|<r\}$, and let $D_r^k$ be its $k$-fold product. Let $k\ge 1$ be an integer, let $a,b\in(0,1)$ be real, and let $H_k(a,b)\subset D_1\times D_1^k$ be the Hartogs figure with one annular coordinate. Given a complex Fréchet differentiable function $f:H_k(a,b)\to\mathbb C$ and a real number $a<c<1$, define $F_c:D_c\times D_1^k\to\mathbb C$ by

$$F_c(z,w)=\frac{1}{2\pi}\int_0^{2\pi}\frac{c e^{it} f(c e^{it},w)}{c e^{it}-z}\,dt.$$

Here $i$ is the imaginary unit, and the integral is the ordinary Riemann integral in the real variable $t$, taken on the real and imaginary parts separately. The circle is parametrized counterclockwise. The integrand is continuous because $|z|<c$ and $(c e^{it},w)$ lies on the annular side of $H_k(a,b)$ for every $t$.

## Depends on

- [Hartogs figure with one annular coordinate](hartogs-figure-one-annular-coordinate.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

None.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables: A Whirlwind Tour of the Subject*](https://www.jirka.org/scv/scv.pdf), textbook, v4.5 (December 9, 2026), §2.1, proof of Theorem 2.1.4, p. 49, the defining contour integral with $m=1$.
