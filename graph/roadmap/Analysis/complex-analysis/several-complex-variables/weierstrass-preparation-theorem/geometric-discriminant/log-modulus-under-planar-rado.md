# The log modulus is subharmonic under the planar Radó hypotheses

Let $B=\{z\in\mathbb C:|z-b|<R\}$ for $b\in\mathbb C$ and $R>0$. Let $f:B\to\mathbb C$ be continuous, not identically zero, and complex differentiable on $\{z\in B:f(z)\ne 0\}$. Set $u(z)=\log|f(z)|$, with $\log 0=-\infty$. Then $u$ is subharmonic in the following local sense: $\{z\in B:u(z)<c\}$ is open for every real $c$, and for every $a\in B$ there is an $r_a>0$ such that $\{z:|z-a|\le r_a\}\subseteq B$ and, for every $0<r<r_a$,

$$
u(a)\le \frac{1}{2\pi}\int_0^{2\pi}u(a+re^{i\theta})\,d\theta,
$$

where the integral is allowed to equal $-\infty$.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

None.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §2.4, proof of Theorem 2.4.12, p. 89.
