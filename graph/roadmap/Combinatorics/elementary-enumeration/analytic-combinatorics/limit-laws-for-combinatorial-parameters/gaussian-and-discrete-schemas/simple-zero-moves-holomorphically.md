# A simple zero moves holomorphically

Let $H$ be holomorphic on a neighbourhood of $(z_0,u_0)\in\mathbb C^2$. If $H(z_0,u_0)=0$ and $\partial_z H(z_0,u_0)\ne0$, then there is a neighbourhood $U$ of $u_0$ and a unique holomorphic function $\rho:U\to\mathbb C$ with $\rho(u_0)=z_0$ and

$$
H(\rho(u),u)=0\qquad(u\in U).
$$

The uniqueness is local among holomorphic solutions through $(z_0,u_0)$.

## Depends on

- [Holomorphic Germs At](../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/holomorphic-germs-at.md)

## Proof depends on

- [Rouché's theorem on a disc](../../../../../Analysis/complex-analysis/cauchy-theory/rouch-s-theorem/rouche-closed-ball.md)

## Expansion

- A page, from a source that settles it, for the contour formula $\frac1{2\pi i}\oint_\gamma w\,\frac{\partial_wF(z,w)}{F(z,w)}\,dw$ for the sum of the zeros inside $\gamma$ (Note IV.39, p. 270), and for its holomorphic dependence on the parameter $z$.

## Proof outline

Translate $(z_0,u_0)$ to the origin and apply the analytic implicit-function theorem. Its proof chooses a small circle on which the unperturbed function has one simple zero, uses Rouché's theorem to retain one zero for nearby parameters, and represents that zero by a contour integral; the representation is holomorphic in the parameter.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Appendix B.5, Theorem B.4 and Note B.16(i), p. 753](https://ac.cs.princeton.edu/home/AC.pdf).
