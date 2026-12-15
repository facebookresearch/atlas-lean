# A simple zero moves holomorphically

Let $H$ be holomorphic on a neighbourhood of $(z_0,u_0)\in\mathbb C^2$. If $H(z_0,u_0)=0$ and $\partial_z H(z_0,u_0)\ne0$, then there is a neighbourhood $U$ of $u_0$ and a unique holomorphic function $\rho:U\to\mathbb C$ with $\rho(u_0)=z_0$ and

$$
H(\rho(u),u)=0\qquad(u\in U).
$$

The uniqueness is local among holomorphic solutions through $(z_0,u_0)$.

## Depends on

- [Holomorphic Germs At](../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/holomorphic-germs-at.md)

## Proof depends on

None.

## Proof outline

Write $f(u,z)=H(z,u)$ near $(u_0,z_0)\in\mathbb C\times\mathbb C$, with the parameter first. Since $H$ is holomorphic there, $f$ is $C^1$ over $\mathbb C$ at $(u_0,z_0)$, and its derivative there, restricted to the second factor, is multiplication by $\partial_zH(z_0,u_0)\ne0$, an invertible linear map. The complex implicit function theorem (Mathlib's `ContDiffAt.implicitFunction` over `RCLike 𝕜`, with `𝕜 = ℂ`, recorded as this page's counterpart) gives a function $\rho$ near $u_0$ with $\rho(u_0)=z_0$ and $H(\rho(u),u)=0$ for $u$ near $u_0$. It is $C^1$ over $\mathbb C$ at $u_0$, so it is complex differentiable, hence holomorphic, on a neighbourhood $U$ of $u_0$. Near $(z_0,u_0)$ the zeros of $H$ are exactly the points $(\rho(u),u)$, so a holomorphic solution through $(z_0,u_0)$, being continuous, agrees with $\rho$ near $u_0$.

The source proves the theorem instead with a small circle on which $H(\cdot,u_0)$ has one simple zero: Rouché's theorem keeps one zero for nearby parameters, and a contour integral that is holomorphic in the parameter represents it.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Appendix B.5, Theorem B.4 and Note B.16(i), p. 753](https://ac.cs.princeton.edu/home/AC.pdf).
