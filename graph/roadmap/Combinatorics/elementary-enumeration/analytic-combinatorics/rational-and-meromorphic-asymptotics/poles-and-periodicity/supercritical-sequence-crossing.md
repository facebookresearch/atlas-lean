# Crossing point of a supercritical sequence

Let $G(z)=\sum_{n\ge 1}g_nz^n$ have nonnegative real coefficients and radius of convergence $\rho\in(0,\infty]$, and suppose the relation $F=1/(1-G)$ is supercritical: $\lim_{x\uparrow\rho}G(x)>1$, the limit being taken in $[0,\infty]$ along the real interval $(0,\rho)$. Then there is exactly one real $\sigma$ with $0<\sigma<\rho$ and $G(\sigma)=1$. Moreover $G(x)<1$ for every real $x$ with $0\le x<\sigma$, and $G'(\sigma)>0$, where $G'$ is the derivative of the sum of the series, holomorphic on $|z|<\rho$.

## Depends on

- [Supercritical sequence generating function](../../is-supercritical-sequence.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§V.2.2, Definition V.1 and the paragraph on the radial limit, p. 294; proof of Theorem V.1, first paragraph, where $\sigma$ is well defined because $G$ increases continuously on $(0,\rho)$ and $G'(\sigma)>0$ by positivity of the coefficients, p. 294](https://ac.cs.princeton.edu/home/AC.pdf).
