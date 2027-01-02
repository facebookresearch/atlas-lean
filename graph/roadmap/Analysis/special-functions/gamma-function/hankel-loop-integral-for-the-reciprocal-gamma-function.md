# Hankel's loop integral for the reciprocal gamma function

For $\varepsilon>0$ let $\mathcal C_\varepsilon$ be the following path around the half-line $[0,\infty)$: it runs from $+\infty$ to $\varepsilon$ on the upper side of the half-line, then once counterclockwise along the circle $|v|=\varepsilon$, and then from $\varepsilon$ to $+\infty$ on the lower side. On this path let

$$
(-v)^{-s}=|v|^{-s}e^{-is\arg(-v)},
$$

where $\arg(-v)$ is continuous along the path, is $0$ at $v=-\varepsilon$, $-\pi$ on the upper side and $\pi$ on the lower side. So on the two sides of the half-line the power is given by the two boundary values of the principal power $(-v)^{-s}$, which is holomorphic outside $[0,\infty)$. Then for all $s\in\mathbb C$ and $R>0$ the integral converges absolutely, does not depend on $\varepsilon$, and

$$
\int_{\mathcal C_\varepsilon}e^{-Rv}(-v)^{-s}\,dv=-2\pi i\,\frac{R^{s-1}}{\Gamma(s)},
$$

where $1/\Gamma$ is the entire function that is $0$ at $s=0,-1,-2,\ldots$

## Depends on

- [The reciprocal Gamma function is entire](reciprocal-gamma-entire.md)
- [Principal value of a complex power](../elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-value-of-a-complex-power.md)

## Proof depends on

- [Euler's reflection formula for the complex Gamma function](gamma-reflection-formula.md)
- [Cauchy's theorem for cycles](../../complex-analysis/cauchy-theory/the-general-cauchy-theorem-and-integral-formula/sum-curve-integral-eq-zero.md), for the independence of $\varepsilon$, first on paths at a positive distance from the half-line
- [Vanishing of closed-path integrals in the presence of a primitive](../../complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/closed-path-integrals-of-a-function-with-a-primitive.md), for the winding numbers of these paths
- [Holomorphic parameter integrals with a local integrable majorant](../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/holomorphic-integrals-with-local-measure-majorants.md), for the dependence on $s$
- Euler's integral $\Gamma(w)=\int_0^\infty e^{-y}y^{w-1}\,dy$ for $\operatorname{Re}w>0$ (`Complex.GammaIntegral` and `Complex.Gamma_eq_integral` in Mathlib), after the substitution $y=Rx$
- [Identity theorem for analytic functions](../../complex-analysis/cauchy-theory/identity-theorem-for-analytic-functions.md), for the passage from $\operatorname{Re}s<1$ to all $s$

## Expansion

First compare the statement and the orientation of the path with the cited formula. The proof shrinks the circle to the origin for $\operatorname{Re}s<1$, where the two sides of the half-line give two gamma integrals, and continues the result to all $s$.

## Sources

- F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*, §5.9(i), (5.9.2), <https://dlmf.nist.gov/5.9#E2>, for Hankel's loop integral (not read; unverified).

The formulation with a loop around the positive half-line and its proof are derived here.
