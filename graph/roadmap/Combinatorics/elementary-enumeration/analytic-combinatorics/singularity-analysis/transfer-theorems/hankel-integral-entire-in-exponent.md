# The Hankel contour integral is entire in its exponent

Let $\mathcal H_1$ be the [unit Hankel contour](hankel-scaled-contour-integral.md) and use the same integrand $K_s(t)=e^{-t}\exp(-s\operatorname{Log}(-t))$. The function

$$s\longmapsto \int_{\mathcal H_1}K_s(t)\,dt$$

is holomorphic on the whole complex plane.

## Depends on

- [The scaled Hankel contour and its integrand](hankel-scaled-contour-integral.md), with scale $1$.

## Proof depends on

- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md), on the compact paths obtained by truncating both rays at $\operatorname{Re}t=R$, where the exponential series in $s$ can be integrated termwise.
- [Integrability of $e^{-x}x^n$ on $(0,\infty)$](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-integral/integrable-on-exp-neg-mul-pow.md). For an integer $N\geq 0$ bounding $|\operatorname{Re}s|$ and $|\operatorname{Im}s|$ on a compact set, either ray has $|K_s(x\pm i)|\leq e^{\pi N}e^{-x}(1+x)^N$.
- [Locally uniform limits of holomorphic functions are holomorphic](../../../../../Analysis/complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md), applied using the compact-uniform bound on the discarded tails as $R\to\infty$.

## Sources

- E. T. Whittaker and G. N. Watson, [*A Course of Modern Analysis*](https://archive.org/download/courseofmodernan00whit/courseofmodernan00whit.pdf), 3rd ed., Cambridge University Press, 1920, §12.22, pp. 244–245. The Hankel integral of $(-t)^{z-1}e^{-t}$ is analytic for all $z$ (p. 245); here $z=1-s$, with the branch specified on p. 244.
