# The Hankel contour integral is entire in its exponent

Let $\mathcal H_1$ be the [unit Hankel contour](hankel-scaled-contour-integral.md) and use the same integrand $K_s(t)=e^{-t}\exp(-s\operatorname{Log}(-t))$. The function

$$s\longmapsto \int_{\mathcal H_1}K_s(t)\,dt$$

is holomorphic on the whole complex plane. Truncating both rays at $\operatorname{Re}t=R$ gives entire functions of $s$ that converge to it uniformly on every compact set of exponents as $R\to\infty$.

## Depends on

- [The scaled Hankel contour and its integrand](hankel-scaled-contour-integral.md), with scale $1$.

## Proof depends on

- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md), on the compact truncated paths, where the exponential series in $s$ can be integrated termwise.
- [Integrability of $e^{-x}x^n$ on $(0,\infty)$](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-integral/integrable-on-exp-neg-mul-pow.md). For an integer $N\geq 0$ bounding $|\operatorname{Re}s|$ and $|\operatorname{Im}s|$ on a compact set, either ray has $|K_s(x\pm i)|\leq e^{\pi N}e^{-x}(1+x)^N$.
- [Locally uniform limits of holomorphic functions are holomorphic](../../../../../Analysis/complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md).

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), 1st ed., Cambridge University Press, 2009, §B.3, Note B.8, p. 745. Note B.8 invokes analytic continuation but does not state this lemma.
  The entireness statement and the compact-uniform truncation bound are derived from the rays in Eq. (14) and the locally uniform limit theorem above.
