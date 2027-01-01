# Lifting products of sections in positive curvature

Let $X$ be a compact complex manifold, $Y\subset X$ a subvariety and $L$ a hermitian holomorphic line bundle
on $X$ with positive curvature form. Fix holomorphic sections $s_1,\ldots,s_r$ of $L|_Y$ and $\varepsilon>0$.
For nonnegative integers $\alpha_i$ with $k=\sum_i\alpha_i$ sufficiently large, there is a holomorphic section
$u$ of $L^{\otimes k}$ on $X$ such that, in the induced sup norms,

$$u|_Y=\prod_i s_i^{\alpha_i},\qquad
\|u\|_{\sup,X}\le e^{\varepsilon k}\prod_i\|s_i\|_{\sup,Y}^{\alpha_i}.$$

Factors with exponent zero are omitted.

## Depends on

- [Hermitian holomorphic line bundles in local frames](hermitian-lines.md)
- [Holomorphic section of a tensor product of line-bundle powers](section.md)
- [Pointwise norm in the tensor product metric](pointwise-norm.md)

## Proof depends on

- [L² estimates for the ∂̄ operator](../../birational-geometry/l2-extension-and-currents/l2-estimates-for-the-dbar-operator.md)
- [Gromov's inequality](gromov-inequality.md)
- [One neighbourhood for lifts of section products](one-neighbourhood-for-lifts-of-section-products.md)
- [Cutoff correction preserving restriction to a subvariety](cutoff-correction-preserving-restriction.md)
- [A polynomial divided by the exponential tends to zero](../../../Analysis/asymptotic-analysis/growth-rates-and-asymptotic-scales/polynomial-growth-is-slower-than-exponential-gro/a-polynomial-divided-by-the-exponential-tends-to.md), at $x=bk$ with $b=\varepsilon/2$, for absorbing $C'(k+1)^{\dim X}$.

## Expansion

Check the metric conventions and the weighted limit in (2.3)–(2.5) against the source. Normalize the nonzero factors and use blocks with $\eta=\varepsilon/2$ on a single neighbourhood. The cutoff correction gives a global $L^2$ bound with a constant independent of $k$ and the product. Gromov's inequality with $p=2$ costs only a factor $C'(k+1)^{\dim X}$, absorbed by the remaining exponential. Restore the original norms and compare the argument with (2.6)–(2.7). A zero factor of positive exponent gives the zero lift.

## Sources

- Shouwu Zhang, [*Positive Line Bundles on Arithmetic Varieties*](https://web.math.princeton.edu/~shouwu/publications/plav.pdf), *Journal of the American Mathematical Society* **8** (1995), 187–221, (2.1)–(2.4), pp. 193–194, especially Theorem (2.2); (2.5)–(2.7), pp. 195–197.
