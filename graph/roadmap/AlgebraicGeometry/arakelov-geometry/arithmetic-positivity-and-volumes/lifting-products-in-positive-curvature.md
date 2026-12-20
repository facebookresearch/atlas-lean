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

## Expansion

Separate the curvature bound and the $L^2$ estimate for $\bar\partial$ in (2.3)–(2.4) from the weighted limit in (2.5).
Link the cutoff correction vanishing on $Y$, the passage from the $L^2$ bound to a sup bound in (2.6), and the grouping
of the fixed products into blocks in (2.7).

## Sources

- Shouwu Zhang, [*Positive Line Bundles on Arithmetic Varieties*](https://web.math.princeton.edu/~shouwu/publications/plav.pdf), *Journal of the American Mathematical Society* **8** (1995), 187–221, (2.1)–(2.4), pp. 193–194, especially Theorem (2.2); (2.5)–(2.7), pp. 195–197.
