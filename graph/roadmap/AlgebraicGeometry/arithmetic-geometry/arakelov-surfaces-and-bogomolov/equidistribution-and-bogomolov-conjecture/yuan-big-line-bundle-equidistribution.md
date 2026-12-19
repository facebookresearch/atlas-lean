# Yuan's equidistribution theorem at all places

Yuan's equidistribution theorem extends Szpiro–Ullmo–Zhang equidistribution to all archimedean and non-archimedean Berkovich places for any semipositive adelic line bundle with ample generic fiber, powered by Yuan's bigness inequality for arithmetic volumes.

**Theorem (Yuan, 2008, Theorem 3.1 — Archimedean and non-archimedean equidistribution).** Let $K$ be a number field, let $X$ be a projective geometrically integral variety over $K$ of dimension $d \ge 1$, and let $\overline{L}$ be an integrable semipositive adelically metrized line bundle on $X$ whose underlying line bundle $L$ is ample (so $\deg_L(X) > 0$). Let $(x_n)_{n \ge 1}$ be a generic sequence of small algebraic points in $X(\overline{K})$, i.e. $h_{\overline{L}}(x_n) \to h_{\overline{L}}(X)/((d+1)\deg_L(X))$. Then for every place $v$ of $K$ (archimedean or non-archimedean), letting $X_v^{\mathrm{an}}$ denote the Berkovich analytification of $X_{K_v}$ and $c_1(\overline{L})_v^d$ the Chambert-Loir measure on $X_v^{\mathrm{an}}$, the Galois-orbit probability measures $\delta_{O(x_n), v}$ converge weakly on $X_v^{\mathrm{an}}$ to the normalized Chambert-Loir measure: for every continuous function $f \in C^0(X_v^{\mathrm{an}})$,

$$
\lim_{n \to \infty} \frac{1}{|O(x_n)|} \sum_{y \in O(x_n)} f(y) = \frac{1}{\deg_L(X)} \int_{X_v^{\mathrm{an}}} f\,c_1(\overline{L})_v^d.
$$

## Expansion

Define adelic metrics on a line bundle over $X$ (used without definition in Yuan, §5.1, citing Zhang).

Define semipositive adelic metrics (Yuan, §5.1).

Define integrable adelically metrized line bundles (Yuan, §5.1).

Define the Chambert-Loir measure $c_1(\overline L)_v^d$ on $X_v^{\mathrm{an}}$ (used without definition in Yuan, §5.1, citing Chambert-Loir).

Prove that every finite extension of $K_v$ is isomorphic to the completion of some finite extension of $K$ at a place over $v$ (used without proof in Yuan, §5.1, citing Serre, *Local fields*, p. 30, Exercise 2).

Prove that, if $f$ is a real function on $X_v^{\mathrm{an}}$ that is smooth (extends to a smooth function on a projective manifold containing $X_v(\mathbb C)$) if $v$ is archimedean and a [model function](model-functions.md) if $v$ is non-archimedean, $\epsilon>0$ is real (rational if $v$ is non-archimedean), and $\overline L(\epsilon f)$ is $L$ with the metric $\|s\|'_v=\|s\|_ve^{-\epsilon f}$ at $v$ and the metric of $\overline L$ at every other place, then for every algebraic point $x$, $h_{\overline L(\epsilon f)}(x)=h_{\overline L}(x)+\frac{\epsilon}{\deg(x)}\sum_{z\in O(x)}f(z)$, where $O(x)$ is the Galois orbit of $x$, viewed in $X_v^{\mathrm{an}}$ (stated without proof in Yuan, §5.2).

Prove that, for such $f$ and $\epsilon$, $h_{\overline L(\epsilon f)}(X)=h_{\overline L}(X)+\frac{\epsilon}{\deg_L(X)}\int_{X_v^{\mathrm{an}}}f\,c_1(\overline L)_v^d+O(\epsilon^2)$ (stated without proof in Yuan, §5.2).

## Depends on

- [Generic sequences of small algebraic points](generic-sequence-of-small-points.md)
- [Szpiro–Ullmo–Zhang arithmetic equidistribution theorem](szpiro-ullmo-zhang-equidistribution.md)
- [Yuan's inequality for arithmetic volumes](../../../arakelov-geometry/arithmetic-volumes/yuan-inequality.md)

## Proof depends on

- [Yuan's inequality for arithmetic volumes](../../../arakelov-geometry/arithmetic-volumes/yuan-inequality.md)
- [Generic sequences of small algebraic points](generic-sequence-of-small-points.md)
- [Adelic-volume bound for an archimedean twist](archimedean-twisted-adelic-volume-bound.md)
- [Model functions on a compact strictly analytic Berkovich space](model-functions.md)
- [Uniform density of model functions](gubler-density-of-model-functions.md)
- [Global-model realization of formal metrics](global-model-realization-of-formal-metrics.md)
- [Variational inequality for generic small points](variational-inequality-for-small-points.md)

## Sources

- Xinyi Yuan, *Big line bundles over arithmetic varieties*, Inventiones Mathematicae 173 (2008), no. 3, 603–649, Theorem 3.1, <https://doi.org/10.1007/s00222-008-0127-9>.
- Antoine Chambert-Loir, *Mesures et équidistribution sur les espaces de Berkovich*, Journal für die reine und angewandte Mathematik 595 (2006), 215–235, <https://doi.org/10.1515/CRELLE.2006.049>.
- J.-P. Serre, *Local fields*, Graduate Texts in Mathematics 67, Springer, 1979, Chapter II, Exercise 2, p. 30.
