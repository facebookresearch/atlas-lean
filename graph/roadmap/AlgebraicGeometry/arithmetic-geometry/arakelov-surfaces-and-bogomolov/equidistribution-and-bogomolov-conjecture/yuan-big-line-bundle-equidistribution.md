# Yuan's equidistribution theorem at all places

Yuan's equidistribution theorem extends Szpiro–Ullmo–Zhang equidistribution to all archimedean and non-archimedean Berkovich places for any semipositive adelic line bundle with ample generic fiber, powered by Yuan's bigness inequality for arithmetic volumes.

**Theorem (Yuan, 2008, Theorem 3.1 — Archimedean and non-archimedean equidistribution).** Let $K$ be a number field, let $X$ be a projective geometrically integral variety over $K$ of dimension $d \ge 1$, and let $\overline{L}$ be an integrable semipositive adelically metrized line bundle on $X$ whose underlying line bundle $L$ is ample (so $\deg_L(X) > 0$). Let $(x_n)_{n \ge 1}$ be a generic sequence of small algebraic points in $X(\overline{K})$, i.e. $h_{\overline{L}}(x_n) \to h_{\overline{L}}(X)/((d+1)\deg_L(X))$. Then for every place $v$ of $K$ (archimedean or non-archimedean), letting $X_v^{\mathrm{an}}$ denote the Berkovich analytification of $X_{K_v}$ and $c_1(\overline{L})_v^d$ the Chambert-Loir measure on $X_v^{\mathrm{an}}$, the Galois-orbit probability measures $\delta_{O(x_n), v}$ converge weakly on $X_v^{\mathrm{an}}$ to the normalized Chambert-Loir measure: for every continuous function $f \in C^0(X_v^{\mathrm{an}})$,

$$
\lim_{n \to \infty} \frac{1}{|O(x_n)|} \sum_{y \in O(x_n)} f(y) = \frac{1}{\deg_L(X)} \int_{X_v^{\mathrm{an}}} f\,c_1(\overline{L})_v^d.
$$

## Expansion

Yuan's proof replaces Zhang's smooth positive-curvature hypothesis with Yuan's bigness inequality for differences of nef Hermitian line bundles, enabling arbitrary continuous perturbations at both archimedean and non-archimedean places. Required sub-nodes include:

- Chambert-Loir measures $c_1(\overline{L})_v^d$ on Berkovich spaces $X_v^{\mathrm{an}}$;
- Yuan's bigness inequality $\widehat{\operatorname{vol}}(\overline{L} - \overline{M}) \ge \overline{L}^{d+1} - (d+1)\overline{L}^d \cdot \overline{M}$ (already in the graph under `arithmetic-volumes/yuan-inequality.md`);
- variational inequality for continuous model-function perturbations $f$ on $X_v^{\mathrm{an}}$ using Yuan's inequality and density of model functions in $C^0(X_v^{\mathrm{an}})$ (Gubler / Yuan 2008, §3).

## Depends on

- [Szpiro–Ullmo–Zhang arithmetic equidistribution theorem](szpiro-ullmo-zhang-equidistribution.md)
- [Yuan's inequality for arithmetic volumes](../../../arakelov-geometry/arithmetic-volumes/yuan-inequality.md)
- [Dominated model approximations make the completed point height admissible](../../../arakelov-geometry/adelic-metrics-and-heights/admissible.md)

## Proof depends on

- [Yuan's inequality for arithmetic volumes](../../../arakelov-geometry/arithmetic-volumes/yuan-inequality.md)
- [Generic sequences of small algebraic points](generic-sequence-of-small-points.md)
- [Dominated model approximations make the completed point height admissible](../../../arakelov-geometry/adelic-metrics-and-heights/admissible.md)

## Sources

- Xinyi Yuan, *Big line bundles over arithmetic varieties*, Inventiones Mathematicae 173 (2008), no. 3, 603–649, Theorem 3.1, <https://doi.org/10.1007/s00222-008-0127-9>.
- Antoine Chambert-Loir, *Mesures et équidistribution sur les espaces de Berkovich*, Journal für die reine und angewandte Mathematik 595 (2006), 215–235, <https://doi.org/10.1515/CRELLE.2006.049>.
