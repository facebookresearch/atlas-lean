# Kakeya maximal estimate with every positive power loss

For a unit vector $\omega\in\mathbb R^n$, center $x$, and $0<\delta\leq1$, let $T_\delta(\omega,x)$ be the union of open Euclidean radius-$\delta$ balls centered at $x+t\omega$ for $-1/2\leq t\leq1/2$, and let $K_\delta f(\omega)=\sup_x |T_\delta(\omega,x)|^{-1}\int_{T_\delta(\omega,x)} |f|$. The *Kakeya maximal conjecture* asserts that for every integer $n\geq2$ and $\varepsilon>0$ there is $C>0$ such that for every $0<\delta\leq1$ and $f\in L^n(\mathbb R^n)$, $\|K_\delta f\|_{L^n(\sigma)}\leq C\delta^{-\varepsilon}\|f\|_n$, where $\sigma$ is surface measure on the Euclidean unit sphere.

## Remarks

Wang and Zahl record the case $n=2$: "The Kakeya set conjecture and Kakeya maximal conjecture were proved for $n=2$ by Davies [10] and Cordoba [9], respectively." (*J. Amer. Math. Soc.* 39 (2026), Section 1). Their 2025 preprint, which proves the three-dimensional Kakeya set conjecture, says of this one: "While we do not resolve the Kakeya maximal function conjecture in $\mathbb{R}^3$, the weaker statement given in Theorem 1.2 is nonetheless sufficient to obtain Theorem 1.1." (Section 1). See also [the Kakeya conjecture on the Hausdorff dimension of Kakeya sets](full-hausdorff-dimension-every-euclidean-kakeya-set.md).

Wang and Zahl's formulation (*J. Amer. Math. Soc.* 39 (2026), Section 1): "the Kakeya maximal function conjecture: let $\delta>0$ and let $\mathbb{T}$ be a set of $1\times\delta$ tubes in $\mathbb{R}^{n}$ whose coaxial lines point in $\delta$-separated directions. Then the tubes must be almost disjoint, in the sense that for every $1\leq d\leq n$ and every $\varepsilon>0$, there exists $C=C(n,d,\varepsilon)$ (independent of $\delta$) so that"

$$
\Big\|\sum_{T\in\mathbb{T}}\chi_{T}\Big\|_{\frac{d}{d-1}}\leq C\Big(\frac{1}{\delta}\Big)^{\frac{n}{d}-1+\varepsilon}\Big(\sum_{T\in\mathbb{T}}|T|\Big)^{\frac{d-1}{d}}.\qquad(1.1)
$$

An OpenAI manuscript claims a proof in every dimension, through bounds for overlapping tubes: "Random signs on disjoint frequency caps turn the square of the extension into a bound for overlaps of tubes. This proves the Kakeya maximal conjecture: the operator that takes f to the largest average of $|f|$ on a unit $\delta$-tube in each direction has norm $O_\varepsilon(\delta^{-\varepsilon})$ from $L^n(\mathbb R^n)$ to $L^n(S^{n-1})$ for every $\varepsilon>0$" (Section 1.1).

## Depends on

A tube is a neighborhood of the whole segment, including both ends; use the volume of that actual open tube in its average.

## Proof depends on

Uniform directional packing estimates for arbitrarily small tubes and recovery of the estimate for a supremum over centers.

## Expansion

Separate finite-direction tube bounds, passage to the directional surface integral, and measurability of the center supremum by continuity or a justified dense subfamily. Verify the scale power applies over the whole interval $(0,1]$.

## Sources

- H. Wang and J. Zahl, "Sticky Kakeya sets and the sticky Kakeya conjecture", *Journal of the American Mathematical Society* 39 (2026), 515–585, <https://doi.org/10.1090/jams/1067>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2210.09581v2.
- H. Wang and J. Zahl, "Sticky Kakeya sets and the sticky Kakeya conjecture", preprint arXiv:2210.09581v2 (2025), Abstract and Section 1, <https://arxiv.org/abs/2210.09581>.
- H. Wang and J. Zahl, "Volume estimates for unions of convex sets, and the Kakeya set conjecture in three dimensions", preprint arXiv:2502.17655v1 (2025), Section 1, <https://arxiv.org/abs/2502.17655>. The source is an unrefereed preprint.
- A. Córdoba, "The Kakeya Maximal Function and the Spherical Summation Multipliers", *American Journal of Mathematics* 99(1) (1977), 1–22, <https://doi.org/10.2307/2374006>: the case $n=2$.
- OpenAI, "Local smoothing for the Euclidean wave equation", manuscript dated 25 October 2026, Abstract and Section 1.1, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf>. The source is an unrefereed preprint.
