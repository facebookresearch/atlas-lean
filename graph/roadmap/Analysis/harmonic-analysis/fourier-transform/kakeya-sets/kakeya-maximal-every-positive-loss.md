# Kakeya maximal estimate with every positive power loss

Wang and Zahl state the *Kakeya maximal function conjecture* (*J. Amer. Math. Soc.* 39 (2026), Section 1): "let $\delta>0$ and let $\mathbb{T}$ be a set of $1\times\delta$ tubes in $\mathbb{R}^{n}$ whose coaxial lines point in $\delta$-separated directions. Then the tubes must be almost disjoint, in the sense that for every $1\leq d\leq n$ and every $\varepsilon>0$, there exists $C=C(n,d,\varepsilon)$ (independent of $\delta$) so that"

$$
\Big\|\sum_{T\in\mathbb{T}}\chi_{T}\Big\|_{\frac{d}{d-1}}\leq C\Big(\frac{1}{\delta}\Big)^{\frac{n}{d}-1+\varepsilon}\Big(\sum_{T\in\mathbb{T}}|T|\Big)^{\frac{d-1}{d}}.\qquad(1.1)
$$

## Expansion

A good expansion gives pages for a $1\times\delta$ tube in $\mathbb R^n$, its coaxial line, and a family of tubes whose coaxial lines point in $\delta$-separated directions, and states the estimate (1.1) for each $1\le d\le n$ from them, following Wang and Zahl (Section 1). It gives its own page to the case $n=2$, which Wang and Zahl credit to Córdoba, following Córdoba (1977), and to the maximal-operator form quoted from the OpenAI manuscript, an unrefereed preprint (Section 1.1), for the operator that takes $f$ to the largest average of $|f|$ on a unit $\delta$-tube in each direction.

## Remarks

Wang and Zahl record the case $n=2$: "The Kakeya set conjecture and Kakeya maximal conjecture were proved for $n=2$ by Davies [10] and Cordoba [9], respectively." (*J. Amer. Math. Soc.* 39 (2026), Section 1). Their 2025 preprint says: "While we do not resolve the Kakeya maximal function conjecture in $\mathbb{R}^3$, the weaker statement given in Theorem 1.2 is nonetheless sufficient to obtain Theorem 1.1." (Section 1). See also [the Kakeya conjecture on the Hausdorff dimension of Kakeya sets](full-hausdorff-dimension-every-euclidean-kakeya-set.md).

An OpenAI manuscript claims a proof in every dimension, in the form of an operator bound: "Random signs on disjoint frequency caps turn the square of the extension into a bound for overlaps of tubes. This proves the Kakeya maximal conjecture: the operator that takes f to the largest average of $|f|$ on a unit $\delta$-tube in each direction has norm $O_\varepsilon(\delta^{-\varepsilon})$ from $L^n(\mathbb R^n)$ to $L^n(S^{n-1})$ for every $\varepsilon>0$" (Section 1.1). The source is an unrefereed preprint.

## Sources

- H. Wang and J. Zahl, "Sticky Kakeya sets and the sticky Kakeya conjecture", *Journal of the American Mathematical Society* 39 (2026), 515–585, <https://doi.org/10.1090/jams/1067>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2210.09581v2.
- H. Wang and J. Zahl, "Sticky Kakeya sets and the sticky Kakeya conjecture", preprint arXiv:2210.09581v2 (2025), Abstract and Section 1, <https://arxiv.org/abs/2210.09581>.
- H. Wang and J. Zahl, "Volume estimates for unions of convex sets, and the Kakeya set conjecture in three dimensions", preprint arXiv:2502.17655v1 (2025), Section 1, <https://arxiv.org/abs/2502.17655>. The source is an unrefereed preprint.
- A. Córdoba, "The Kakeya Maximal Function and the Spherical Summation Multipliers", *American Journal of Mathematics* 99(1) (1977), 1–22, <https://doi.org/10.2307/2374006>: the case $n=2$.
- OpenAI, "Local smoothing for the Euclidean wave equation", manuscript dated 25 October 2026, Abstract and Section 1.1, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf>. The source is an unrefereed preprint.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
