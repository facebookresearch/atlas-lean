# Full Hausdorff dimension of Euclidean Kakeya sets in every dimension

A *Kakeya set* in $\mathbb R^n$ is a compact set $K\subseteq\mathbb R^n$ that contains a unit line segment in every direction: for each unit vector $\omega$ some $x$ has $\{x+t\omega:-1/2\leq t\leq1/2\}\subseteq K$. The *Kakeya conjecture* asserts that for every integer $n\geq2$, every Kakeya set in $\mathbb R^n$ has Hausdorff dimension $\dim_{\mathrm H} K=n$.

## Remarks

Wang and Zahl state it: "A Kakeya set is a compact subset of $\mathbb{R}^{n}$ that contains a unit line segment pointing in every direction. The Kakeya conjecture asserts that such sets must have Hausdorff and Minkowski dimension $n$." (*J. Amer. Math. Soc.* 39 (2026), Abstract). The case $n=2$ is Davies's: "The Kakeya set conjecture and Kakeya maximal conjecture were proved for $n=2$ by Davies [10] and Cordoba [9], respectively." (same, Section 1). That article, written before the case $n=3$ was settled, adds: "The conjectures remain open in three and higher dimensions." Guth, Wang and Zahl's refereed article records the status: "The Kakeya set conjecture was proved in dimension two by Davies [1], and was recently proved in dimension three by the second and third authors in a sequence of papers [8, 9, 10]." (Section 1).

The case $n=3$ is the [Wang–Zahl theorem: the Kakeya conjecture in three dimensions](wang-zahl-kakeya-dim-h.md), stated in their 2025 preprint, "Every Kakeya set in $\mathbb{R}^3$ has Minkowski and Hausdorff dimension 3." (Theorem 1.1), and proved in Guth, Wang and Zahl's refereed article, "a streamlined and simplified proof of the Kakeya set conjecture in $\mathbb{R}^3$" (Abstract). An OpenAI manuscript claims it in every dimension: "every subset of $\mathbb R^n$ containing a unit line segment in each direction has Hausdorff dimension $n$ (Corollary 9.1)" (Section 1.1), as a consequence of its claimed proof of the [Kakeya maximal conjecture](kakeya-maximal-every-positive-loss.md).

## Depends on

- [Hausdorff dimension](../../../../MeasureTheory/geometric-measure-theory/dimension-functions-for-hausdorff-measures/hausdorff-dimension-function.md).

## Proof depends on
- [Kakeya maximal estimate](kakeya-maximal-every-positive-loss.md), to control directional coverage at each scale.

## Proof strategy

Convert an arbitrary Hausdorff cover to scale-grouped open coverings and use the maximal inequality to rule out a cover of too small $s$-cost for each $s<n$. Prove the ambient upper bound separately. Using only the compact three-dimensional formulation would not cover this domain or the other dimensions.

## Consequences
Specializing to $n=3$ gives the [three-dimensional Kakeya conclusion](wang-zahl-kakeya-dim-h.md) of Wang and Zahl.

## Sources

- H. Wang and J. Zahl, "Sticky Kakeya sets and the sticky Kakeya conjecture", *Journal of the American Mathematical Society* 39 (2026), 515–585, <https://doi.org/10.1090/jams/1067>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2210.09581v2.
- H. Wang and J. Zahl, "Sticky Kakeya sets and the sticky Kakeya conjecture", preprint arXiv:2210.09581v2 (2025), Abstract and Section 1, <https://arxiv.org/abs/2210.09581>.
- R. O. Davies, "Some remarks on the Kakeya problem", *Mathematical Proceedings of the Cambridge Philosophical Society* 69(3) (1971), 417–421, <https://doi.org/10.1017/S0305004100046867>: the case $n=2$.
- L. Guth, H. Wang and J. Zahl, "A streamlined proof of the Kakeya set conjecture in $\mathbb{R}^3$", *Mathematika* 73(1) (2027), e70138, <https://doi.org/10.1112/mtk.70138>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2601.14411v2.
- L. Guth, H. Wang and J. Zahl, "A streamlined proof of the Kakeya set conjecture in $\mathbb{R}^3$", preprint arXiv:2601.14411v2 (2026), Abstract, Section 1 and Remark 1.2, <https://arxiv.org/abs/2601.14411>.
- H. Wang and J. Zahl, "Volume estimates for unions of convex sets, and the Kakeya set conjecture in three dimensions", preprint arXiv:2502.17655v1 (2025), Section 1 and Theorem 1.1, <https://arxiv.org/abs/2502.17655>. The source is an unrefereed preprint.
- OpenAI, "Local smoothing for the Euclidean wave equation", manuscript dated 25 October 2026, Abstract and Section 1.1, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf>. The source is an unrefereed preprint.
