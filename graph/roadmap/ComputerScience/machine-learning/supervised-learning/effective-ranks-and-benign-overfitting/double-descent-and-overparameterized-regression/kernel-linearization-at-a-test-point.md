# Linearization of the kernel at a test point

Assume (A.1), (A.2) and (A.4) of the [high-dimensional inner-product kernel model](high-dimensional-inner-product-kernel-model.md), and assume in addition that $h(0)=0$. Consider its linearized kernel $K^{\mathrm{lin}}(x, X) = \beta x^\top X^\top / d \in \mathbb{R}^{1 \times n}$ at a point $x \in \Omega$, and let $\theta = \tfrac12 - \tfrac{2}{8+m}$. Then for $d$ large enough, with probability at least $1 - d^{-2}$ with respect to the draw of $X$,

$$
\mathbb{E}_{\mathbf{x} \sim \mu} \bigl\| K(\mathbf{x}, X) - K^{\mathrm{lin}}(\mathbf{x}, X) \bigr\|^2 \le d^{-(4\theta - 1)} \log^{4.1} d,
$$

where $\mathbf{x}$ is a fresh draw from the marginal law $\mu$, independent of $X$, and $\|\cdot\|$ is the Euclidean norm on $\mathbb{R}^n$.

## Depends on

- [High-dimensional inner-product kernel model](high-dimensional-inner-product-kernel-model.md)

## Proof depends on

- [Uniform concentration of normalized quadratic forms](uniform-concentration-of-normalized-quadratic-forms.md)

## Expansion

- A settling source for this bound in published form, with its probability clause: the published supplement's Lemma B.2, or another refereed statement of it.

## Sources

- T. Liang and A. Rakhlin, *Just interpolate: Kernel "Ridgeless" regression can generalize*, The Annals of Statistics 48(3) (2020), 1329–1347, <https://doi.org/10.1214/19-AOS1849>, Section 5.2, Eq. (5.9), p. 1339, which restates the bound of Lemma B.2 with $K^{\mathrm{lin}}(x, X)$ of Eq. (5.6).
- T. Liang and A. Rakhlin, Supplement to *Just interpolate: Kernel "Ridgeless" regression can generalize*, The Annals of Statistics 48(3) (2020), <https://doi.org/10.1214/19-AOS1849SUPP>; read in the authors' version, arXiv:1808.00387v2 (2019), numbering and page numbers of that version: Appendix B, Lemma B.2 (weak moment case) and its proof, p. 25.
