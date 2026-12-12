# Linearization of the kernel at a test point

Assume (A.1), (A.2) and (A.4) of the [high-dimensional inner-product kernel model](high-dimensional-inner-product-kernel-model.md), with its linearized kernel $K^{\mathrm{lin}}(x, X) = \beta x^* X^* / d \in \mathbb{R}^{1 \times n}$ at a point $x \in \Omega$, and let $\theta = \tfrac12 - \tfrac{2}{8+m}$. Then for $d$ large enough, with probability at least $1 - d^{-2}$ with respect to the draw of $X$,

$$
\mathbb{E}_{\mathbf{x} \sim \mu} \bigl\| K(\mathbf{x}, X) - h(0) \mathbf{1}^\top - K^{\mathrm{lin}}(\mathbf{x}, X) \bigr\|^2 \le d^{-(4\theta - 1)} \log^{4.1} d,
$$

where $\mathbf{x}$ is a fresh draw from the marginal law $\mu$, independent of $X$, $\mathbf{1} \in \mathbb{R}^n$ is the all-ones vector and $\|\cdot\|$ is the Euclidean norm on $\mathbb{R}^n$. The supplement states the bound for $K(\mathbf{x}, X) - K^{\mathrm{lin}}(\mathbf{x}, X)$, without the term $h(0) \mathbf{1}^\top$; its proof expands $K(x, x_j) - K^{\mathrm{lin}}(x, x_j)$ as $h''(\xi_j) (x^* x_j / d)^2 / 2$, which omits the constant $h(0)$ of the Taylor expansion, and so proves the bound as stated here.

## Depends on

- [High-dimensional inner-product kernel model](high-dimensional-inner-product-kernel-model.md)

## Proof depends on

- [Uniform concentration of normalized quadratic forms](uniform-concentration-of-normalized-quadratic-forms.md)

## Sources

- T. Liang and A. Rakhlin, Supplement to *Just interpolate: Kernel "Ridgeless" regression can generalize*, The Annals of Statistics 48(3) (2020), <https://doi.org/10.1214/19-AOS1849SUPP>, Lemma B.2 (weak moment case) and its proof, cited in Section 5.2 of the article. The published supplement was not accessible; it was read in the authors' version, arXiv:1808.00387v2 (2019), whose appendix numbering the article's references to the supplement match.
