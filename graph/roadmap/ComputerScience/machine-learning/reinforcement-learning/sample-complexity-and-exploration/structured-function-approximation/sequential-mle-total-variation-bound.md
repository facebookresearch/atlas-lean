# Total-variation bound for sequential maximum likelihood

Let $\mathcal X$ and $\mathcal Y$ be measurable spaces, with a reference measure on $\mathcal Y$, and let $\mathcal F$ be a finite class of conditional densities: each $f \in \mathcal F$ gives a probability density $f(x, \cdot)$ on $\mathcal Y$ for every $x \in \mathcal X$. Assume the class is realizable: the true conditional density $f^\star$ of $y$ given $x$ belongs to $\mathcal F$. Let the data $(x_1, y_1), \dots, (x_n, y_n)$ be generated sequentially: $x_i \sim \mathcal D_i$, a distribution on $\mathcal X$ that may depend on $(x_1, y_1), \dots, (x_{i-1}, y_{i-1})$, and then $y_i \sim f^\star(x_i, \cdot)$. Let $\hat f$ be a maximizer of the log-likelihood $\sum_{i=1}^n \log f(x_i, y_i)$ over $f \in \mathcal F$. Then for every $\delta \in (0, 1)$, with probability at least $1 - \delta$,

$$
\sum_{i=1}^{n} \mathbb{E}_{x \sim \mathcal D_i} \big\lVert \hat f(x, \cdot) - f^\star(x, \cdot) \big\rVert_{\mathrm{TV}}^2 \le 2 \log\big(\lvert \mathcal F \rvert / \delta\big),
$$

where $\lVert p - q \rVert_{\mathrm{TV}}$ is the [total variation distance](../../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md), the supremum over events of $\lvert P(A) - Q(A) \rvert$, between the laws with densities $p$ and $q$. The proof bounds the same sum with $\int (\sqrt{p} - \sqrt{q})^2$ in place of the squared total variation distance, which that integral dominates; the integral is twice the square of the [Hellinger distance](../../../../../Probability/convergence-of-measures/hellinger-distance/hellinger-dist.md) as normalized on that page.

## Depends on

- [Total variation distance between finite measures](../../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Hellinger distance](../../../../../Probability/convergence-of-measures/hellinger-distance/hellinger-dist.md)

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, "FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs", Advances in Neural Information Processing Systems 33 (NeurIPS 2020). Numbers from the authors' version arXiv:2006.10814v2: Appendix E, Theorem 21 with its proof, Lemmas 24 and 25 and Remark 23. <https://arxiv.org/abs/2006.10814v2>
