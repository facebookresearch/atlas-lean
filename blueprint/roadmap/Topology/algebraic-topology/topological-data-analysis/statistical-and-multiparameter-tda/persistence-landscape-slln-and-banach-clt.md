# Strong law of large numbers and Banach-space CLT for persistence landscapes

Independent identically distributed random persistence landscapes in the separable Banach space $L^p(\mathbb{N}_{\ge 1} \times \mathbb{R})$ obey a strong law of large numbers for $1 \le p < \infty$ and a Banach-space central limit theorem for $2 \le p < \infty$.

Let $(\Omega, \mathcal{F}, \mathbb{P})$ be a probability space, let $1 \le p < \infty$, and let $\Lambda, \Lambda_1, \Lambda_2, \dots$ be i.i.d. Borel random variables taking values in the separable Banach space $L^p(\mathbb{N}_{\ge 1} \times \mathbb{R})$ arising as [persistence landscapes](../persistence-modules-and-barcodes/persistence-landscape.md) of random persistence diagrams. Denote the sample mean by $\bar{\Lambda}_n = \frac{1}{n} \sum_{i=1}^n \Lambda_i$.

**Strong law of large numbers.** For $1 \le p < \infty$, the empirical mean converges almost surely in $L^p(\mathbb{N}_{\ge 1} \times \mathbb{R})$ to the Bochner expectation $\mathbb{E}[\Lambda]$ if and only if $\mathbb{E}[\|\Lambda\|_p] < \infty$:

$$\bigl\|\bar{\Lambda}_n - \mathbb{E}[\Lambda]\bigr\|_p \xrightarrow{\text{a.s.}} 0 \iff \mathbb{E}\bigl[\|\Lambda\|_p\bigr] < \infty.$$

**Banach-space central limit theorem.** For $2 \le p < \infty$ (so $L^p(\mathbb{N}_{\ge 1} \times \mathbb{R})$ has Rademacher type $2$), if $\mathbb{E}[\|\Lambda\|_p^2] < \infty$, then

$$\sqrt{n}\bigl(\bar{\Lambda}_n - \mathbb{E}[\Lambda]\bigr) \xrightarrow{d} G$$

weakly in $L^p(\mathbb{N}_{\ge 1} \times \mathbb{R})$, where $G$ is a centered Gaussian random element of $L^p(\mathbb{N}_{\ge 1} \times \mathbb{R})$ with the same covariance operator as $\Lambda$. In particular, for any bounded linear functional $f \in L^q(\mathbb{N}_{\ge 1} \times \mathbb{R})$ ($1/p + 1/q = 1$), $\sqrt{n}(f(\bar{\Lambda}_n) - \mathbb{E}[f(\Lambda)]) \xrightarrow{d} \mathcal{N}(0, \operatorname{Var}(f(\Lambda)))$, enabling two-sample hypothesis testing and confidence intervals on persistence summaries.

## Depends on

- [Persistence landscape](../persistence-modules-and-barcodes/persistence-landscape.md)
- [Stability of persistence landscapes](persistence-landscape-stability.md)

## Proof depends on

- [Persistence landscape](../persistence-modules-and-barcodes/persistence-landscape.md)
- [Stability of persistence landscapes](persistence-landscape-stability.md)

## Sources

- P. Bubenik, [Statistical topological data analysis using persistence landscapes](https://www.jmlr.org/papers/v16/bubenik15a.html), *Journal of Machine Learning Research* 16 (2015), 77–102, §3.2, Theorems 9 and 10 (Theorems 3.4 and 3.5 and Corollary 3.6 in the arXiv version).
- M. Ledoux and M. Talagrand, [*Probability in Banach Spaces: Isoperimetry and Processes*](https://doi.org/10.1007/978-3-642-20212-4), Springer, 1991, Chapter 7 (Corollary 7.10) and Chapter 10 (Theorem 10.5).
