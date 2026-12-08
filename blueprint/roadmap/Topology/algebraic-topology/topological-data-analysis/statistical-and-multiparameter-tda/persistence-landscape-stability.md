# Stability of persistence landscapes

The persistence landscape map from persistence diagrams to functions on $\mathbb{N} \times \mathbb{R}$ is $1$-Lipschitz from bottleneck distance to the $L^\infty$ norm, satisfies an explicit matching-cost $L^p$ bound, and is Hölder-stable in $L^p$ for tame Lipschitz functions with bounded total persistence.

Let $D$ and $D'$ be finite persistence diagrams (finite multisets of finite bars $[b, d)$ with $b < d < +\infty$) in a fixed homological degree, and let $\lambda(D), \lambda(D') \colon \mathbb{N}_{\ge 1} \times \mathbb{R} \to [0, +\infty)$ be their [persistence landscapes](../persistence-modules-and-barcodes/persistence-landscape.md), where $\lambda_k(D)(t)$ is the $k$-th largest value of $\max(0, \min(t - b, d - t))$ over $(b, d) \in D$. Write $\Lambda_p(D, D') = \|\lambda(D) - \lambda(D')\|_p$ on $L^p(\mathbb{N}_{\ge 1} \times \mathbb{R})$ for $1 \le p \le \infty$.

**$L^\infty$-stability (1-Lipschitzness, Bubenik Theorem 5.2 / JMLR Theorem 13).** For every $k \ge 1$ and $t \in \mathbb{R}$,

$$\bigl|\lambda_k(D)(t) - \lambda_k(D')(t)\bigr| \le d_B(D, D'), \qquad \text{so} \qquad \Lambda_\infty(D, D') \le d_B(D, D').$$

**$L^p$ matching bound (Bubenik Theorem 5.3 / JMLR Theorem 16).** For $1 \le p < \infty$ and $n = |D| + |D'|$, over all bijections $\phi \colon D \to D'$ (padded with diagonal points) with pair distances $\varepsilon_j = \|x_j - \phi(x_j)\|_\infty$ and bar lengths $\ell_j = d_j - b_j$,

$$\Lambda_p(D, D')^p \le \min_{\phi \colon D \xrightarrow{\sim} D'} \left(\sum_{j=1}^n \ell_j\, \varepsilon_j^p + \frac{2}{p + 1} \sum_{j=1}^n \varepsilon_j^{p + 1}\right).$$

**$L^p$-Hölder stability for tame Lipschitz functions (Bubenik Theorem 5.5 / JMLR Theorem 17).** If $X$ is a triangulable compact metric space that implies bounded degree-$k$ total persistence ($k \ge 1$) and $f, g \colon X \to \mathbb{R}$ are tame Lipschitz functions, then for every $p > k$,

$$\Lambda_p\bigl(\mathrm{Dgm}(f), \mathrm{Dgm}(g)\bigr)^p \le C\, \|f - g\|_\infty^{p - k},$$

where $C$ depends only on $X$, $k$, $p$, and the Lipschitz constants of $f$ and $g$.

## Depends on

- [Persistence landscape](../persistence-modules-and-barcodes/persistence-landscape.md)
- [Bottleneck distance between barcodes](../persistence-modules-and-barcodes/bottleneck-dist.md)
- [Wasserstein distance between barcodes](../persistence-modules-and-barcodes/wasserstein-dist.md)
- [Wasserstein stability of persistence diagrams](../persistence-stability-and-filtrations/total-persistence-and-wasserstein-stability.md)

## Proof depends on

- [Persistence landscape](../persistence-modules-and-barcodes/persistence-landscape.md)
- [Bottleneck distance between barcodes](../persistence-modules-and-barcodes/bottleneck-dist.md)
- [Wasserstein stability of persistence diagrams](../persistence-stability-and-filtrations/total-persistence-and-wasserstein-stability.md)

## Sources

- P. Bubenik, [Statistical topological data analysis using persistence landscapes](https://www.jmlr.org/papers/v16/bubenik15a.html), *Journal of Machine Learning Research* 16 (2015), 77–102, §2.4, Theorems 13, 16, and 17 (Theorems 5.2, 5.3, and 5.5 in the arXiv version).
