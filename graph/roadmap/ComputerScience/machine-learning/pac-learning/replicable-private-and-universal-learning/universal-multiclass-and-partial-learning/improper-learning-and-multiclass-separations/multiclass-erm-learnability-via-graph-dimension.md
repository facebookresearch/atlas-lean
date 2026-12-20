# Characterization of multiclass ERM learnability by graph dimension

For every multiclass hypothesis class $\mathcal{H} \subseteq \mathcal{Y}^{\mathcal{X}}$ of graph dimension at least $2$ (with $\mathcal{X}$ and $\mathcal{Y}$ countable), the worst-case realizable ERM sample complexity is tightly sandwiched by the graph dimension $\mathrm{Gdim}(\mathcal{H})$, so every ERM is a realizable PAC learner if and only if $\mathrm{Gdim}(\mathcal{H}) < \infty$.

Let $\mathcal{X}$ be a countable domain, let $\mathcal{Y}$ be a countable label space (finite or infinite), and let $\mathcal{H} \subseteq \mathcal{Y}^{\mathcal{X}}$ be a multiclass hypothesis class with $\mathrm{Gdim}(\mathcal{H}) \ge 2$ under $0$–$1$ loss. Let $m_{\mathcal{H}}^{\mathrm{ERM}}(\varepsilon, \delta)$ denote the worst-case realizable sample complexity over all empirical risk minimizers for $\mathcal{H}$.

Then (Daniely–Sabato–Ben-David–Shalev-Shwartz Theorem 9) there exist universal constants $C_1, C_2 > 0$ such that there exists an empirical risk minimizer $\mathcal{A}_{\mathrm{bad}}$ satisfying, for every $\varepsilon \in (0, 1/12)$ and $\delta \in (0, 1/100)$,

$$
C_1 \, \frac{\mathrm{Gdim}(\mathcal{H}) + \log(1/\delta)}{\varepsilon} \le m_{\mathcal{A}_{\mathrm{bad}}}(\varepsilon, \delta) \le m_{\mathcal{H}}^{\mathrm{ERM}}(\varepsilon, \delta) \le C_2 \, \frac{\mathrm{Gdim}(\mathcal{H}) \log(1/\varepsilon) + \log(1/\delta)}{\varepsilon}.
$$

In particular, every empirical risk minimizer is a realizable PAC learner for $\mathcal{H}$ if and only if $\mathrm{Gdim}(\mathcal{H}) < \infty$.

## Depends on

- [Graph dimension of a multiclass concept class](../../../sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/multiclass-learning-dimensions/graph-dimension.md)
- [Natarajan, DS and graph dimensions compared](../../../sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/multiclass-learning-dimensions/natarajan-ds-and-graph-dimensions.md)
- [ERM learner](../../../empirical-risk-minimization/is-ermlearner.md)

## Proof depends on

- [Graph dimension of a multiclass concept class](../../../sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/multiclass-learning-dimensions/graph-dimension.md)
- [The fundamental theorem of PAC learning](../../../sample-complexity-dimensions-compression-and-occam-bounds/is-paclearnable-realizable-family-iff-ha.md)

## Sources

- A. Daniely, S. Sabato, S. Ben-David, and S. Shalev-Shwartz, *Multiclass learnability and the ERM principle*, Journal of Machine Learning Research 16(72) (2015), 2377–2404, Theorem 9. <https://jmlr.org/papers/v16/daniely15a.html>
