# Optimal dependence of multiclass PAC sample complexity on the DS dimension

For a multiclass hypothesis class of DS dimension $d$, is the realizable PAC sample complexity of order $(d + \log(1/\delta))/\varepsilon$ up to logarithmic factors? The best upper bound in the source that characterizes learnability has $d^{3/2}$ in place of $d$.

Let $\mathcal{H} \subseteq \mathcal{Y}^{\mathcal{X}}$ be a class of functions from a domain $\mathcal{X}$ to an arbitrary, possibly infinite, label set $\mathcal{Y}$, with finite [DS dimension](../../pac-learning/ds-dimension-characterizes-multiclass-pac-learnability.md) $d \ge 1$. A distribution $\mathcal{D}$ on $\mathcal{X} \times \mathcal{Y}$ is realizable if some $h \in \mathcal{H}$ has $\Pr_{(x, y) \sim \mathcal{D}}[h(x) \ne y] = 0$. Let $m_{\mathcal{H}}(\varepsilon, \delta)$ be the least $m$ such that some learner, mapping samples of size $m$ to functions $\mathcal{X} \to \mathcal{Y}$ (improper learners allowed), outputs with probability at least $1 - \delta$ a hypothesis of error at most $\varepsilon$ under every realizable $\mathcal{D}$. The question asks whether there are absolute constants $C, a$ such that for every such class

$$
m_{\mathcal{H}}(\varepsilon, \delta) \le C \cdot \frac{d + \log(1/\delta)}{\varepsilon} \cdot \log_2^{a}\!\Big(\frac{2d}{\varepsilon}\Big)
$$

for all $\varepsilon, \delta \in (0, 1)$.

## What would settle it

A learner achieving this bound for every class of DS dimension $d$ would answer the question positively; since binary classes of VC dimension $d$ have DS dimension $d$ and need $\Omega(d/\varepsilon)$ samples, the bound would be tight up to logarithmic factors. A family of classes of DS dimension $d$ requiring $\omega(d\,\mathrm{polylog}(d)/\varepsilon)$ samples would answer it negatively.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Brukhim, Carmon, Dinur, Moran and Yehudayoff show that finite DS dimension characterizes multiclass learnability and give a learner with sample complexity $\tilde O((d^{3/2} + \log(1/\delta))/\varepsilon)$ ([quantitative bound](../../pac-learning/replicable-private-and-universal-learning/universal-multiclass-and-partial-learning/list-learning-and-multiclass-pseudo-cubes/ds-dimension-sample-complexity.md)), leaving a gap of a factor $\sqrt{d}$. Daniely and Shalev-Shwartz conjectured a bound on the density of one-inclusion hypergraphs in terms of the DS dimension that would close the gap. A 2026 preprint by Pabbaraju claims to prove that conjecture and to determine the optimal dependence on $d$; it is an unrefereed preprint.

## Depends on

- [DS dimension characterizes multiclass PAC learnability](../../pac-learning/ds-dimension-characterizes-multiclass-pac-learnability.md)

## Proof depends on

None.

## Sources

- N. Brukhim, D. Carmon, I. Dinur, S. Moran, A. Yehudayoff, "A Characterization of Multiclass Learnability", FOCS 2022, arXiv:2203.01550v1.
- A. Daniely, S. Shalev-Shwartz, "Optimal learners for multiclass problems", COLT 2014.
- C. Pabbaraju, "The Optimal Sample Complexity of Multiclass and List Learning", arXiv:2604.24749v3 (unrefereed preprint).
