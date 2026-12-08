# Logarithmic distortion lower bound for expander graphs in $\ell_2$

Bourgain's $O(\log n)$ distortion bound is asymptotically sharp: any $n$-vertex constant-degree spectral expander graph with its shortest-path metric requires distortion $\Omega(\log n)$ to embed into Euclidean space.

Fix an integer degree $d \ge 3$ and a spectral parameter $\lambda \in [0, 1)$. Then there exists a constant $c = c(d, \lambda) > 0$ such that for every connected $n$-vertex $d$-regular $\lambda$-spectral expander graph $G = (V, E)$ ($n \ge 2$) equipped with its shortest-path metric $d_G$, every injective map $f : V \to \ell_2$ satisfies

$$\left( \max_{u \neq v} \frac{\|f(u) - f(v)\|_2}{d_G(u, v)} \right) \left( \max_{u \neq v} \frac{d_G(u, v)}{\|f(u) - f(v)\|_2} \right) \ge c \log n.$$

The proof combines the spectral Poincaré inequality on $G$,

$$\frac{1}{n} \sum_{u, v \in V} \|f(u) - f(v)\|_2^2 \le \frac{2}{d(1 - \lambda)} \sum_{\{u, v\} \in E} \|f(u) - f(v)\|_2^2,$$

with the degree-growth lower bound showing that at least half of all pairs $(u, v) \in V^2$ lie at graph distance $d_G(u, v) \ge c_d \log n$.

## Depends on

- [Spectral expander](../../../../../GraphTheory/graph-families-and-operations/expander-graphs/is-spectral-expander.md)

## Proof depends on

- [Spectral expander](../../../../../GraphTheory/graph-families-and-operations/expander-graphs/is-spectral-expander.md)

## Remarks

This lower bound matches the upper bound of [Bourgain's $O(\log n)$-distortion metric embedding into $\ell_2$](bourgain-metric-embedding-l2.md) up to a multiplicative constant.

## Sources

- N. Linial, E. London, and Y. Rabinovich, *The geometry of graphs and some of its algorithmic applications*, Combinatorica 15(2) (1995), 215–245, §4, [DOI: 10.1007/bf01200757](https://doi.org/10.1007/bf01200757).
- J. Matoušek, *Lectures on Discrete Geometry*, Springer GTM 212 (2002), Ch. 15, §15.5, [DOI: 10.1007/978-1-4613-0039-7](https://doi.org/10.1007/978-1-4613-0039-7).
