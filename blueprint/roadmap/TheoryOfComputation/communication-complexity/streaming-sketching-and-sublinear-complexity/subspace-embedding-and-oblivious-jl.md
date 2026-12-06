# Oblivious Johnson–Lindenstrauss distributions and $\ell_2$-subspace embeddings

An oblivious $(\varepsilon, \delta)$-JL distribution draws a random matrix $S \in \mathbb{R}^{k \times m}$ preserving any fixed vector's Euclidean norm within $1 \pm \varepsilon$ with probability $1 - \delta$; a subspace embedding preserves every vector in a $d$-dimensional subspace simultaneously.

## Definition

Let $m, k \ge 1$, $\varepsilon \in (0, 1)$, and $\delta \in (0, 1)$.

1. A distribution $\mathcal{D}$ over matrices $S \in \mathbb{R}^{k \times m}$ is an *oblivious $(\varepsilon, \delta)$-Johnson–Lindenstrauss distribution* ($\mathrm{JLD}(\varepsilon, \delta)$) if for every fixed vector $x \in \mathbb{R}^m$,

$$
\Pr_{S \sim \mathcal{D}}\bigl[(1 - \varepsilon)\|x\|_2 \le \|S x\|_2 \le (1 + \varepsilon)\|x\|_2\bigr] \ge 1 - \delta.
$$

2. For an integer dimension $d \ge 1$, a distribution $\mathcal{D}$ over $\mathbb{R}^{k \times m}$ is an *oblivious $(\varepsilon, \delta)$ $\ell_2$-subspace embedding* for $d$-dimensional subspaces if for every fixed $d$-dimensional subspace $W \subseteq \mathbb{R}^m$,

$$
\Pr_{S \sim \mathcal{D}}\bigl[\forall x \in W,\; (1 - \varepsilon)\|x\|_2 \le \|S x\|_2 \le (1 + \varepsilon)\|x\|_2\bigr] \ge 1 - \delta.
$$

Via a $1/2$-net on the unit Euclidean sphere of $W$ (which has size at most $5^d$), any $\mathrm{JLD}(O(\varepsilon), \delta \cdot c^{-d})$ for a suitable constant $c > 1$ with $k = O((d + \log(1/\delta)) / \varepsilon^2)$ gives an oblivious $(\varepsilon, \delta)$ $\ell_2$-subspace embedding, enabling streaming low-rank approximation and $\ell_2$-regression.

## Depends on

- [Johnson–Lindenstrauss lemma](../../../Geometry/metric-geometry/johnson-lindenstrauss.md)
- [Turnstile streaming model and linear sketches](turnstile-streaming-and-linear-sketches.md)

## Proof depends on

- [Johnson–Lindenstrauss lemma](../../../Geometry/metric-geometry/johnson-lindenstrauss.md)
- [Turnstile streaming model and linear sketches](turnstile-streaming-and-linear-sketches.md)

## Sources

- T. Sarlós, "Improved approximation algorithms for large matrices via random projections", *Proceedings of the 47th Annual IEEE Symposium on Foundations of Computer Science (FOCS)*, pp. 143–152, 2006, [https://doi.org/10.1109/FOCS.2006.37](https://doi.org/10.1109/FOCS.2006.37).
- D. P. Woodruff, "Sketching as a tool for numerical linear algebra", *Foundations and Trends in Theoretical Computer Science* 10(1–2):1–157, 2014, Chapter 2, [https://doi.org/10.1561/0400000060](https://doi.org/10.1561/0400000060).
