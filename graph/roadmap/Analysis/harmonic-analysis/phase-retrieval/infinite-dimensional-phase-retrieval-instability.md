# Universal instability of infinite-dimensional frame phase retrieval

In any separable infinite-dimensional Hilbert space $\mathcal{H}$, no countable frame can achieve uniformly bi-Lipschitz phase retrieval: the global lower Lipschitz constant is always zero. The same holds for continuous frames in the setting of Alaifari and Grohs.

Let $\mathcal{H}$ be a separable infinite-dimensional Hilbert space over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, and let $(e_i)_{i \in I}$ be any countable frame for $\mathcal{H}$ with analysis operator $C \colon \mathcal{H} \to \ell^2(I)$ that does phase retrieval. Then for every $\varepsilon > 0$, there exist $f, g \in \mathcal{H}$ with $f \not\sim g$ such that

$$
\bigl\| |C f| - |C g| \bigr\|_{\ell^2(I)} < \varepsilon\,d_{\sim}(f, g).
$$

Equivalently, the global lower Lipschitz stability constant vanishes:

$$
\inf_{\substack{f, g \in \mathcal{H} \\ f \not\sim g}} \frac{\bigl\| |C f| - |C g| \bigr\|_{\ell^2(I)}}{d_{\sim}(f, g)} = 0.
$$

The same instability holds for continuous frames in the setting of Alaifari and Grohs: if $(\varphi_\lambda)_{\lambda \in \Lambda}$ is a frame for $\mathcal{H}$ indexed by a $\sigma$-compact topological space $\Lambda$, with $\lambda \mapsto \varphi_\lambda$ continuous, whose measurements lie in an admissible Banach space of functions on $\Lambda$, and whose upper frame bound is finite, then the lower Lipschitz constant of its phaseless measurement map is $0$.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Countable frame in a Hilbert space](../gabor-frames/hilbert-space-frame.md)
- [Separable infinite-dimensional Hilbert space is isomorphic to $\ell^2$](../../hilbert-spaces/orthonormal-bases/separable-hilbert-spaces/separable-hilbert-iso-l2.md)

## Proof depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Countable frame in a Hilbert space](../gabor-frames/hilbert-space-frame.md)
- [Orthogonal complement dimension](../../hilbert-spaces/orthogonality-and-projections/orthogonal-projections/orthogonal-complement-dimension.md)

## Sources

- J. Cahill, P. G. Casazza, and I. Daubechies, *Phase retrieval in infinite-dimensional Hilbert spaces*, Trans. Amer. Math. Soc. Ser. B 3 (2016), 63–76, §2, Theorem 2.2 (which assumes in addition $\|\varphi_n\| \ge c > 0$), [doi:10.1090/btran/12](https://doi.org/10.1090/btran/12).
- R. Alaifari and P. Grohs, *Phase retrieval in the general setting of continuous frames for Banach spaces*, SIAM J. Math. Anal. 49 (2017), 1895–1911, §3.2.4, Theorem 3.13 with Theorems 3.9 and 3.7, [doi:10.1137/16M1071481](https://doi.org/10.1137/16M1071481).
- R. Alaifari, I. Daubechies, P. Grohs, and R. Yin, *Stable phase retrieval in infinite dimensions*, Found. Comput. Math. 19 (2019), 869–900, §1.3 (background: "all infinite-dimensional phase retrieval problems are unstable"), [doi:10.1007/s10208-018-9399-7](https://doi.org/10.1007/s10208-018-9399-7).
