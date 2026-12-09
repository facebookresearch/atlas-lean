# Universal instability of infinite-dimensional frame phase retrieval

In any separable infinite-dimensional Hilbert space $\mathcal{H}$, no countable frame (and no continuous frame whose measurement functionals vanish weakly at infinity) can achieve uniformly bi-Lipschitz phase retrieval: the global lower Lipschitz constant is always zero.

Let $\mathcal{H}$ be a separable infinite-dimensional Hilbert space over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, and let $(e_i)_{i \in I}$ be any countable frame for $\mathcal{H}$ with analysis operator $C \colon \mathcal{H} \to \ell^2(I)$ that does phase retrieval. Then for every $\varepsilon > 0$, there exist $f, g \in \mathcal{H}$ with $f \not\sim g$ such that

$$
\bigl\| |C f| - |C g| \bigr\|_{\ell^2(I)} < \varepsilon\,d_{\sim}(f, g).
$$

Equivalently, the global lower Lipschitz stability constant vanishes:

$$
\inf_{\substack{f, g \in \mathcal{H} \\ f \not\sim g}} \frac{\bigl\| |C f| - |C g| \bigr\|_{\ell^2(I)}}{d_{\sim}(f, g)} = 0.
$$

The same instability extends to continuous frames $\mathcal{A} \colon \mathcal{H} \to L^2(\Omega, \mu)$ on a $\sigma$-finite measure space $(\Omega, \mu)$ whenever the frame atoms satisfy the weak localization property that for every finite-measure subset $K \subset \Omega$ and $\delta > 0$, there exist unit vectors whose measurement mass inside $K$ is at most $\delta$ (which holds for every wavelet and Gabor continuous frame).

The proof constructs, for any fixed unit vector $f_1 \in \mathcal{H}$, a finite subset $F \subset I$ capturing all but $\varepsilon^2$ of $\|C f_1\|_{\ell^2}^2$, and chooses a unit vector $f_2 \in \mathcal{H}$ orthogonal to $\{f_1\} \cup \{e_i : i \in F\}$ (possible because $\dim \mathcal{H} = \infty$); then $f_+ = f_1 + f_2$ and $f_- = f_1 - f_2$ satisfy $d_\sim(f_+, f_-) = 2$ (since $\|(1 - \alpha) f_1 + (1 + \alpha) f_2\|^2 = |1 - \alpha|^2 + |1 + \alpha|^2 = 4$ for every $|\alpha| = 1$) while $\||C f_+| - |C f_-|\|_{\ell^2} \le 2\varepsilon$.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Countable frame in a Hilbert space](../gabor-frames/hilbert-space-frame.md)
- [Separable infinite-dimensional Hilbert space is isomorphic to $\ell^2$](../../hilbert-spaces/separable-hilbert-spaces/separable-hilbert-iso-l2.md)

## Proof depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Countable frame in a Hilbert space](../gabor-frames/hilbert-space-frame.md)
- [Orthogonal complement dimension](../../hilbert-spaces/orthogonal-complement-dimension.md)

## Sources

- J. Cahill, P. G. Casazza, and I. Daubechies, *Phase retrieval in infinite-dimensional Hilbert spaces*, Trans. Amer. Math. Soc. Ser. B 3 (2016), 63–76, Theorem 3.1, [doi:10.1090/btran/12](https://doi.org/10.1090/btran/12).
- R. Alaifari and P. Grohs, *Phase retrieval in the general setting of continuous frames for Banach spaces*, SIAM J. Math. Anal. 49 (2017), 1895–1911, Theorem 2.7, [doi:10.1137/16M1071481](https://doi.org/10.1137/16M1071481).
- R. Alaifari, I. Daubechies, P. Grohs, and R. Yin, *Stable phase retrieval in infinite dimensions*, Found. Comput. Math. 19 (2019), 869–900, Theorem 2.2, [doi:10.1007/s10208-018-9399-7](https://doi.org/10.1007/s10208-018-9399-7).
