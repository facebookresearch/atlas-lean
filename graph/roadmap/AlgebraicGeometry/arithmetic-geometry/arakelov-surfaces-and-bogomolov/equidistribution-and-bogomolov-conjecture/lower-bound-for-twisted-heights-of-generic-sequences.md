# Lower bound for twisted heights of a generic small sequence

Let $K$, $X$, $d$, $\overline L$, $v$ and $f$ be as in [First variation of heights under a twist at one place](first-variation-of-heights-under-a-twist-at-one-place.md), and let $(x_m)_{m \ge 1}$ be a [generic](generic-sequence-of-small-points.md) sequence of algebraic points of $X$ that is small: $h_{\overline L}(x_m) \to h_{\overline L}(X)$, with the heights of [adelic line bundles](adelic-line-bundles-and-their-heights.md). Then there is a constant $C$ such that for every sufficiently small rational $\varepsilon > 0$,

$$
\liminf_{m \to \infty} h_{\overline L(\varepsilon f)}(x_m) \ge \frac{\hat c_1(\overline L(\varepsilon f))^{d+1}}{(d+1) \deg_L(X)} - C \varepsilon^2.
$$

## Depends on

- [Generic sequences of small algebraic points](generic-sequence-of-small-points.md)
- [Adelic line bundles, their heights and intersection numbers (Zhang)](adelic-line-bundles-and-their-heights.md)
- [First variation of heights under a twist at one place](first-variation-of-heights-under-a-twist-at-one-place.md)

## Proof depends on

- [Yuan's inequality for arithmetic volumes](../../../arakelov-geometry/arithmetic-positivity-and-volumes/arithmetic-volumes/yuan-inequality.md)

## Expansion

A good expansion adds pages for:

- Yuan's Lemma 3.3: for $\varepsilon > 0$ the adelic volume of $N \overline L(\varepsilon f)$ is at least $\bigl(\hat c_1(\overline L(\varepsilon f))^{d+1} + O(\varepsilon^2)\bigr) N^{d+1}/(d+1)! + o(N^{d+1})$, with the $O(\varepsilon^2)$ term independent of $N$ (§3.2, pp. 36–38);
- the adelic Minkowski theorem (§3.2, p. 38, citing Bombieri and Gubler);
- a lower bound for heights of algebraic points outside the zero locus of a nonzero section of a power of $L$, in terms of the norms of that section (§3.2, p. 38).

## Sources

- Xinyi Yuan, *Big line bundles over arithmetic varieties*, Inventiones Mathematicae 173 (2008), no. 3, 603–649, doi:10.1007/s00222-008-0127-9 (not read; unverified); read in arXiv:math/0612424v2: §3.2, Lemma 3.3 with its proof and the inequality after it, pp. 36–38, and §3.3, p. 42. <https://arxiv.org/abs/math/0612424v2>
