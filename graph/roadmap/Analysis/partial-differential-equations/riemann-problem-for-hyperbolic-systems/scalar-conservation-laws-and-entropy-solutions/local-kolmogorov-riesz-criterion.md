# Kolmogorov–Riesz criterion for local $L^p$ convergence

Let $n\ge 1$ be an integer, $\Omega\subseteq\mathbb R^n$ open, $1\le p<\infty$ and $\mathcal F\subseteq L^p_{\mathrm{loc}}(\Omega)$. For each compact $K\subseteq\Omega$ and $f\in\mathcal F$, let $f_K$ agree with $f$ on $K$ and be zero on $\mathbb R^n\setminus K$.

The family $\mathcal F$ is totally bounded for the local $L^p$ metric $d_p$ if and only if both of the following hold:

1. For every compact $K\subseteq\Omega$ there is a finite $M_K$ such that

    $$
    \int_{\mathbb R^n}|f_K(x)|^p\,dx<M_K\qquad(f\in\mathcal F).
    $$

2. For every compact $K\subseteq\Omega$ and every $\varepsilon>0$ there is a $\delta>0$ such that

    $$
    \int_{\mathbb R^n}|f_K(x+h)-f_K(x)|^p\,dx<\varepsilon^p
    \qquad(f\in\mathcal F,\ h\in\mathbb R^n,\ |h|<\delta).
    $$

Here $|h|$ is Euclidean length. The translation acts on the zero extension, and the integral includes points outside $K$. Total boundedness asks for a finite cover by $d_p$-balls of radius $r$ for each $r>0$.

## Depends on

- [Local $L^p$ space and its distance on an open set](local-lp-space-and-distance.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [A complete metric for local $L^p$ convergence](complete-metric-for-local-lp-convergence.md)
- [Kolmogorov–Riesz criterion in $L^p(\mathbb R^n)$](kolmogorov-riesz-on-euclidean-space.md): the whole-space criterion for the families of zero extensions.
- [Convergence of the geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)

## Sources

- H. Hanche-Olsen and H. Holden, [*The Kolmogorov–Riesz compactness theorem*](https://arxiv.org/pdf/0906.4883v2#page=5), *Expositiones Mathematicae* 28 (2010), 385–394. Version read: arXiv:0906.4883v2, §3, Corollary 8(i)–(ii) and proof, pp. 5–6; exponent range in Theorem 5, p. 3.
