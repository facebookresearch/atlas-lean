# Compact-convergence distance on continuous functions

Fix a nonempty open set $U\subseteq\mathbb C$. For each integer $n\ge1$, put

$$
K_n=\{z\in\mathbb C: |z|\le n\ \text{and}\ |z-w|\ge1/n\ \text{for every }w\in\mathbb C\setminus U\}.
$$

For continuous $f,g:U\to\mathbb C$, let $p_n(f,g)$ be the supremum of $|f(z)-g(z)|$ over $K_n$, taking $p_n(f,g)=0$ when $K_n$ is empty. The compact-convergence distance used on this space is

$$
d(f,g)=\sum_{n=1}^{\infty}2^{-n}\frac{p_n(f,g)}{1+p_n(f,g)}.
$$

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open subsets of the plane.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Closed Disc](../../../not-yet-classified/amr22-problem7040/closed-disc.md): the radius-$n$ disc in the exhaustion is closed.
- [Extended supremum norm on a set](../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/sup-norm-on.md)
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): the norm on the complex line is the modulus.
- [Convergence of a series in order](../../../sequences-and-series/convergence/riemann-rearrangement-theorem/ordered-has-sum.md)

## Sources

- Robert B. Ash and W. P. Novinger, *Complex Variables*, second edition (authors’ 2004 electronic text), chapter 5, §5.1, Definitions 5.1.1, p. 1; Theorem 5.1.2, p. 2 identifies the metric topology. [Original chapter on Ash’s Illinois faculty site](https://faculty.math.illinois.edu/~r-ash/CV/CV5.pdf); [copy read: Internet Archive capture of 3 October 2022](https://web.archive.org/web/20221003090304id_/https://faculty.math.illinois.edu/~r-ash/CV/CV5.pdf).
