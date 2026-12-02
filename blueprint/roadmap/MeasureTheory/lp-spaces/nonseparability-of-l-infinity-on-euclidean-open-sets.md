# Nonseparability of $L^\infty$ on a Euclidean open set

Let $n\geq 1$, let $\Omega$ be a nonempty open subset of $\mathbb R^n$ with Lebesgue measure restricted to $\Omega$, and let $\mathbb K=\mathbb R$ or $\mathbb C$. Then $L^\infty(\Omega;\mathbb K)$, the space of essentially bounded measurable functions modulo equality almost everywhere, has no countable dense subset for the essential-supremum norm.

## Proof

Choose a bounded open box $Q=\prod_{j=1}^n(a_j,b_j)$ with $a_j<b_j$ and $\overline Q\subset\Omega$. For each $t\in(a_1,b_1)$ let $f_t$ be the indicator of $Q\cap\{x:x_1<t\}$, extended by zero to the rest of $\Omega$. These measurable functions take only the values $0$ and $1$. If $s<t$, then $|f_t-f_s|$ is the indicator of the slab

$$[s,t)\times\prod_{j=2}^n(a_j,b_j).$$

Its measure is $(t-s)\prod_{j=2}^n(b_j-a_j)>0$, with the empty product equal to $1$ for $n=1$. Thus $f_s$ and $f_t$ represent distinct almost-everywhere classes and $\|f_t-f_s\|_\infty=1$. There are uncountably many cuts $t$, so the open balls of radius $1/3$ about their classes are pairwise disjoint. A dense set must meet every one of these balls and hence cannot be countable.

All the representatives vanish outside the same compact set $\overline Q$. For $1\leq p<\infty$, their $L^p$ distance is the slab's measure to the power $1/p$ and tends to zero as the cuts approach each other. At $p=\infty$, shrinking the slab does not reduce the distance as long as its measure is positive.

## Depends on

- [The space $L^p$ of a measure](normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Separable space](../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

- [Lebesgue measure on the real line](../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Open ball in a pseudometric space](../../Topology/metric-spaces/metric-open-ball.md)
- [A dense set meets every nonempty basis element](../../Topology/topological-spaces/topological-bases-and-countability-axioms/dense-iff-meets-nonempty-basis-elements.md)

## Sources

- Frédéric Paulin, *Topologie, analyse et calcul différentiel*, ENS third-year licence course, preliminary version, 2008–09, [§1.6, p. 32](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=32) and [§6.1, p. 182](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=182). The first passage cites H. Brézis, *Analyse fonctionnelle : théorie et applications*, Masson, 1983, p. 66. The box argument above gives a direct proof.
