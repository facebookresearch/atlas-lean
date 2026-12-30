# Universality of Moran fixation on random graphs with normalized weights

Let $\mu$ be a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ and $\mu((0,\infty))>0$. Suppose that for some $C_0>0$ its tail satisfies $\mu((x,\infty))\le C_0e^{-x^{1/C_0}}$ for every $x>0$. For each $n\ge1$ let the raw weights $x_{ij}$ of the edges between $n$ vertices be independent with law $\mu$, and let $W$ be the [row-normalized matrix](normalized-weights.md): $w_{ij}=x_{ij}/\sum_{k\ne i}x_{ik}$ for $i\ne j$ and $w_{ii}=0$, except that a row with $\sum_{k\ne i}x_{ik}=0$ has $w_{ii}=1$ and no other nonzero entry. The diagonal raw weights are not used.

Let $\rho_n(r)$ be the [fixation probability](../../population-genetics/moran-model/moran-fixation.md) of a single mutant of fitness $r$ in a well-mixed population of size $n$, so $\rho_n(r)=(1-r^{-1})/(1-r^{-n})$ for $r\ne1$ and $\rho_n(1)=1/n$.

**Theorem.** There are constants $C,\xi,\nu>0$, independent of $n$, such that for every $n\ge1$ there is a measurable set of raw weights, of probability greater than $1-\exp(-\nu(\log n)^{1+\xi})$, on which the following holds for every $r>0$. The [absorption equations](is-fixation-function.md) of the Moran process on $W$ with mutant fitness $r$ have a solution, and every solution $\varphi$ satisfies

$$
\Big|\frac1n\sum_v\varphi(\{v\})-\rho_n(r)\Big|\le\frac{C(\log n)^{C+C\xi}}{\sqrt n}.
$$

The set does not depend on $r$, so the bound is uniform in $r$. The mean over the vertices $v$ is the fixation probability of a mutant placed at a uniformly random vertex. In words: as these random population structures become large, their fixation probabilities approach the well-mixed value, for every such law $\mu$ of the edge weights.

For weights that are not normalized, see [the version for edge sampling](universality-for-random-graphs-with-unnormalized-weights.md).

## Remarks

The source states the bound in main text Eq. (5) and, for the generalized Erdős–Rényi graphs of its Definition 2.4, in Supplementary Information, Theorem 2.1. Its proof works with events of high probability, which its Remark 2.3 defines for large enough $n$; the statement for every $n\ge1$ and the existence of a solution are proved here.

The source's claims beyond the statement above: simulations of small-world (Watts–Strogatz) and directed preferential-attachment graphs show the same Moran-type behaviour, which the source conjectures to be universal for many random graph models; degenerate graphs (one-rooted or disconnected) occur with vanishing probability.

## Sources

- B. Adlam, M. A. Nowak, "Universality of fixation probabilities in randomly structured populations", Scientific Reports (2014), <https://doi.org/10.1038/srep06692> (PMC4209402).
