# Universality of Moran fixation on random graphs with unnormalized weights

Let $\mu$ be a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ and $\mu((0,\infty))>0$. Suppose that for some $C_0>0$ its tail satisfies $\mu((x,\infty))\le C_0e^{-x^{1/C_0}}$ for every $x>0$. For each $n\ge1$ let the weights $w_{ij}$ of the edges between $n$ vertices, those of the self-loops $w_{ii}$ included, be independent with law $\mu$. They are not normalized. When at least one edge has positive weight, one step of the Moran process with edge sampling chooses an edge $(i,j)$ with probability $f_iw_{ij}/\sum_{k,l}f_kw_{kl}$, where $f_i$ is the fitness of $i$, $r>0$ for a mutant and $1$ for a resident, and then $j$ takes the type of $i$. If all weights vanish, the coefficients in the absorption equations are zero by convention and do not define a probability distribution on edges.

Let $\rho_n(r)$ be the [fixation probability](../../population-genetics/moran-model/moran-fixation.md) of a single mutant of fitness $r$ in a well-mixed population of size $n$, so $\rho_n(r)=(1-r^{-1})/(1-r^{-n})$ for $r\ne1$ and $\rho_n(1)=1/n$.

**Theorem.** There are constants $C,\xi,\nu>0$, independent of $n$, such that for every $n\ge1$ there is a measurable set of weights, of probability greater than $1-\exp(-\nu(\log n)^{1+\xi})$, on which the following holds for every $r>0$. The [absorption equations with edge sampling](is-edge-fixation-function.md) of $(w_{ij})$ with mutant fitness $r$ have a solution, and every solution $\varphi$ satisfies

$$
\Big|\frac1n\sum_v\varphi(\{v\})-\rho_n(r)\Big|\le\frac{C(\log n)^{C+C\xi}}{\sqrt n}.
$$

The set does not depend on $r$, so the bound is uniform in $r$. The mean over the vertices $v$ is the fixation probability of a mutant placed at a uniformly random vertex.

For row-normalized weights, see [the version with normalized weights](universality-for-random-graphs-with-normalized-weights.md).

## Remarks

The source states the bound, for the graphs of its Definition 4.1, in Supplementary Information, Theorem 4.2. Its proof works with events of high probability, which its Remark 2.3 defines for large enough $n$; the statement for every $n\ge1$ and the existence of a solution are proved here.

## Sources

- B. Adlam, M. A. Nowak, "Universality of fixation probabilities in randomly structured populations", Scientific Reports (2014), <https://doi.org/10.1038/srep06692> (PMC4209402).
