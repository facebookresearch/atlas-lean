# Fixation probability on a star

Let $N\ge1$ and let $W$ be the star with a centre $0$ and $N$ leaves $1,\dots,N$: $w_{0j}=1/N$ and $w_{j0}=1$ for every leaf $j$, and all other entries are $0$. Let $r>0$ and

$$
\kappa=\frac{N+r}{r(rN+1)},\qquad \sigma=\frac rN+\sum_{i=0}^{N-1}\kappa^i .
$$

In the Moran process on $W$ with fitness $r$, whose [absorption equations](is-fixation-function.md) have exactly one solution, a single mutant at the centre has the fixation probability $r/(N\sigma)$ and a single mutant at a leaf has the fixation probability $r^2\kappa/\sigma$. So a mutant at a uniformly random vertex has the fixation probability

$$
\rho^{\mathrm{star}}_N(r)=\frac1{N+1}\Bigl(\frac r{N\sigma}+\frac{N\,r^2\kappa}\sigma\Bigr).
$$

For fixed $r$ and $N\to\infty$,

$$
\rho^{\mathrm{star}}_N(r)\longrightarrow1-\frac1{r^2}\quad(r>1),\qquad \rho^{\mathrm{star}}_N(r)\longrightarrow0\quad(r\le1).
$$

For $r>1$ the limit of the [Moran fixation probability](../../population-genetics/moran-model/moran-fixation.md) of a single mutant is the smaller number $1-1/r$: large stars amplify selection.

## Depends on

- [Is Fixation Function](is-fixation-function.md)
- [Fixation probability of the Moran process](../../population-genetics/moran-model/moran-fixation.md)

## Proof depends on

- [Fixation probabilities on a graph with a global source](fixation-probabilities-on-a-graph-with-a-global-source.md)

## Expansion

First compare the exact formula with the one of Broom and Rychtář, and the limit with the approximation of Lieberman, Hauert and Nowak for many leaves. A good expansion then solves the equations for the number of mutant leaves and the type of the centre, and takes the limit on a page of its own. The super-star graphs of the paper of Lieberman, Hauert and Nowak are a further target, with a statement to be taken from it.

## Sources

- E. Lieberman, C. Hauert and M. A. Nowak, *Evolutionary dynamics on graphs*, *Nature* 433 (2005), 312–316, <https://doi.org/10.1038/nature03204>, Fig. 3a, for the star and for the amplification of selection by large stars (not read; unverified).
- M. Broom and J. Rychtář, *An analysis of the fixation probability of a mutant on special classes of non-directed graphs*, *Proceedings of the Royal Society A* 464 (2008), 2609–2627, for the exact fixation probabilities on a star (not read; unverified).
- A. Galanis, A. Göbel, L. A. Goldberg, J. Lapinskas and D. Richerby, *Amplifiers for the Moran process*, *Journal of the ACM* 64 (2017), Article 5, <https://arxiv.org/abs/1512.05632>, Section 1, for the limit when $r>1$ (not read; unverified).
- The form of the formula given here, the limit for $r\le1$ and the proofs are derived here.
