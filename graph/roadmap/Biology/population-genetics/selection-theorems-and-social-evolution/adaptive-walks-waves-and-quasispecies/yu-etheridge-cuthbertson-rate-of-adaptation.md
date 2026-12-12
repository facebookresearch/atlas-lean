# Yu–Etheridge–Cuthbertson asymptotic rate of adaptation in large asexual populations

In a large asexual population with beneficial mutations of fixed effect, the rate of adaptation grows with population size, but only logarithmically; Yu, Etheridge and Cuthbertson proved rigorously that it grows at least like $(\log N)^{1-\delta}$ for every $\delta > 0$.

Let a Moran-type population of $N$ individuals have fitness classes indexed by the number of beneficial mutations carried, each mutation multiplying relative fitness by $1 + s$ with fixed $s > 0$, let mutations occur at fixed rate $\mu > 0$ per individual, and let $R_N$ denote the long-run rate of increase of the mean number of mutations per unit time.

**Theorem (Yu, Etheridge and Cuthbertson, 2010).** Under the hypotheses above, for every $\delta > 0$ there is a constant $c_\delta > 0$ such that, for all sufficiently large $N$,

$$
R_N \ge c_\delta\,(\log N)^{1 - \delta},
$$

confirming rigorously that clonal interference does not cap the rate of adaptation at a constant, while heuristic traveling-wave arguments give the matching order $\log N$ up to $\log\log N$ corrections.

## Depends on

- [Speed of adaptation under beneficial mutation-selection balance](../../selection-migration-and-transmission/interference-between-linked-selected-loci/speed-of-adaptation-under-mutation-selection-balance.md)

## Proof depends on

- [Speed of adaptation under beneficial mutation-selection balance](../../selection-migration-and-transmission/interference-between-linked-selected-loci/speed-of-adaptation-under-mutation-selection-balance.md)
- [Fixation probability of the Moran process](../../moran-model/moran-fixation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Moran model with fitness classes and beneficial mutation.
2. Coupling and lower-bound construction.
3. Asymptotic lower bound on the rate of adaptation.

## Sources

- [F. Yu, A. Etheridge and C. Cuthbertson, *Asymptotic behavior of the rate of adaptation*, Ann. Appl. Probab. 20 (2010), 978–1004](https://doi.org/10.1214/09-aap645)
