# Minimum fixation probability of the Moran process on graphs

Determine the minimum fixation probability over connected undirected n-vertex graphs for a fixed mutant fitness r>1 in the birth–death Moran process with a uniformly placed initial mutant.

Here the [fixation probability](../../population-dynamics/evolutionary-games-graphs-and-within-host-models/moran-processes-and-fixation-on-graphs/evolutionary-dynamics-on-graphs/fixation-prob-2.md) $f_{G,r}$ of a connected undirected graph $G$ on $n \ge 2$ vertices is that of the birth–death Moran
process on $G$ with mutant fitness $r$ and resident fitness $1$: a vertex is chosen to reproduce with probability
proportional to its fitness, its offspring replaces a uniformly random neighbour, and the process starts from a single
mutant at a uniformly random vertex. On a single vertex the mutant is already fixed.

## Depends on

- [Fixation probability of the birth-death Moran process with node-dependent fitness](../../population-dynamics/evolutionary-games-graphs-and-within-host-models/moran-processes-and-fixation-on-graphs/evolutionary-dynamics-on-graphs/fixation-prob-2.md)

## What would settle it

Specify the exact finite Markov kernel: choose a reproducer proportional to fitness, then a neighbor uniformly. Define fixation by absorption in the all-mutant state. Determine the asymptotic order of $\min_G \mathrm{fix}(G, r)$, or improve its bounds with a graph family or universal inequality.

## Status

In the version cited (arXiv:1804.02293v4, 2019), Section 1.2, Goldberg, Lapinskas and Richerby ask how small the
fixation probability can be, and improve the known separation between the bounds. They record that $f_{G,r} \ge 1/n$ for every
connected $n$-vertex graph and $r > 1$, from earlier work. They prove a much stronger bound, $f_{G,r} \ge e^{C(\log n)^{1/3}}/n$
for every sufficiently large connected undirected graph, with $C > 0$ depending on $r$
([fixation phase transition](../../population-dynamics/evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics/fixation-phase-transition-of-the-moran-process-on-graphs/fixation-phase-transition-on-undirected-graphs.md)). They also construct, for each $r > 1$, an infinite family of connected undirected graphs with
fixation probability at most $10r^2/\sqrt n$ ([suppressor graphs](fixation-on-the-suppressor-graphs.md)). The earlier undirected
suppressors they compare with are those of Giakkoupis. This page does not certify the question's present status.

## Related topics

- [Suppressors of selection on undirected graphs](../../population-dynamics/evolutionary-games-graphs-and-within-host-models/moran-processes-and-fixation-on-graphs/evolutionary-dynamics-on-graphs/suppressors-of-selection-on-undirected-graphs/README.md)

## Sources

- L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process and algorithmic consequences", *Random Structures & Algorithms* 56 (2020), 597–647, doi:10.1002/rsa.20890 (checked with Crossref); read as arXiv:1804.02293v4, <https://arxiv.org/abs/1804.02293v4>: Section 1.2 (the extremal question for suppressors, Theorems 2 and 4 and the sentence on the gap), Section 1.4 (the bounds $f_{G,r} \ge 1/n$ and the
  earlier suppressors) and Section 8.
