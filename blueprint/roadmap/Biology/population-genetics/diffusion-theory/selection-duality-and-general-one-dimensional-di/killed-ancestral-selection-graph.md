# Killed ancestral selection graph

Let $\sigma, \vartheta \ge 0$ and $\nu_0, \nu_1 \in [0, 1]$ with $\nu_0 + \nu_1 = 1$. In the diffusion limit of the [two-type Moran model](two-type-moran-model-graphical-representation.md) with selection and mutation, the killed ancestral selection graph of a sample of $n$ individuals starts with one line for each sampled individual and evolves backward in time: every line branches at rate $\sigma$, every unordered pair of lines coalesces at rate $1$, every line is pruned (removed) at rate $\vartheta\nu_1$, and at rate $\vartheta\nu_0$ per line the whole process is killed, that is, moved to a cemetery state $\Delta$. Its line-counting process $R = (R_r)_{r \ge 0}$, with $r$ the backward time, is the continuous-time Markov chain on $\{0, 1, 2, \dots\} \cup \{\Delta\}$ with jump rates

$$q(k, k + 1) = k\sigma, \qquad q(k, k - 1) = \binom k2 + k\vartheta\nu_1, \qquad q(k, \Delta) = k\vartheta\nu_0 \qquad (k \ge 0),$$

and no other jumps; the states $0$ and $\Delta$ are absorbing.

## Depends on

- [Graphical representation of the two-type Moran model with selection and mutation](two-type-moran-model-graphical-representation.md)

## Remarks

Pruning and killing follow the first mutation met along a line, looking back from the sample: the type of an individual is that of the most recent mutation on its ancestral line, so a line that meets a mutation to the less fit type $1$ passes type $1$ to its descendants in the sample and need not be followed further, while a mutation to type $0$ on a line still present, which has priority at every branching event, gives some sampled individual type $0$. The killed graph therefore decides only whether all sampled individuals have type $1$ ([duality with the Wright–Fisher diffusion](killed-asg-duality-with-the-wright-fisher-diff.md)). It can be killed before it is reduced to one line, so the [almost sure reduction to one line](time-to-the-ultimate-ancestor-of-the-asg.md) of the [ancestral selection graph](ancestral-selection-graph-of-a-sample.md) is no statement about it. Without mutation, $\vartheta = 0$, its line count started at $n \ge 1$ is the [ancestral selection graph line count](realized-asg-line-counting-process-countable-ctm.md). In terms of the [Wright–Fisher generator with selection and mutation](../wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator.md), $\sigma = \alpha$, $\vartheta\nu_0 = \theta_1/2$ and $\vartheta\nu_1 = \theta_2/2$.

## Sources

- E. Baake and A. Wakolbinger, *Lines of descent under selection*, J. Stat. Phys. 172 (2018), 156–174, <https://doi.org/10.1007/s10955-017-1921-9>, Section 4, Definition 1 (the killed ancestral selection graph in the diffusion limit) and (6) (the rates of its line-counting process, with $0$ and $\Delta$ absorbing). In the preprint, Definition 1 says that every ordered pair of lines coalesces at rate $1$, but (6), Section 3 and the generator in the proof of Proposition 1 have rate $1$ per unordered pair, $k(k - 1)/2$ in all; the page follows (6). Section, definition, equation and page numbers as in the preprint arXiv:1710.08209v1, pp. 8–10, which was read.
