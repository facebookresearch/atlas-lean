# Killed ancestral selection graph

Let $\sigma, \vartheta \ge 0$ and $\nu_0, \nu_1 \in [0, 1]$ with $\nu_0 + \nu_1 = 1$. In the diffusion limit of the [two-type Moran model](two-type-moran-model-graphical-representation.md) with selection and mutation, the killed ancestral selection graph of a sample of $n$ individuals starts with one line for each sampled individual and evolves backward in time: every line branches at rate $\sigma$, every unordered pair of lines coalesces at rate $1$, every line is pruned (removed) at rate $\vartheta\nu_1$, and at rate $\vartheta\nu_0$ per line the whole process is killed, that is, moved to a cemetery state $\Delta$. Its line-counting process $R = (R_r)_{r \ge 0}$, with $r$ the backward time, is the continuous-time Markov chain on $\{0, 1, 2, \dots\} \cup \{\Delta\}$ with jump rates

$$q(k, k + 1) = k\sigma, \qquad q(k, k - 1) = \binom k2 + k\vartheta\nu_1, \qquad q(k, \Delta) = k\vartheta\nu_0 \qquad (k \ge 0),$$

and no other jumps; the states $0$ and $\Delta$ are absorbing.

## Expansion

Statement prerequisites:

- [Graphical representation of the two-type Moran model with selection and mutation](two-type-moran-model-graphical-representation.md)

## Sources

- E. Baake and A. Wakolbinger, *Lines of descent under selection*, J. Stat. Phys. 172 (2018), 156–174, <https://doi.org/10.1007/s10955-017-1921-9>, Section 4, Definition 1 (the killed ancestral selection graph in the diffusion limit) and (6) (the rates of its line-counting process, with $0$ and $\Delta$ absorbing). In the preprint, Definition 1 says that every ordered pair of lines coalesces at rate $1$, but (6), Section 3 and the generator in the proof of Proposition 1 have rate $1$ per unordered pair, $k(k - 1)/2$ in all; the page follows (6). Section, definition, equation and page numbers as in the preprint arXiv:1710.08209v1, pp. 8–10, which was read.
