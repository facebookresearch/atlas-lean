# Gap-Hamming Distance promise problem

The Gap-Hamming Distance promise problem $\mathrm{GHD}_{n, g}$ asks Alice and Bob, given $x, y \in \{0,1\}^n$, to distinguish $\Delta(x, y) \ge n/2 + g$ from $\Delta(x, y) \le n/2 - g$, under promise-problem randomized communication error.

## Definition

Let $n \ge 1$ be an integer and let $g \in (0, n/2]$ be a gap parameter. For $x, y \in \{0,1\}^n$, let $\Delta(x, y) = |\{i \in \{1, \dots, n\} : x_i \ne y_i\}|$ denote their Hamming distance. The *Gap-Hamming Distance promise problem* $\mathrm{GHD}_{n, g}$ is the partial Boolean function defined on the promise domain $\mathcal{D}_{n, g}$ of pairs $(x, y) \in \{0,1\}^n \times \{0,1\}^n$ satisfying $|\Delta(x, y) - n/2| \ge g$ by

$$
\mathrm{GHD}_{n, g}(x, y) = \begin{cases} 1 & \text{if } \Delta(x, y) \ge n/2 + g, \\ 0 & \text{if } \Delta(x, y) \le n/2 - g. \end{cases}
$$

A two-party public-coin randomized protocol computes a promise problem $f : \mathcal{D} \to \{0,1\}$ with error at most $\varepsilon \in [0, 1/2)$ if its error probability is at most $\varepsilon$ on every $(x, y) \in \mathcal{D}$ (its behavior outside $\mathcal{D}$ is unconstrained); $R_\varepsilon(f)$ denotes the minimum worst-case cost of such a protocol.

## Depends on

- [Public-coin randomized protocol](../../communication-complexity/randomized-communication-protocols/public-coin-protocol.md)
- [Randomized communication complexity](../../communication-complexity/randomized-communication-protocols/rand-complexity.md)

## Proof depends on

- [Public-coin randomized protocol](../../communication-complexity/randomized-communication-protocols/public-coin-protocol.md)
- [Randomized communication complexity](../../communication-complexity/randomized-communication-protocols/rand-complexity.md)

## Sources

- P. Indyk and D. Woodruff, "Tight lower bounds for the distinct elements problem", *Proceedings of the 44th Annual IEEE Symposium on Foundations of Computer Science (FOCS)*, pp. 283–288, 2003, [https://doi.org/10.1109/SFCS.2003.1238202](https://doi.org/10.1109/SFCS.2003.1238202).
- A. Chakrabarti and O. Regev, "An optimal lower bound on the communication complexity of Gap-Hamming-Distance", *SIAM Journal on Computing* 41(5):1299–1317, 2012, [https://doi.org/10.1137/120861072](https://doi.org/10.1137/120861072).
