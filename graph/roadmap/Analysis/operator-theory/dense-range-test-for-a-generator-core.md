# Range test on the graph-norm closure for a core of a contraction semigroup generator

Let $(T(t))_{t\ge0}$ be a strongly continuous contraction semigroup on a real Banach space $X$. Write $A$ for its generator, with $Au$ the norm limit of $(T(t)u-u)/t$ as $t\downarrow0$ on the domain $\mathcal D(A)$ where this limit exists. Let $D\subseteq\mathcal D(A)$ be a linear subspace.

Then $D$ is a core for $A$ if and only if $D$ is norm dense in $X$ and for some real $\lambda>0$,

$$
\{\lambda u-Au:u\in\overline D^{A}\}=X,
$$

where $\overline D^{A}$ is the closure of $D$ in $\mathcal D(A)$ for the graph norm $\|u\|_A=\|u\|+\|Au\|$. The core condition uses the closure of the restricted graph in $X\times X$.

## Depends on

- [Strongly continuous contraction semigroups, generators and cores](strongly-continuous-contraction-semigroups.md)

## Proof depends on

- [Simultaneous approximation of a vector and its operator value](sequential-test-for-an-operator-core.md)
- [Necessity half of Hille-Yosida: generators of contraction semigroups are dissipative](../../Probability/markov-chains/markov-processes-from-transition-semigroups/necessity-half-of-hille-yosida-generators-of-con.md)
- [A continuous map sends the closure of a set into the closure of its image](../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-image-of-closure.md)
- [Detecting closure by sequences in a Fréchet–Urysohn space](sequences-detect-closure.md)
- [Distance bound for a continuous semilinear map](operator-norm-control-of-distances.md)
- [Pairing two limits along a common filter](pairing-convergent-functions.md)

## Sources

- A. Eberle, [*Markov Processes*](https://uni-bonn.sciebo.de/s/ATMFSHEZNJgLSCD/download), University of Bonn lecture notes, 9 October 2025, §4.1, Theorems 4.9 and 4.11, pp. 92–94, for the positive resolvent and its bound; §4.2, pp. 97–99, for closedness and Theorem 4.15(i),(iv), which uses surjectivity on the graph-norm completion of a dense subspace.
- T. Masso-Rivetti, [*Semigroups of Contractions on Banach Spaces and Some Applications*](https://www3.nd.edu/~lnicolae/Tony_thesis.pdf), University of Notre Dame (2024), §1.3, Corollary 1.26, p. 19, for the equivalent dense range condition on $D$ (a senior thesis).
- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley (1986), Chapter 1, §3 (not read; unverified).
