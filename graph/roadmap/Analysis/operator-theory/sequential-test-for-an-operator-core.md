# Simultaneous approximation of a vector and its operator value

Let $A:\mathcal D(A)\to X$ be a closed linear operator on a Banach space $X$, so its graph is closed in $X\times X$. For a linear subspace $D\subseteq\mathcal D(A)$ the following are equivalent:

1. $D$ is a core for $A$: the closure of $\{(v,Av):v\in D\}$ in $X\times X$ is the graph of $A$.
2. $D$ is dense in $\mathcal D(A)$ for the graph norm $\|u\|_A=\|u\|+\|Au\|$.
3. For every $u\in\mathcal D(A)$ there is a sequence $(u_n)$ in $D$ such that $u_n\to u$ and $Au_n\to Au$ in the norm of $X$.

## Depends on

- [Strongly continuous contraction semigroups, generators and cores](strongly-continuous-contraction-semigroups.md)
- [Normed vector space](../banach-spaces/normed-spaces/normed-space.md)
- [Complete uniform space](../../Topology/uniform-spaces/complete-space.md)
- [Closed set](../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Product topology](../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)

## Proof depends on

- [Detecting closure by sequences in a Fréchet–Urysohn space](sequences-detect-closure.md)
- [Pairing two limits along a common filter](pairing-convergent-functions.md)

## Sources

- A. Eberle, [*Markov Processes*](https://uni-bonn.sciebo.de/s/ATMFSHEZNJgLSCD/download), University of Bonn lecture notes, 9 October 2025, §4.2, Definitions 4.13–4.14 and (4.14), pp. 97–98.
- T. Masso-Rivetti, [*Semigroups of Contractions on Banach Spaces and Some Applications*](https://www3.nd.edu/~lnicolae/Tony_thesis.pdf), University of Notre Dame senior thesis (2024), §1.3, Definition 1.25, p. 19.

## Related topics

- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](symmetric-and-closed-unbounded-operators/graph-norm-and-smallest-closed-extension.md)
