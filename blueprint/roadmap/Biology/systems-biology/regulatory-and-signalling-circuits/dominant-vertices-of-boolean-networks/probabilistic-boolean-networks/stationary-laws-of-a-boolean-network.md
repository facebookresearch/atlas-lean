# Stationary laws of a Boolean network

This page looks at the deterministic special case of a probabilistic Boolean network, with one network and no gene perturbation. It asks which probability vectors on the states are stationary for its Markov chain, when that law is unique, and when the chain converges to it from every start.

**Setting.** A Boolean network (BN) on genes $x_1, \dots, x_n$ is a map $f : \{0,1\}^n \to \{0,1\}^n$ updated synchronously, $x(t+1) = f(x(t))$. In the deterministic case ($r = 1$, $p = 0$) of a probabilistic Boolean network the state process is the Markov chain on $\{0,1\}^n$ with transition matrix $T$, where $T(s, w) = 1$ iff $w = f(s)$ and $T(s, w) = 0$ otherwise.

**Definitions.** An attractor is a set of states $\{a_1, \dots, a_m\}$ that a trajectory reaches and then cycles among forever in a fixed order. It is a fixed point when $m = 1$ ($f(a_1) = a_1$) and an attractor cycle otherwise. The basin of an attractor is the set of states from which the trajectory eventually reaches it. A probability vector $\pi$ on $\{0,1\}^n$ is stationary if $\pi T = \pi$ and $\sum_s \pi(s) = 1$. The chain converges to $\pi$ from every initial law if $\mu T^t \to \pi$ as $t \to \infty$ for every probability vector $\mu$.

**Theorem.** In the deterministic case ($r = 1$, $p = 0$), every trajectory enters an attractor (a fixed point or a cycle) and the basins partition $\{0,1\}^n$. Any probability vector that is uniform on each attractor cycle and zero off the attractors is stationary; the stationary distribution is unique iff there is exactly one attractor, and the chain converges to it from every initial law iff that attractor is a single fixed point.

## Depends on

- [Markov chain and transition matrix of a PBN](markov-chain-and-transition-matrix-of-a-pbn.md)

## Proof depends on

- [Markov chain and transition matrix of a PBN](markov-chain-and-transition-matrix-of-a-pbn.md)

## Expansion

In the deterministic case the chain moves along the functional graph of $f$, a cycle of length $L$ supports the uniform law on it (stationary but periodic), and mixtures over attractors give all stationary laws.

## Sources

- Y. Xiao, "A tutorial on analysis and simulation of Boolean gene regulatory network models", Current Genomics 10 (2009), 511–525, Section 2 (Definition 4, attractors and basins) and Section 3.1.3 (stationary and steady-state distributions of a Boolean network), <https://doi.org/10.2174/138920209789208237> (PMC2808677).
