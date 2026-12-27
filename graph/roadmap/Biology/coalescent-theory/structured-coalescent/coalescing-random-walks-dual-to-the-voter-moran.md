# Coalescing random walks dual to the voter model on a finite graph

Let $G$ be a finite connected graph with at least two vertices. In the voter model on $G$, each vertex at rate $1$ adopts the opinion of a uniformly chosen neighbour. For coalescing random walks on $G$, each walk jumps at rate $1$ to a uniformly chosen neighbour, and two walks that meet move together from then on.

1. **Duality.** For deterministic initial opinions $\eta_0$ and every $t \ge 0$, the configuration $(\eta_t(x))_{x}$ has the law of $(\eta_0(X^x_t))_{x}$, where $(X^x)_{x}$ are coalescing random walks started from the vertices of $G$, one from each.
2. **Identity in state.** If the initial opinions are independent and identically distributed, with probability $s$ that two of them agree, then for vertices $x \ne y$

$$\mathbb{P}\bigl(\eta_t(x) = \eta_t(y)\bigr) = \mathbb{P}(\tau_{xy} \le t) + s\, \mathbb{P}(\tau_{xy} > t),$$

where $\tau_{xy}$ is the meeting time of the walks started at $x$ and $y$.

A single vertex is trivially absorbing and is excluded.

## Depends on

- [Finite simple graph](../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Uniform distribution on the finite set of neighbours](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-finset.md)
- [Independence of the initial opinions](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Equality in distribution](../../../Probability/foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Hitting time of the diagonal by the pair of walks](../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time.md)

## Proof depends on

- [Poisson construction of finite interacting particle systems](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/poisson-construction-of-finite-interacting-particle-systems.md)
- [Exponential interarrival times of a Poisson process](../../../Probability/point-processes/poisson-processes/has-law-interarrival.md)
- [Competing exponential clocks](../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/competing-exponential-clocks.md) for the $d$ copy clocks of rate $1/d$ at a vertex of degree $d$.
- [Finite voter-model duality with coalescing random walks](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/finite-voter-model-and-coalescing-random-walks.md)
- [Independence of two distinct members of an independent family](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-indep-fun.md)
- [Iterated expectation for an independent pair](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/integral-comp-eq-integral-integral-of-in.md) for the ancestral vertices and the initial opinions.

## Expansion

The conditional probability that $\eta_0(X_t^x)$ and $\eta_0(X_t^y)$ agree given the pair of ancestral vertices $(X_t^x,X_t^y)$, including the case when the vertices coincide.

## Sources

- T. M. Liggett, *Interacting Particle Systems*, Springer (1985) (voter duality).
- J. T. Cox and R. Durrett, The stepping stone model: new formulas expose old myths, *Ann. Appl. Probab.* 12 (2002), 1348–1377 (stepping stone model).
