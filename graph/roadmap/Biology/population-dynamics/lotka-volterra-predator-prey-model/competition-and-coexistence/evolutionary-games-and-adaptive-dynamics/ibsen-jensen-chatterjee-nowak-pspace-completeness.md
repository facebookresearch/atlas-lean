# Ibsen-Jensen-Chatterjee-Nowak computational complexity of spatial evolutionary dynamics

Natural decision questions about deterministic evolutionary dynamics on graphs are PSPACE-complete, and fixation questions for stochastic frequency-dependent dynamics are computationally hard.

Consider a population on a graph whose vertices carry strategies of a finite game; in the deterministic model each vertex updates by a fixed rule (e.g. adopting the strategy of the neighbour with highest payoff), and in the stochastic model updates follow a Moran-type process with game-dependent fitness. Inputs are encoded by the graph, the payoff matrix and the initial configuration.

**Theorem (Ibsen-Jensen, Chatterjee and Nowak, 2015).** Deciding whether the deterministic dynamics ever reaches a configuration in which a given strategy occupies all vertices is PSPACE-complete, and the analogous qualitative and approximation questions for fixation in stochastic frequency-dependent dynamics are PSPACE-hard,

whereas for the constant-fitness Moran process on undirected graphs the fixation probability can be approximated in polynomial time. Thus spatial evolutionary game dynamics can encode arbitrary polynomial-space computation.

## Depends on

None.

## Proof depends on

- [TQBF is PSPACE-complete](../../../../../TheoryOfComputation/completeness-other-classes/true-quantified-boolean-formulas/tqbf-pspace-complete.md)
- [Uniqueness of the birth-death Moran fixation probabilities on graphs](../../../../../Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-on-graphs/fixation-prob-from-eq-of-harmonic.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Models of deterministic and stochastic spatial evolutionary game dynamics on graphs.
2. Polynomial reductions from PSPACE-complete problems (such as true quantified Boolean formulas) to evolutionary dynamics questions.
3. Membership in PSPACE and hardness of stochastic fixation questions; contrast with the constant-fitness case.

## Sources

- [R. Ibsen-Jensen, K. Chatterjee and M. A. Nowak, *Computational complexity of ecological and evolutionary spatial dynamics*, Proc. Natl. Acad. Sci. USA 112 (2015), 15636-15641](https://doi.org/10.1073/pnas.1511366112)
