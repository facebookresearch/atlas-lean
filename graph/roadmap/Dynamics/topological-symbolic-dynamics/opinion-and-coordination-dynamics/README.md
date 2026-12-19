# Opinion and coordination dynamics

Discrete-time collective belief formation, bounded-confidence clustering, coordination contagion on graphs, and continuum limits of opinion dynamics.

## Averaging and stubborn-agent models

- [Golub–Jackson wisdom of crowds in DeGroot learning](golub-jackson-wisdom-of-crowds.md)
- [Friedkin–Johnsen stubborn-agent opinion model](friedkin-johnsen-opinion-model.md)
- [Equilibrium and persistent disagreement in Friedkin–Johnsen dynamics](friedkin-johnsen-equilibrium-and-disagreement.md)
- [DeGroot opinion dynamics and consensus](de-groot/README.md)

## Bounded-confidence opinion dynamics

- [Synchronous Hegselmann–Krause bounded-confidence opinion dynamics](hegselmann-krause-opinion.md): let $x_i(t) \in \mathbb R^d$ be the opinion of agent $i$ among $n$ agents at integer time $t \ge 0$, with $n,d \ge 1$. From any initial profile, all agents simultaneously replace their opinions by the uniform averages over their respective neighborhoods.
- [Confidence neighborhoods](confidence-neighbors.md): for a fixed radius $\varepsilon > 0$, the set $N_i(t)$ consists of all agents $j$ with $\|x_j(t)-x_i(t)\|_2 \le \varepsilon$, including $i$ itself. The simple undirected interaction graph $G(t)$ joins distinct agents $i$ and $j$ exactly when $j \in N_i(t)$.
- [Confidence weights](confidence-weights.md): row $i$ of the row-stochastic matrix $A(x(t))$ assigns weight $1/|N_i(t)|$ to each agent in $N_i(t)$ and zero elsewhere. The update $x(t+1)=A(x(t))\,x(t)$ is one [DeGroot step](de-groot/degroot-opinion.md) in each coordinate.
- [Order preservation and convex-hull contraction in Hegselmann–Krause dynamics](hegselmann-krause-order-preservation-and-convex-hull.md)
- [Quadratic energy dissipation in Hegselmann–Krause dynamics](hegselmann-krause-energy-lyapunov-monotonicity.md)
- [Finite-time convergence and clustering in Hegselmann–Krause dynamics](hegselmann-krause-finite-time-convergence-and-clustering.md)

## Contagion and continuum limits

- [Cohesive sets and Morris's contagion characterization](p-cohesive-sets-and-morris-contagion-characterization.md)
- [Macroscopic kinetic limits and opinion fragmentation](nonlinear-consensus-and-opinion-fragmentation-frontier.md)

## Related topics

- [Average consensus on a connected undirected graph](../../../Analysis/control-theory/average-consensus-on-a-connected-undirected-graph.md)
- [From finite Hegselmann–Krause clusters to a stationary renewal model](../../../Probability/point-processes/finite-clusters-and-the-stationary-renewal-hk-model.md)
- [The strong 2R conjecture for Hegselmann–Krause cluster locations and sizes](../../../Probability/point-processes/strong-2r-conjecture-for-hk-cluster-locations-and-sizes.md)
- [Finite voter-model duality with coalescing random walks](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/finite-voter-model-and-coalescing-random-walks.md)
- [Network Contagion and Influence](../../../GameTheory/noncooperative-games/potential-games/network-contagion-and-influence/README.md) and [Monotonicity and termination of irreversible threshold processes](../../../GraphTheory/social-networks/termination-of-threshold-activation-processes.md)
- [Social and complex networks](../../../GraphTheory/social-networks/README.md)

- [Susceptibility matrix](susceptibility-matrix.md)

## Sources
- [Single-cluster limit for rotationally symmetric Eulerian opinions](rotational-symmetry-in-eulerian-bounded-confidence.md)

- R. Hegselmann and U. Krause, ["Opinion dynamics and bounded confidence: models, analysis and simulation"](https://www.jasss.org/5/3/2.html), *Journal of Artificial Societies and Social Simulation* 5 (2002), no. 3, paper 2.
- V. D. Blondel, J. M. Hendrickx, and J. N. Tsitsiklis, ["On Krause's multi-agent consensus model with state-dependent connectivity"](https://doi.org/10.1109/TAC.2009.2024564), *IEEE Transactions on Automatic Control* 54 (2009), no. 11, 2586–2597, Section II.
