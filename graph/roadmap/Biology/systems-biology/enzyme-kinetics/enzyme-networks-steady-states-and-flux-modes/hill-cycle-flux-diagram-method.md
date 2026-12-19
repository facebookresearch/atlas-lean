# Hill's cycle flux theorem: steady-state fluxes of a reversible kinetic diagram decompose into cycle fluxes given by spanning-tree diagrams

In a kinetic diagram with reversible first-order transitions, every steady-state net flux is a sum of cycle fluxes, each given by the imbalance of rate products around the cycle times a sum of spanning-forest diagrams, divided by the sum of all directional diagrams.

Let a kinetic diagram be a finite connected simple graph $G=(V,E)$ whose states are joined by edges $\{i,j\}$ carrying first-order rate constants $k_{ij}>0$ and $k_{ji}>0$, defining a continuous-time Markov chain (or the linear kinetics of one enzyme molecule) with stationary distribution $p$. A directional diagram of state $i$ is a spanning tree of $G$ with all edges directed towards $i$, valued by the product of the rate constants along its directed edges; let $\Sigma_i$ be the sum of these values and $\Sigma=\sum_i\Sigma_i$. For a cycle $\kappa$ of $G$ (a simple cycle of length at least three) with a chosen orientation, let $\Pi_\kappa^{+}$ and $\Pi_\kappa^{-}$ be the products of the rate constants around $\kappa$ in the two directions. A flux diagram of $\kappa$ is a spanning subgraph formed by $\kappa$ and a forest in which every vertex off $\kappa$ has a directed path into $\kappa$; let $\Sigma_\kappa$ be the sum of the products of rate constants along the forest edges, so $\Sigma_\kappa=1$ when $\kappa$ contains all states.

**Theorem (Hill, 1966).** Under the hypotheses above, one has $p_i=\Sigma_i/\Sigma$, and for every edge $\{i,j\}$ the net steady-state flux from $i$ to $j$ equals the signed sum of the cycle fluxes over all cycles containing that edge, with $\epsilon_\kappa(i\to j)=+1$ if the chosen orientation of $\kappa$ traverses the edge from $i$ to $j$ and $-1$ if it traverses it from $j$ to $i$, where:

$$
J_\kappa=\frac{\bigl(\Pi_\kappa^{+}-\Pi_\kappa^{-}\bigr)\,\Sigma_\kappa}{\Sigma},\qquad p_ik_{ij}-p_jk_{ji}=\sum_{\kappa\ni\{i,j\}}\epsilon_\kappa(i\to j)\,J_\kappa .
$$

Reversing the orientation of a cycle changes the signs of both $J_\kappa$ and $\epsilon_\kappa(i\to j)$, so each product $\epsilon_\kappa J_\kappa$, and hence the decomposition, is independent of the choices. Consequently all net fluxes vanish if and only if $\Pi_\kappa^{+}=\Pi_\kappa^{-}$ for every cycle, which is Kolmogorov's criterion for detailed balance; on a tree there are no cycles and the steady state is always detailed-balanced. For a single three-state cycle the formula gives the current $J=(k_{12}k_{23}k_{31}-k_{21}k_{32}k_{13})/\Sigma$ on every edge in the direction $1\to2\to3\to1$; for example clockwise rates $2$ and reverse rates $1$ give $\Sigma=21$ and $J=7/21=1/3$.

## Depends on

None.

## Proof depends on

- [Markov chain tree theorem](../../../../Biology/systems-biology/stochastic-mass-action-metabolic-control-and-flu/tree-weight-vec-mul-eq-zero.md)
- [Detailed balance for cycle weights](../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/cycle-weight-detailed-balance.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Kinetic diagrams, directional diagrams and the steady state via the Markov chain tree theorem.
2. Flux diagrams of a cycle and the cycle flux formula.
3. Edge fluxes as sums of cycle fluxes; independence of orientations.
4. Detailed balance as the vanishing of every cycle flux (Kolmogorov's criterion).

## Sources

- [T. L. Hill, *Studies in irreversible thermodynamics IV. Diagrammatic representation of steady state fluxes for unimolecular systems*, Journal of Theoretical Biology 10 (1966), 442-459.](https://doi.org/10.1016/0022-5193(66)90137-8)
