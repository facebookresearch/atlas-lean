# Angeli-De Leenheer-Sontag theorem: reaction networks with a sign-consistent R-graph are monotone in reaction coordinates and converge to equilibria

A reaction network whose reaction graph is sign-consistent is monotone in reaction coordinates, and with persistence and boundedness its trajectories converge to equilibria.

Let $x'=\Gamma R(x)$ be a reaction network with stoichiometric matrix $\Gamma$ and $C^1$ rate vector $R$ satisfying the source's monotonicity conditions ($\partial R_j/\partial x_i\ge0$ for reactants, $=0$ for non-reactants). Write $x(t)=x_0+\Gamma\xi(t)$ with reaction extents $\xi$ satisfying $\xi'=R(x_0+\Gamma\xi)$. The R-graph has the reactions as vertices, with an edge of sign determined by the shared species between two reactions; it is consistent if every undirected cycle has an even number of negative edges.

**Theorem (Angeli, De Leenheer and Sontag, 2010).** Under the hypotheses above, if the R-graph is consistent, the reaction-coordinate dynamics are monotone with respect to an orthant order; if moreover the network is persistent and its stoichiometric classes are bounded, every solution converges to the set of equilibria, and under strong monotonicity almost every solution converges to an equilibrium:

$$
\text{R-graph consistent}\ \implies\ \xi\ \text{monotone};\quad +\ \text{persistence, boundedness}\ \implies\ \omega(x_0)\subseteq E .
$$

Monotonicity in reaction coordinates can hold when the species interaction graph is not sign-consistent, which extends monotone-systems arguments to many enzymatic networks.

## Depends on

None.

## Proof depends on

- [Hirsch theorem: almost every trajectory of a strongly monotone flow converges to equilibria](../../../systems-biology/cell-and-tissue-dynamics/gene-circuit-logic-and-stochastic-kinetics/hirsch-generic-convergence-strongly-monotone.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Reaction coordinates and the induced dynamics.
2. R-graph, its edge signs and the consistency condition.
3. Monotonicity with respect to an orthant order and generic convergence of strongly monotone flows.
4. Global convergence results for persistent networks with bounded classes.

## Sources

- [D. Angeli, P. De Leenheer and E. D. Sontag, *Graph-theoretic characterizations of monotonicity of chemical networks in reaction coordinates*, Journal of Mathematical Biology 61(4) (2010), 581-616.](https://doi.org/10.1007/s00285-009-0309-0)
