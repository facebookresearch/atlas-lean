# Reluga–Galvani general approach for population games with vaccination

Population games in which individual payoffs depend on population-level epidemic outcomes, computed from Markov-chain life histories, have Nash equilibria; evolutionarily stable vaccination strategies are characterized by the sign of an invasion function, and imperfect vaccines can produce multiple equilibria.

Let each individual's life history be a finite-state continuous-time Markov chain whose transition rates depend on its own strategy $x\in[0,1]$ (vaccination probability) and continuously on the population strategy $y\in[0,1]$ through the equilibrium force of infection, and let $U(x,y)$ be the expected payoff, continuous in $(x,y)$ and affine in $x$. Define the invasion function $\Delta(y)=\partial_xU(x,y)$.

**Theorem (Reluga and Galvani, 2011).** Under the hypotheses above, a Nash equilibrium $y^*$ with $U(y^*,y^*)\ge U(x,y^*)$ for all $x$ exists, and an interior strategy $y^*$ is evolutionarily stable if

$$
\Delta(y^*)=0\quad\text{and}\quad\Delta'(y^*)<0,
$$

while boundary strategies are evolutionarily stable when $\Delta$ has the appropriate sign there; for imperfect vaccines $\Delta$ can have several zeros, giving multiple equilibria and bistability.

## Depends on

None.

## Proof depends on

- [Kakutani fixed-point theorem](../../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Life-history Markov chains, expected payoffs and their dependence on the population strategy.
2. Existence of Nash equilibria by a fixed-point argument.
3. Invasion function, evolutionary stability conditions and multiple equilibria for imperfect vaccines.

## Sources

- [T. C. Reluga and A. P. Galvani, *A general approach for population games with application to vaccination*, Mathematical Biosciences 230 (2011), 67-78](https://doi.org/10.1016/j.mbs.2011.01.003)
