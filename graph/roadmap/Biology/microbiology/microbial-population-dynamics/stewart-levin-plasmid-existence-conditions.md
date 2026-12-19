# Stewart-Levin conditions for the existence of conjugative plasmids

A costly conjugative plasmid can invade a plasmid-free bacterial population exactly when its transfer rate times the density of plasmid-free cells exceeds the combined cost of carriage and segregational loss.

Let resource $r$, plasmid-free cells $n_-$ and plasmid-bearing cells $n_+$ in a chemostat satisfy $r' = D(r^0 - r) - e(\psi_-(r)n_- + \psi_+(r)n_+)$, $n_+' = (1 - \tau)\psi_+(r)n_+ + \gamma n_+n_- - Dn_+$, $n_-' = \psi_-(r)n_- + \tau\psi_+(r)n_+ - \gamma n_+n_- - Dn_-$, with $D, r^0, e, \gamma > 0$, segregation probability $\tau \in [0, 1)$, and increasing uptake functions $\psi_\pm$ with $\psi_\pm(0) = 0$ (the plasmid cost is $\psi_+ < \psi_-$). Let $(r_-^*, n_-^*)$ be the plasmid-free equilibrium, $\psi_-(r_-^*) = D$, $n_-^* = (r^0 - r_-^*)/e > 0$.

**Theorem (Stewart and Levin, 1977).** The plasmid can invade the plasmid-free equilibrium if and only if its per-capita growth rate there is positive:

$$
\gamma n_-^* > D - (1 - \tau)\psi_+(r_-^*),
$$

that is, conjugative transfer must outweigh the growth cost $\psi_-(r_-^*) - \psi_+(r_-^*)$ plus segregational loss $\tau\psi_+(r_-^*)$; the right-hand side is positive whenever the plasmid is costly or segregates. Stewart and Levin give the corresponding existence and stability conditions for equilibria containing plasmid-bearing cells.

## Depends on

None.

## Proof depends on

- [Global dynamics of the single-species chemostat](../../../Biology/population-dynamics/chemostat/global-dynamics-of-the-single-species-chemostat.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Chemostat model of plasmid-free and plasmid-bearing populations with conjugation and segregation.
2. Invasion analysis of the plasmid-free equilibrium.
3. Existence and stability conditions for plasmid-bearing equilibria.

## Sources

- [F. M. Stewart and B. R. Levin, *The population biology of bacterial plasmids: a priori conditions for the existence of conjugationally transmitted factors*, Genetics 87 (1977), 209-228](https://doi.org/10.1093/genetics/87.2.209)
