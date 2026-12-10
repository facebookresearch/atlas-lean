# Single-input structural controllability through a minimal upstream node set

**Setting.** Consider a nonempty directed network of $N \ge 1$ nodes in which each node $i$ is a single-input single-output linear system with a proper rational transfer function

$$G_i(s) = \frac{n_i(s)}{d_i(s)},$$

where $n_i$ and $d_i$ are generic polynomials of finite but arbitrary (and possibly node-dependent) order, with $\deg n_i \le \deg d_i$ and positive dynamic order $\deg d_i \ge 1$: every coefficient up to the order of the polynomial is a free nonzero parameter, and node $i$ carries the $\deg d_i$ states of a minimal realization of $G_i$. Node $i$ is driven by the weighted sum of the outputs of its in-neighbours plus any external inputs, $X_i(s) = G_i(s)\big[\sum_k a_{ik}X_k(s) + \sum_j b_{ij}U_j(s)\big]$.

**Upstream node set.** Call a set $D$ of nodes an upstream set if every node of the network is downstream of (reachable by a directed path from) at least one node of $D$; the source paper calls a minimum such set the power dominating set (PDS). Attach a single control node carrying the input $u$ to every node of a minimum upstream set $D$.

**Proposition (one input at the upstream set).** Under these hypotheses the network is structurally controllable with one independent input ($N_D = 1$) connected to a minimum upstream set $D$. Connecting the input(s) to at least an upstream set is also necessary for controllability.

## Remarks

**The source's claims beyond the statement above.** Proposition 2 of Cowan et al. (2012) allows at each node "an arbitrary, proper, rational transfer function", and the paragraph before Definition 1 states: "Obviously, controllability requires connecting the input(s) at least to this set".

## Sources

- N. J. Cowan, E. J. Chastain, D. A. Vilhena, J. S. Freudenberg, C. T. Bergstrom, "Nodal dynamics, not degree distributions, determine the structural controllability of complex networks", PLoS ONE 7(6) (2012) e38398, Definition 1, Proposition 2, Equation (5) and Figure 1, <https://doi.org/10.1371/journal.pone.0038398>, PMCID PMC3382243.
