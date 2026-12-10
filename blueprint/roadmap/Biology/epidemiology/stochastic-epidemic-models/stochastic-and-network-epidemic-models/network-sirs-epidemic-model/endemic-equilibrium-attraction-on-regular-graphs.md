# Endemic equilibrium attraction on regular graphs

This page concerns the mean-field network SIRS model with vaccination on a regular graph, above the epidemic threshold. It asks which initial states are known to be attracted to the endemic equilibrium. The question is studied on the invariant set of states in which all nodes have the same probabilities.

**Model.** On an undirected connected graph $G=(V,E)$ with $N=|V|$ nodes and adjacency matrix $A=(a_{ij})$, where $a_{ij}=1$ if nodes $i$ and $j$ are linked and $a_{ij}=0$ otherwise, the first-order (independence) closure of the Markovian network SIRS epidemic with infection rate $\beta$ per edge, recovery rate $\delta$, immunity-loss rate $\gamma$ and vaccination rate $\sigma\ge 0$ gives the node-level mean-field equations

$$\dot S_i=-\beta S_i\sum_ja_{ij}I_j+\gamma R_i-\sigma S_i,\qquad \dot I_i=\beta S_i\sum_ja_{ij}I_j-\delta I_i,\qquad \dot R_i=\delta I_i-\gamma R_i+\sigma S_i ,$$

where $S_i,I_i,R_i$ are the probabilities that node $i$ is susceptible, infected or recovered, with $S_i+I_i+R_i=1$ forward invariant. The state space is the set of all $(S_i,I_i,R_i)_{i\in V}$ with entries in $[0,1]$ and $S_i+I_i+R_i=1$ for every $i$. Its interior is the part where every probability is positive. With $\tau=\beta/\delta$ and $\lambda_1(A)$ the largest eigenvalue (the spectral radius) of $A$, the epidemic threshold is

$$\tau_c=\frac{\gamma+\sigma}{\gamma}\cdot\frac{1}{\lambda_1(A)} .$$

For $\tau>\tau_c$ the system has a unique endemic equilibrium, an equilibrium with every $I_i>0$. Its domain of attraction is the set of initial states whose solutions converge to it.

**Regular graphs.** $G$ is *$d$-regular* if every node has exactly $d$ neighbours. Then the one-cell partition $\pi=\{V\}$ is equitable, and the set of cell-homogeneous states is

$$\tilde\Omega=\{S_i=S_j,\ I_i=I_j,\ R_i=R_j\ \text{for all } i,j\in V\}.$$

**Theorem.** Let $G$ be $d$-regular, $\tau>\tau_c$ and $\delta>\sigma$. Then the endemic equilibrium is asymptotically stable and $\tilde\Omega$ intersected with the interior of the state space (all node states equal, with every probability positive) lies in its domain of attraction.

## Expansion

For a regular graph the trivial one-cell partition is equitable, and the reduced system is a single planar SIRS model with contact number $\beta d$, whose phase-plane analysis gives convergence to the endemic point when $\delta>\sigma$. A sufficient eigenvalue condition for global stability imported from the heterogeneous mean-field literature is never met on regular graphs, which motivates this invariant-set route.

## Sources

- Stefania Ottaviano and Stefano Bonaccorsi, "Some aspects of the Markovian SIRS epidemic on networks and its mean-field approximation", arXiv:1912.11287 (2019), Section 4 (Stability analysis), Theorem attractivity (the attractivity theorem for regular graphs), <https://doi.org/10.48550/arXiv.1912.11287>.
