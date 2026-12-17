# Eliminating the complexes of a modification subnetwork

For a subnetwork $T$ of a multisite post-translational modification network, set $E=E_{w(T)}$. Form a labelled directed graph $G_T$ with vertices $E$ and $Y_i$ for $i\in\gamma(T)$. Its labels from $E$ to $Y_i$, from $Y_i$ to $E$, and from $Y_i$ to $Y_j$ for $i\ne j$ are, respectively, $\sum_{u\in\sigma(T)}a^T_{u,i}s_u$, $\sum_{u\in\sigma(T)}b^T_{u,i}$, and $c^T_{i,j}$. Treat the $s_u$ as indeterminates when deciding which labels are identically zero, and omit those edges. Assume $G_T$ is strongly connected, meaning each vertex can reach every other vertex by a directed path.

For a labelled graph and a root $v$, write $W_v$ for the sum of products of edge labels over spanning trees directed toward $v$. In each such tree the root has no outgoing edge, and each other vertex has exactly one outgoing edge and a directed path to the root. An empty sum is zero and an empty product is one. In $G_T$, $W_E$ is a positive constant in the modform variables. Define the generalized Michaelis–Menten coefficients $\mu^T_{i,u}$ by the polynomial identity $W_{Y_i}/W_E=\sum_{u\in\sigma(T)}\mu^T_{i,u}s_u$.

For real concentration coordinates, the mass-action contributions of the reactions in $T$ to the derivatives of its complexes and its free enzyme all vanish if and only if

$$
y_i=e_{w(T)}\sum_{u\in\sigma(T)}\mu^T_{i,u}s_u\qquad(i\in\gamma(T)).
$$

## Depends on

- [Reaction networks for multisite post-translational modification](multisite-ptm-reaction-network.md)
- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

- [Principal minors of a directed Laplacian](directed-laplacian-principal-minor.md)
- [Markov chain tree theorem](../../stochastic-mass-action-metabolic-control-and-flu/tree-weight-vec-mul-eq-zero.md)

## Sources

- M. Thomson and J. Gunawardena, The rational parameterisation theorem for multisite post-translational modification systems, J. Theor. Biol. 261 (2009), 626–636, doi:10.1016/j.jtbi.2009.09.003, §3.3, Condition 1, equations (18)–(21), and Proposition 1; §3.5, proof of Theorem 2 for real specialization.
