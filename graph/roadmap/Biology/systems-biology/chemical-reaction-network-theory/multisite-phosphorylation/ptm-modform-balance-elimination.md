# Solving reduced modform balances by tree-weight ratios

Consider a multisite post-translational modification network in which every subnetwork graph $G_T$ is strongly connected. In the mass-action equations for the modforms, substitute the subnetwork formulas for all complex concentrations and set the resulting derivatives to zero. Extend $\mu^T_{j,v}$ by zero for $v\notin\sigma(T)$ and take $b^T_{u,j}=0$ for $u\notin\sigma(T)$. For distinct $u,v\in\{1,\ldots,N\}$ and $e=(e_1,\ldots,e_L)$, put

$$
\ell_{uv}(e)=\sum_{T\in\mathcal T} e_{w(T)}\sum_{j\in\gamma(T)} b^T_{u,j}\mu^T_{j,v}.
$$

These are the off-diagonal entries of the reduced balance matrix, with the diagonal chosen so that each column sums to zero. Define $G_S$ on $S_1,\ldots,S_N$ by giving it the edge $S_v\to S_u$ labelled by $\ell_{uv}$ whenever that polynomial is not identically zero. Assume $G_S$ is strongly connected, meaning each vertex can reach every other vertex by a directed path. Let $W_u(e)$ be the spanning-tree weight sum directed toward $S_u$. The reference minor $\rho_1(e)$, obtained by deleting the row and column of $S_1$ from the reduced balance matrix, equals $(-1)^{N-1}W_1(e)$ and is nonzero whenever every $e_w>0$.

For every $e\in\mathbb R^L$ with $\rho_1(e)\ne 0$, a real modform vector $s$ satisfies the reduced balances if and only if

$$
s_u=\frac{W_u(e)}{W_1(e)}s_1\qquad(1\le u\le N).
$$

## Depends on

- [Reaction networks for multisite post-translational modification](multisite-ptm-reaction-network.md)
- [Eliminating the complexes of a modification subnetwork](ptm-enzyme-complex-elimination.md)
- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

- [Principal minors of a directed Laplacian](directed-laplacian-principal-minor.md)
- [Markov chain tree theorem](../../stochastic-mass-action-metabolic-control-and-flu/tree-weight-vec-mul-eq-zero.md)

## Sources

- M. Thomson and J. Gunawardena, The rational parameterisation theorem for multisite post-translational modification systems, J. Theor. Biol. 261 (2009), 626–636, doi:10.1016/j.jtbi.2009.09.003, §3.4, Condition 2, equations (22)–(26), and Proposition 2; §3.5, reference-minor domain.
