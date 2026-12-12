# Castellano–Pastor-Satorras vanishing quenched mean-field SIS threshold

In the quenched mean-field (individual-based) approximation of SIS dynamics on a graph, the epidemic threshold is $1/\lambda_1$, and $\lambda_1\ge\sqrt{k_{\max}}$ and $\lambda_1\ge\sqrt{\langle k^2\rangle}$; so the threshold tends to zero whenever the largest degree diverges, whatever the degree exponent.

Let $G$ be a connected simple undirected graph on $N\ge 2$ nodes with adjacency matrix $A$, degrees $k_1,\dots,k_N$, maximum degree $k_{\max}$ and $\langle k^2\rangle=\frac1N\sum_ik_i^2$, and let $\lambda_1$ be the spectral radius of $A$. In the quenched mean-field (NIMFA) SIS model each infected node infects each neighbour at rate $\beta>0$ and recovers at rate $\delta>0$; with $\tau=\beta/\delta$ the disease-free state is stable if $\tau\lambda_1<1$ and unstable if $\tau\lambda_1>1$, so the threshold is $\tau_c^{\mathrm{QMF}}=1/\lambda_1$.

**Theorem (Castellano and Pastor-Satorras, 2010).** Under the hypotheses above,

$$
\tau_c^{\mathrm{QMF}}=\frac{1}{\lambda_1}\le\min\Bigl\{\frac{1}{\sqrt{k_{\max}}},\ \frac{1}{\sqrt{\langle k^2\rangle}}\Bigr\},
$$

because $A$ dominates entrywise the adjacency matrix of the star formed by a node of degree $k_{\max}$ and its neighbours, whose spectral radius is $\sqrt{k_{\max}}$ (eigenvector $(\sqrt{k_{\max}},1,\dots,1)$), and because $\lambda_1^2=\rho(A^2)\ge\mathbf{1}^TA^2\mathbf{1}/N=\langle k^2\rangle$. Hence along any sequence of graphs with $k_{\max}\to\infty$ the quenched mean-field threshold tends to zero, also for power-law degree distributions with exponent $\gamma>3$ whose heterogeneous mean-field threshold $\langle k\rangle/\langle k^2\rangle$ stays positive; the source argues that hubs and their neighbourhoods sustain the infection in this regime.

## Depends on

None.

## Proof depends on

- [NIMFA equations and their spectral epidemic threshold](../../epidemics-on-networks/mean-field-and-pair-approximations/n-intertwined-mean-field-approximation/nimfa-equations-and-their-spectral-epidemic-threshold.md)
- [Monotonicity of the spectral radius on nonnegative matrices](../../../../Analysis/numerical-analysis/stationary-iterative-methods/regular-splittings-and-m-matrices/spectral-radius-is-monotone-on-nonnegative-matrices.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Quenched mean-field SIS equations and the spectral threshold $1/\lambda_1$.
2. Star-subgraph lower bound via monotonicity of the spectral radius and the Rayleigh bound $\lambda_1^2\ge\langle k^2\rangle$.
3. Consequences for sequences of graphs with diverging maximum degree and comparison with heterogeneous mean-field theory.

## Sources

- [C. Castellano and R. Pastor-Satorras, *Thresholds for Epidemic Spreading in Networks*, Physical Review Letters 105 (2010), 218701](https://doi.org/10.1103/PhysRevLett.105.218701)
