# Afraimovich-Zhigulin-Rabinovich stable heteroclinic channels

In generalized Lotka-Volterra models of competing inhibitory neural populations, explicit inequalities give a chain of saddles, each with a one-dimensional unstable manifold leading to the next, ending at a stable state; for saddle values above one a tube around the chain attracts trajectories: a stable heteroclinic channel.

Let $\dot a_i = a_i\big(\sigma_i - \sum_{j=1}^{n} \rho_{ij} a_j\big)$, $i = 1, \dots, n$, $n \ge 2$, on $\mathbb{R}^n_{\ge 0}$ with $\sigma_i > 0$, $\rho_{ii} = 1$, $\rho_{ij} > 0$, and let $Q_i = \sigma_i e_i$; the eigenvalues at $Q_i$ are $-\sigma_i$ and $\sigma_j - \rho_{ji}\sigma_i$, $j \ne i$. Assume for $i = 1, \dots, n-1$ that $\sigma_{i+1} - \rho_{i+1,i}\sigma_i > 0$ and $\sigma_j - \rho_{ji}\sigma_i < 0$ for $j \notin \{i, i+1\}$, that the unstable manifold of $Q_i$ in the face spanned by $e_i, e_{i+1}$ ends at $Q_{i+1}$, and at the terminal state that $\sigma_j - \rho_{jn}\sigma_n < 0$ for all $j \ne n$, so $Q_n$ is a stable node.

**Theorem (Afraimovich, Zhigulin and Rabinovich, 2004).** Under the hypotheses above, $Q_1, \dots, Q_{n-1}$ are saddles with one-dimensional unstable manifolds forming the heteroclinic chain $Q_1 \to Q_2 \to \dots \to Q_n$, and if the saddle values satisfy

$$
\nu_i = \frac{\min_{j \ne i+1} |\lambda^{s}_{i,j}|}{\lambda^{u}_i} > 1 \qquad (i = 1, \dots, n - 1),
$$

where $\lambda^u_i = \sigma_{i+1} - \rho_{i+1,i}\sigma_i$ and $\lambda^s_{i,j}$ are the stable eigenvalues at $Q_i$, then for every sufficiently small tube $V$ around the chain there is a neighbourhood $U$ of a point of $W^u(Q_1)$ such that trajectories starting in $U$ stay in $V$ and pass $Q_1, \dots, Q_{n-1}$ in order before converging to $Q_n$: a finite stable heteroclinic channel with a stable endpoint, giving reproducible sequential activity (winnerless competition).

## Depends on

None.

## Proof depends on

- [Sink condition for robust regular heteroclinic cycles](../../neural-fields-rate-networks-and-oscillators/neural-networks-fields-and-perception/robust-heteroclinic-cycles-in-neural-networks/sink-condition-for-robust-regular-heteroclinic-cycles.md)
- [Asymptotic stability implies Lyapunov stability](../../../../Dynamics/smooth-dynamics/stability-of-equilibria/is-lyapunov-stable-on-2.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Equilibria Q_i, their eigenvalues and the invariant two-dimensional faces containing the connections.
2. Sign conditions making Q_1, ..., Q_{n-1} saddles with one-dimensional unstable manifolds and Q_n a stable node.
3. Passage estimates near each saddle with saddle value above one and invariance of the tube up to the terminal state.

## Sources

- [V. S. Afraimovich, V. P. Zhigulin and M. I. Rabinovich, *On the origin of reproducible sequential activity in neural circuits*, Chaos 14 (2004), 1123-1129](https://doi.org/10.1063/1.1819625)
