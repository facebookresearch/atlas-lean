# Average consensus on a connected undirected graph

Let $G$ be a finite loopless undirected multigraph on the vertices $1, \dots, n$, $n \ge 2$, with positive edge weights, and let $L$ be its weighted Laplacian, so that $x^\top L x = \sum_{\{i, j\}} w_{ij}(x_i - x_j)^2$ summed over the edges. For times $t \ge 0$, with the derivative at zero taken from the right, consider the network of integrators $\dot x_i = \sum_{j} w_{ij}(x_j - x_i)$, that is $\dot x = -Lx$, and let $\bar x = \frac1n \mathbf{1}^\top x(0)$ be the initial average.

1. **Conservation.** $\mathbf{1}^\top x(t) = \mathbf{1}^\top x(0)$ for all $t \ge 0$.
2. **Average consensus.** If $G$ is connected, then $x(t) \to \bar x\,\mathbf{1}$ as $t \to \infty$ for every initial state, that is, $e^{-tL} \to \frac1n \mathbf{1}\mathbf{1}^\top$.
3. **Rate.** The disagreement $\delta(t) = x(t) - \bar x\,\mathbf{1}$ satisfies $\|\delta(t)\| \le e^{-\lambda_2 t}\|\delta(0)\|$, where $\lambda_2$ is the second-smallest eigenvalue of $L$ (the algebraic connectivity), which is positive exactly when $G$ is connected.
4. **Necessity of connectivity.** If $G$ is not connected, the averages over each connected component are separately conserved, so states with different component averages do not reach a common value.

## Sources

- R. Olfati-Saber and R. M. Murray, "Consensus problems in networks of agents with switching topology and time-delays", *IEEE Transactions on Automatic Control* 49(9), 2004 (preprint, <https://www.cds.caltech.edu/~murray/preprints/om04-tac.pdf>), Theorem 1 and Remark 4 (the Laplacian of a connected undirected graph has rank $n - 1$, and its quadratic form is the disagreement $\frac12\sum(x_j - x_i)^2$, p. 7), equation (14) ($\lambda_2$ as the minimal Rayleigh quotient on $\mathbf{1}^\perp$), Theorem 4 (protocol (A1), $\dot x = -Lx$, solves average consensus on strongly connected balanced digraphs, which include undirected graphs, p. 11), and Theorem 8 (the disagreement decays as $\|\delta(t)\| \le \|\delta(0)\|e^{-\kappa t}$ with $\kappa = \lambda_2$ of the mirror graph, p. 14).
