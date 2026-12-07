# First-order condition for incidence weights

This page concerns the identification of the weights of a convex mixture of incidence functions in a diffusive SIR model from observed densities. It asks which condition an optimal weight vector must satisfy, expressed through a backward adjoint system.

**State system.** On a bounded smooth domain $\mathcal O \subset \mathbb R^N$ with $N \in \{1, 2, 3\}$, a time horizon $T > 0$ and $Q_T = \mathcal O\times(0,T)$, let

$$S_t - d_1\Delta S = -\sum_{i=1}^m \theta_i f_i(S,I), \qquad I_t - d_2\Delta I = \sum_{i=1}^m \theta_i f_i(S,I) - \gamma I, \qquad R_t - d_3\Delta R = \gamma I,$$

where the subscript $t$ is the time derivative and $\Delta$ is the Laplacian in the space variable $x$. The system has homogeneous Neumann boundary conditions, that is $\nabla S\cdot n = \nabla I\cdot n = \nabla R\cdot n = 0$ on $\partial\mathcal O\times(0,T)$ with $n$ the outward unit normal. It has non-negative initial data $(S_0,I_0,R_0) \in H^2(\mathcal O)^3$ satisfying the Neumann condition, diffusion rates $d_k > 0$ and recovery rate $\gamma > 0$. Here $H^k = H^k(\mathcal O)$ is the Sobolev space of order $k$. The candidate incidence functions $f_1,\dots,f_m : [0,\infty)^2 \to [0,\infty)$ are continuously differentiable with $f_i(0,I) = f_i(S,0) = 0$ for all $(S,I) \in [0,\infty)^2$, and $\partial_S f_i$, $\partial_I f_i$ are their partial derivatives in $S$ and in $I$. The weights range over the simplex

$$\mathcal U_{ad} = \Big\{\theta \in \mathbb R^m : \theta_i \ge 0,\ \sum_{i=1}^m \theta_i = 1\Big\}.$$

Each $\theta \in \mathcal U_{ad}$ yields a unique global strong solution $\mathcal F(\theta) = (S_\theta,I_\theta,R_\theta)$, bounded in $L^2(0,T;H^2) \cap L^\infty(0,T;H^1) \cap L^\infty(Q_T)$ uniformly in $\theta$.

**Identification problem.** Given observations $S^{ob}, I^{ob} \in L^2(Q_T)$ and $\sigma > 0$,

$$\min_{\theta\in\mathcal U_{ad}} \mathcal J(\theta) = \int_{Q_T}|S_\theta - S^{ob}|^2 + \int_{Q_T}|I_\theta - I^{ob}|^2 + \frac\sigma2\|\theta\|^2_{\mathbb R^m},$$

where $\|\theta\|_{\mathbb R^m}$ is the Euclidean norm of $\theta$. The reduced cost is the map $\theta \mapsto \mathcal J(\theta)$, and $\theta^*$ is optimal when it is a minimizer of this problem. For an optimal $\theta^*$, write $(S^*,I^*,R^*) = \mathcal F(\theta^*)$ for its state, and $P = (P_1,P_2,P_3)$ for the adjoint state.

**Theorem.** If $\theta^*$ is optimal and $(P_1,P_2,P_3)$ solves the backward adjoint system

$$-P_{1,t} - d_1\Delta P_1 = \sum_i\theta^*_i\,\partial_S f_i(S^*,I^*)(P_2 - P_1) + 2(S^* - S^{ob}),$$

$$-P_{2,t} - d_2\Delta P_2 = \sum_i\theta^*_i\,\partial_I f_i(S^*,I^*)(P_2 - P_1) + \gamma(P_3 - P_2) + 2(I^* - I^{ob}), \qquad -P_{3,t} - d_3\Delta P_3 = 0,$$

with Neumann conditions and $P(\cdot,T) = 0$, then the gradient of the reduced cost is $\big(\int_{Q_T} f_i(S^*,I^*)(P_2 - P_1) + \sigma\theta^*_i\big)_{i=1}^m$, and the first-order condition is the variational inequality

$$\sum_{i=1}^m(\theta_i - \theta^*_i)\Big(\int_{Q_T} f_i(S^*,I^*)(P_2 - P_1)\,dx\,dt + \sigma\theta^*_i\Big) \ge 0 \qquad \text{for all } \theta \in \mathcal U_{ad}.$$

## Expansion

Testing the linearized system with the adjoint state converts $\mathcal J'(\theta^*)\tilde\theta$ into the stated integral, and minimality over the convex set $\mathcal U_{ad}$ gives the variational inequality, which a projected-gradient scheme exploits numerically.

## Sources

- Mohamed Mehdaoui, Mouhcine Tilioua, "A Note on Quantifying the Contributions of Incidence Functions in Spatio-Temporal Epidemic Models", Acta Biotheoretica 74 (2026), 1, <https://doi.org/10.1007/s10441-025-09512-5>. Published version of arXiv:2509.09301, cited next; locators there refer to the arXiv version.
- Mohamed Mehdaoui, Mouhcine Tilioua, "A note on quantifying the contributions of incidence functions in spatio-temporal epidemic models", arXiv (2025). Theorem 3.2 (Section 3). <https://doi.org/10.48550/arXiv.2509.09301>
