# Existence of optimal incidence weights

This page concerns the identification of the weights of a convex mixture of incidence functions in a diffusive SIR model from observed susceptible and infected densities. It asks whether the regularized least-squares fit over the simplex of weights has a solution.

**State system.** On a bounded smooth domain $\mathcal O \subset \mathbb R^N$ with $N \in \{1, 2, 3\}$, a time horizon $T > 0$ and $Q_T = \mathcal O\times(0,T)$, let

$$S_t - d_1\Delta S = -\sum_{i=1}^m \theta_i f_i(S,I), \qquad I_t - d_2\Delta I = \sum_{i=1}^m \theta_i f_i(S,I) - \gamma I, \qquad R_t - d_3\Delta R = \gamma I,$$

where the subscript $t$ is the time derivative and $\Delta$ is the Laplacian in the space variable $x$. The system has homogeneous Neumann boundary conditions, that is $\nabla S\cdot n = \nabla I\cdot n = \nabla R\cdot n = 0$ on $\partial\mathcal O\times(0,T)$ with $n$ the outward unit normal. It has non-negative initial data $(S_0,I_0,R_0) \in H^2(\mathcal O)^3$ satisfying the Neumann condition, diffusion rates $d_k > 0$ and recovery rate $\gamma > 0$. Here $H^k = H^k(\mathcal O)$ is the Sobolev space of order $k$. The candidate incidence functions $f_1,\dots,f_m : [0,\infty)^2 \to [0,\infty)$ are continuously differentiable with $f_i(0,I) = f_i(S,0) = 0$ for all $(S,I) \in [0,\infty)^2$. The weights range over the simplex

$$\mathcal U_{ad} = \Big\{\theta \in \mathbb R^m : \theta_i \ge 0,\ \sum_{i=1}^m \theta_i = 1\Big\}.$$

Each $\theta \in \mathcal U_{ad}$ yields a unique global strong solution $\mathcal F(\theta) = (S_\theta,I_\theta,R_\theta)$, bounded in $L^2(0,T;H^2) \cap L^\infty(0,T;H^1) \cap L^\infty(Q_T)$ uniformly in $\theta$.

**Identification problem.** Given observations $S^{ob}, I^{ob} \in L^2(Q_T)$ and $\sigma > 0$,

$$\min_{\theta\in\mathcal U_{ad}} \mathcal J(\theta) = \int_{Q_T}|S_\theta - S^{ob}|^2 + \int_{Q_T}|I_\theta - I^{ob}|^2 + \frac\sigma2\|\theta\|^2_{\mathbb R^m},$$

where $\|\theta\|_{\mathbb R^m}$ is the Euclidean norm of $\theta$.

**Theorem.** The problem has at least one global minimizer $\theta^* \in \mathcal U_{ad}$.

## Expansion

Uniform a priori bounds make $\mathcal F$ continuous from the compact set $\mathcal U_{ad}$ into $L^2(Q_T)^3$, so $\mathcal J$ attains its minimum.

## Sources

- Mohamed Mehdaoui, Mouhcine Tilioua, "A Note on Quantifying the Contributions of Incidence Functions in Spatio-Temporal Epidemic Models", Acta Biotheoretica 74 (2026), 1, <https://doi.org/10.1007/s10441-025-09512-5>. Published version of arXiv:2509.09301, cited next; locators there refer to the arXiv version.
- Mohamed Mehdaoui, Mouhcine Tilioua, "A note on quantifying the contributions of incidence functions in spatio-temporal epidemic models", arXiv (2025). Theorem 3.1 (Section 3). <https://doi.org/10.48550/arXiv.2509.09301>
