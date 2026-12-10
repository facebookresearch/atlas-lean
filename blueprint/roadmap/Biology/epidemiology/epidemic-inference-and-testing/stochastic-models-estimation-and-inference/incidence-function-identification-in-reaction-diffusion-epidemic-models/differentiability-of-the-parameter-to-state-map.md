# Differentiability of the parameter-to-state map

This page concerns a diffusive SIR model whose incidence is a convex mixture of candidate incidence functions with weights $\theta$. It asks how the strong solution depends on the weight vector, and describes the first-order change of the state when the weights change.

**State system.** On a bounded smooth domain $\mathcal O \subset \mathbb R^N$ with $N \in \{1, 2, 3\}$, a time horizon $T > 0$ and $Q_T = \mathcal O\times(0,T)$, let

$$S_t - d_1\Delta S = -\sum_{i=1}^m \theta_i f_i(S,I), \qquad I_t - d_2\Delta I = \sum_{i=1}^m \theta_i f_i(S,I) - \gamma I, \qquad R_t - d_3\Delta R = \gamma I,$$

where the subscript $t$ is the time derivative and $\Delta$ is the Laplacian in the space variable $x$. The system has homogeneous Neumann boundary conditions, that is $\nabla S\cdot n = \nabla I\cdot n = \nabla R\cdot n = 0$ on $\partial\mathcal O\times(0,T)$ with $n$ the outward unit normal. It has non-negative initial data $(S_0,I_0,R_0) \in H^2(\mathcal O)^3$ satisfying the Neumann condition, diffusion rates $d_k > 0$ and recovery rate $\gamma > 0$. Here $H^k = H^k(\mathcal O)$ is the Sobolev space of order $k$. The candidate incidence functions $f_1,\dots,f_m : [0,\infty)^2 \to [0,\infty)$ are continuously differentiable with $f_i(0,I) = f_i(S,0) = 0$ for all $(S,I) \in [0,\infty)^2$, and $\partial_S f_i$, $\partial_I f_i$ are their partial derivatives in $S$ and in $I$. The weights range over the simplex

$$\mathcal U_{ad} = \Big\{\theta \in \mathbb R^m : \theta_i \ge 0,\ \sum_{i=1}^m \theta_i = 1\Big\}.$$

Each $\theta \in \mathcal U_{ad}$ yields a unique global strong solution $\mathcal F(\theta) = (S_\theta,I_\theta,R_\theta)$, bounded in $L^2(0,T;H^2) \cap L^\infty(0,T;H^1) \cap L^\infty(Q_T)$ uniformly in $\theta$. The parameter-to-state map is $\mathcal F : \mathcal U_{ad} \to L^2(Q_T)^3$, $\theta \mapsto \mathcal F(\theta)$. A direction is a vector $\tilde\theta \in \mathbb R^m$. In the linearized system below, $\partial_S f_i$ and $\partial_I f_i$ are evaluated at $(S_\theta,I_\theta)$.

**Theorem.** The parameter-to-state map $\mathcal F$ is Fréchet differentiable; its derivative in direction $\tilde\theta$ is the solution $(\bar S,\bar I,\bar R)$ of the linearized system

$$\bar S_t - d_1\Delta\bar S = -\sum_i\tilde\theta_i f_i(S_\theta,I_\theta) - \sum_i\theta_i\big(\partial_S f_i\,\bar S + \partial_I f_i\,\bar I\big), \qquad \bar I_t - d_2\Delta\bar I = -(\bar S_t - d_1\Delta\bar S) - \gamma\bar I,$$

with $\bar R_t - d_3\Delta\bar R = \gamma\bar I$, Neumann conditions and zero initial data.

## Expansion

Differentiability follows by writing the equation for $\mathcal F(\theta + \epsilon\tilde\theta) - \mathcal F(\theta)$, dividing by $\epsilon$ and passing to the limit with the uniform $L^\infty$ bounds controlling the Taylor remainders of $f_i$.

## Sources

- Mohamed Mehdaoui, Mouhcine Tilioua, "A Note on Quantifying the Contributions of Incidence Functions in Spatio-Temporal Epidemic Models", Acta Biotheoretica 74 (2026), 1, <https://doi.org/10.1007/s10441-025-09512-5>. Published version of arXiv:2509.09301, cited next; locators there refer to the arXiv version.
- Mohamed Mehdaoui, Mouhcine Tilioua, "A note on quantifying the contributions of incidence functions in spatio-temporal epidemic models", arXiv (2025). Theorem 2.1 (Section 2). <https://doi.org/10.48550/arXiv.2509.09301>
