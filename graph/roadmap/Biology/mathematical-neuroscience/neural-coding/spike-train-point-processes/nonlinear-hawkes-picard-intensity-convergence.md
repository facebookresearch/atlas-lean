# Convergence of nonlinear Hawkes Picard intensities

**Lemma (Brémaud–Massoulié, Theorem 7, pp. 1585–1586, immediately after equation (35)).** Let $d\ge 1$ be an integer. For $1\le i,j\le d$, let $h_{ij}:(0,\infty)\to\mathbb{R}$ be an integrable signed kernel from component $j$ to component $i$, and let the transfer function $\phi_i:\mathbb{R}\to[0,\infty)$ be globally $\alpha_i$-Lipschitz, with $\alpha_i\ge 0$. Start the common-Poisson Picard iteration at zero and write $\lambda_i^{(n)}(t)$ for the intensity in component $i$ at time $t\in\mathbb{R}$ and step $n\ge 0$. Let $M=(M_{ij})_{1\le i,j\le d}$ be the $d\times d$ matrix with entries $M_{ij}=\alpha_i\int_0^\infty |h_{ij}(u)|\,du$. If the spectral radius of $M$ is less than one, then for every fixed $t\in\mathbb{R}$ and each component $i$, the sequence $\lambda_i^{(n)}(t)$ converges almost surely and in $L^1$ to a finite random variable $\lambda_i(t)$.

## Depends on

- [Common-Poisson Picard iteration for nonlinear Hawkes processes](nonlinear-hawkes-poisson-picard-iteration.md)

## Proof depends on

- [Matrix bound for successive nonlinear Hawkes Picard intensities](nonlinear-hawkes-picard-discrepancy-bound.md)

## Sources

- P. Brémaud and L. Massoulié, “Stability of nonlinear Hawkes processes,” *Annals of Probability* 24(3) (1996), 1563–1588, proof of Theorem 7, pp. 1585–1586, convergence conclusion following equation (35). <https://doi.org/10.1214/aop/1065725193>
