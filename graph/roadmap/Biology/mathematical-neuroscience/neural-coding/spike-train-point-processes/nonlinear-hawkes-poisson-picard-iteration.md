# Common-Poisson Picard iteration for nonlinear Hawkes processes

**Definition (Brémaud–Massoulié, Theorem 7, p. 1585, equations (33)–(34)).** Let $d\ge 1$ be an integer. For $1\le i,j\le d$, let $h_{ij}:(0,\infty)\to\mathbb{R}$ be an integrable signed kernel from component $j$ to component $i$. Let $\phi_i:\mathbb{R}\to[0,\infty)$ be a globally Lipschitz transfer function. Take independent Poisson random measures $\Pi_i$ on $\mathbb{R}\times[0,\infty)$ with intensity $dt\,dz$. Start with $\lambda_i^{(0)}(t)=0$. For each integer $n\ge 0$ and Borel set $B\subseteq\mathbb{R}$, define

$$
N_i^{(n)}(B)=\int_{B\times[0,\infty)}\mathbf{1}_{\{z\le\lambda_i^{(n)}(t)\}}\,\Pi_i(dt,dz),
$$

and update the intensity using only points strictly before $t$:

$$
\lambda_i^{(n+1)}(t)=\phi_i\!\left(\sum_{j=1}^{d}\int_{(-\infty,t)}h_{ij}(t-s)\,N_j^{(n)}(ds)\right).
$$

Each component uses the same Poisson random measure at every iteration.

## Depends on

- [Conditional intensity function and spike-train point-process log-likelihood](conditional-intensity-and-spike-train-likelihood.md)

## Sources

- P. Brémaud and L. Massoulié, “Stability of nonlinear Hawkes processes,” *Annals of Probability* 24(3) (1996), 1563–1588, proof of Theorem 7, p. 1585, equations (33)–(34) and the initialization immediately following them. <https://doi.org/10.1214/aop/1065725193>
