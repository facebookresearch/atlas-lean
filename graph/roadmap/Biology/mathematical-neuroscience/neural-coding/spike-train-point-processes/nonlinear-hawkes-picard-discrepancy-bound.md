# Matrix bound for successive nonlinear Hawkes Picard intensities

**Lemma (Brémaud–Massoulié, Theorem 7, p. 1585, equation (35)).** Let $d\ge 1$ be an integer. For $1\le i,j\le d$, let $h_{ij}:(0,\infty)\to\mathbb{R}$ be an integrable signed kernel from component $j$ to component $i$, and let the transfer function $\phi_i:\mathbb{R}\to[0,\infty)$ be globally $\alpha_i$-Lipschitz, with $\alpha_i\ge 0$. For each integer $n\ge 0$, let $\lambda^{(n)}=(\lambda_1^{(n)},\ldots,\lambda_d^{(n)})$ be the vector of intensity processes at step $n$ of the common-Poisson Picard iteration started at zero. Define the $d\times d$ matrix $M=(M_{ij})_{1\le i,j\le d}$ and, for $n\ge 1$, the column vector $\Delta^{(n)}=(\Delta_1^{(n)},\ldots,\Delta_d^{(n)})^\top$ by

$$
M_{ij}=\alpha_i\int_0^\infty |h_{ij}(u)|\,du,\qquad
\Delta_i^{(n)}=\mathbb{E}\bigl[|\lambda_i^{(n)}(0)-\lambda_i^{(n-1)}(0)|\bigr].
$$

Then $\Delta^{(n+1)}\le M\Delta^{(n)}$ componentwise for every $n\ge 1$.

## Depends on

- [Common-Poisson Picard iteration for nonlinear Hawkes processes](nonlinear-hawkes-poisson-picard-iteration.md)

## Sources

- P. Brémaud and L. Massoulié, “Stability of nonlinear Hawkes processes,” *Annals of Probability* 24(3) (1996), 1563–1588, proof of Theorem 7, p. 1585, equation (35) and the preceding componentwise estimate. <https://doi.org/10.1214/aop/1065725193>
