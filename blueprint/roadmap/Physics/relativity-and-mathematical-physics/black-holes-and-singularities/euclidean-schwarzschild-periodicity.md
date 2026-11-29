# Regularity of the Euclidean Schwarzschild metric fixes its period

**Theorem.** The metric $(1 - 2M/r)\, d\tau^2 + (1 - 2M/r)^{-1} dr^2$ on $r > 2M$, with $\tau$ periodic of period $\beta$, extends to a smooth metric on a surface obtained by adding one point at $r = 2M$ if and only if $\beta = 8\pi M$. In units $G = c = \hbar = k_B = 1$ the inverse period is Hawking's temperature $1/(8\pi M)$.

Setting. Let $M > 0$, $\beta > 0$, and let $h_\beta$ be the Riemannian metric above on the cylinder $C_\beta = (2M, \infty) \times (\mathbb{R}/\beta\mathbb{Z})$.

1. If $\beta = 8\pi M$, there is a smooth surface $D = C_\beta \cup \{o\}$, homeomorphic to a plane, on which $h_\beta$ extends to a smooth Riemannian metric.
2. If $\beta \neq 8\pi M$, no such smooth extension exists: in the completion the point $o$ is a conical singularity of total angle $2\pi\beta/(8\pi M)$.

The four-dimensional Euclidean Schwarzschild metric is $h_\beta$ plus $r^2 d\Omega^2$, and the same condition makes it smooth at $r = 2M$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Let $\rho(r) = \int_{2M}^{r} (1 - 2M/s)^{-1/2} ds$, the distance to $r = 2M$, and $F = (1 - 2M/r)^{1/2}$, so $h_\beta = d\rho^2 + F(\rho)^2 d\tau^2$. Near $r = 2M$, $\rho^2$ is a smooth function of $r$ with nonzero derivative, so $r$ and $F^2$ are smooth functions of $\rho^2$, and $F$ is an odd smooth function of $\rho$ with $F'(0) = M/(2M)^2 = 1/(4M)$. With the angle $\varphi = 2\pi\tau/\beta$, $h_\beta = d\rho^2 + (\beta F/2\pi)^2 d\varphi^2$, which is smooth at $\rho = 0$ exactly when $\beta F'(0)/(2\pi) = 1$, that is $\beta = 8\pi M$. The physical step, identifying the period of the Euclidean section with an inverse temperature through the thermal (KMS) property of the quantum state, is due to Gibbons and Hawking and agrees with Hawking's computation of black-hole radiation; it is not part of this theorem.

## Sources

- G. W. Gibbons and S. W. Hawking, "Action integrals and partition functions in quantum gravity", Physical Review D 15 (1977), 2752–2756. https://doi.org/10.1103/PhysRevD.15.2752
- S. W. Hawking, "Particle creation by black holes", Communications in Mathematical Physics 43 (1975), 199–220. https://doi.org/10.1007/BF02345020
