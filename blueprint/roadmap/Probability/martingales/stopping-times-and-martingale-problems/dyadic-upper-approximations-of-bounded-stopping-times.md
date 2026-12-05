# Dyadic upper approximations of bounded stopping times

Let $(\mathcal F_t)_{t\ge0}$ be a filtration on a measurable space, and let $\theta$ be a stopping time with $0\le\theta\le T$ for a finite constant $T\ge0$. For each integer $k\ge0$, put

$$\theta_k=2^{-k}\lceil 2^k\theta\rceil.$$

Each $\theta_k$ is a finite-valued stopping time, with values on the level-$k$ dyadic grid in $[0,T+1]$. Pointwise, $\theta_k\downarrow\theta$, and $0\le\theta_k-\theta<2^{-k}$. Rounding preserves order: if $\sigma\le\tau$ are bounded stopping times, then $\sigma_k\le\tau_k$ at each level. No right-continuity or completeness of the filtration is needed.

## Depends on

- [Filtrations and stopping times](filtrations-and-stopping-times.md)

## Proof

For $t\ge0$, since the ceiling takes integer values,

$$\{\theta_k\le t\}=\{\theta\le 2^{-k}\lfloor 2^kt\rfloor\}\in\mathcal F_{2^{-k}\lfloor 2^kt\rfloor}\subseteq\mathcal F_t.$$

The grid points that can occur have indices between $0$ and $\lceil 2^kT\rceil$, and the ceiling bound gives $\theta_k<\theta+2^{-k}\le T+1$. The value $\theta_k$ is the smallest point of its grid at or above $\theta$. The grids are nested, so the values decrease to $\theta$ by the error bound. Monotonicity of the ceiling proves order preservation.

## Sources

- P. J. C. Spreij, [*Stochastic integration*](https://staff.fnwi.uva.nl/p.j.c.spreij/onderwijs/master/si.pdf), May 17, 2024, Definition 1.8 and the proof of Theorem 2.8 (dyadic approximation from above). The proof there rounds strictly above a grid point; the ceiling convention here keeps a value that is already on the grid.
