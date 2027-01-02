# A partially locked Kuramoto measure from a positive fixed point

Let $g$ be an even, continuous probability density on $\mathbb R$ and $K>0$. Fix a real $r_s\in(0,1)$ solving the mean-field self-consistency equation $r_s=\Phi_K(r_s)$, and put $b=Kr_s$. Define $f_s(d\theta,d\omega)=\rho_s(d\theta\mid\omega)g(\omega)\,d\omega$ by

$$
\rho_s(d\theta\mid\omega)=
\begin{cases}
\delta_{\arcsin(\omega/b)}(d\theta),& |\omega|\le b,\\[4pt]
\displaystyle\frac{\sqrt{\omega^2-b^2}}{2\pi|\omega-b\sin\theta|}\,d\theta,& |\omega|> b.
\end{cases}
$$

Here $\arcsin$ takes values in $[-\pi/2,\pi/2]$ modulo $2\pi$. Then $f_s$ is a stationary probability measure for the continuum flow with complex order parameter $r_s$. This selects the branch with all the locked mass on the principal phase, rather than splitting it between two equilibria. Rotating the phase by $-\Theta$ gives a stationary measure $R_\Theta f_s$ with order parameter $e^{-i\Theta}r_s$.

## Depends on

- [Continuum Kuramoto flow and order parameter](continuum-kuramoto-flow.md)
- [Mean-field Kuramoto self-consistency equation](../../../Dynamics/smooth-dynamics/synchronization-and-collective-motion/mean-field-kuramoto-self-consistency-equation.md)

## Proof depends on

None.

## Sources

- H. Dietert, B. Fernandez and D. Gérard-Varet, [Landau damping to partially locked states in the Kuramoto model](https://arxiv.org/abs/1606.04470v1), *Communications on Pure and Applied Mathematics* 71 (2018), §1.2, (1)–(2) and the self-consistency conditions on pp. 3–4 of the preprint, with $\alpha=1$.
