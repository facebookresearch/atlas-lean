# Chafee-Infante theorem on the number and stability of equilibria of the cubic reaction-diffusion equation on an interval

For the cubic equation $u_t = u_{xx} + \alpha u - u^3$ on $[0, L]$ with Dirichlet data, the origin is the only steady state and is stable for $\alpha < (\pi/L)^2$, while for $(\pi k/L)^2 < \alpha \le (\pi(k+1)/L)^2$ there are exactly $2k + 1$ steady states, only two of them stable.

Let $L > 0$, $\alpha \in \mathbb{R}$, and consider $\partial_t u = \partial_x^2 u + \alpha u - u^3$ for $x \in [0, L]$, $t \ge 0$, with $u(t, 0) = u(t, L) = 0$ and $u(0) = u_0 \in H^1_0 = H^1_0([0, L], \mathbb{R})$, viewed as a dynamical system on the phase space $H^1_0$; stability of a steady state means Lyapunov stability in the $H^1_0$ norm. Let $\lambda_k' = (\pi k/L)^2$, $k \ge 1$, so that $-\lambda_k'$ are the eigenvalues of the Dirichlet Laplacian on $[0, L]$.

**Theorem (Chafee–Infante 1974).** Under the hypotheses above, if $\alpha < \lambda_1'$ the origin is the only steady state and it is asymptotically stable, and if $k \ge 1$ and

$$
\lambda_k' < \alpha \le \lambda_{k+1}' ,
$$

then the origin is unstable and there are exactly $2k + 1$ steady states, of which exactly two are asymptotically stable and the others unstable; the two stable ones are the steady states that bifurcate from the origin as $\alpha$ crosses $\lambda_1'$. A new pair of steady states bifurcates from the origin each time $\alpha$ crosses an eigenvalue $\lambda_j'$. This is the cubic case of the Chafee–Infante problem, in the form recorded in the cited account.

## Depends on

None.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)
- [Lyapunov's indirect method, instability](../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/exists-unstable-of-has-fderiv-at.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Cubic Dirichlet problem on an interval as a dynamical system on the phase space H^1_0
2. Steady-state boundary-value problem and the pitchfork bifurcations at the Dirichlet eigenvalues
3. Count of steady states between consecutive eigenvalues and their linearized stability in H^1_0

## Sources

- [N. Chafee and E. F. Infante, *A bifurcation problem for a nonlinear partial differential equation of parabolic type*, Applicable Anal. 4 (1974), 17-37](https://doi.org/10.1080/00036817408839081)
- [P. Bernuzzi and C. Kuehn, *Bifurcations and Early-Warning Signs for SPDEs with Spatial Heterogeneity*, J. Dynam. Differential Equations 37 (2025), 191-235, Section 1, Eq. (1) and the account of the Chafee-Infante result that follows it](https://doi.org/10.1007/s10884-023-10274-2)
