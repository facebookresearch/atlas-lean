# Geometric Ergodicity of Underdamped Langevin Dynamics via Lyapunov Function

Underdamped Langevin dynamics with a smooth confining potential converges exponentially fast to its Gibbs measure in a weighted total-variation norm, even though the noise acts only on the momenta.

Let $d \ge 1$, $\gamma > 0$, $\beta > 0$, and let $V \in C^\infty(\mathbb{R}^d)$ satisfy $V \ge 0$ and the growth condition: there exist $a \in (0,1)$ and $b > 0$ such that for all $q \in \mathbb{R}^d$

$$
\frac{1}{2}\langle \nabla V(q), q \rangle \ge a V(q) + \frac{\gamma^2 a (2-a)}{8(1-a)} |q|^2 - b .
$$

Set $H(q,p) = \frac{1}{2}|p|^2 + V(q)$ and consider the stochastic differential equation on $\mathbb{R}^d \times \mathbb{R}^d$

$$
dq_t = p_t \, dt, \qquad dp_t = -\nabla V(q_t)\, dt - \gamma p_t \, dt + \sqrt{2\gamma/\beta}\, dW_t ,
$$

where $W$ is a standard $d$-dimensional Brownian motion. (A constant symmetric positive-definite mass matrix $M$ with noise $\sqrt{2\gamma/\beta}\,M^{1/2} dW_t$ reduces to this case by the linear change of variables $\tilde q = M^{1/2} q$, $\tilde p = M^{-1/2} p$, applied to the potential $\tilde V(\tilde q) = V(M^{-1/2}\tilde q)$.)

Let $\mu(dq\,dp) = Z^{-1} e^{-\beta H(q,p)}\, dq\, dp$, where $Z = \int e^{-\beta H} \, dq\, dp$ is finite under the growth condition, and let

$$
\mathcal{W}(q,p) = H(q,p) + \frac{\gamma}{2}\langle q, p \rangle + \frac{\gamma^2}{4}|q|^2 + 1 \ge 1 .
$$

Then the solution exists for all times for every initial condition, $\mu$ is its unique invariant probability measure, and there exist constants $C > 0$ and $\lambda > 0$ such that for every initial point $x = (q,p)$, every $t \ge 0$, and every measurable $g$ with $|g| \le \mathcal{W}$,

$$
\left| \mathbb{E}_x\, g(q_t,p_t) - \int g \, d\mu \right| \le C\, \mathcal{W}(x)\, e^{-\lambda t} .
$$

## Context

This is the basic exponential-mixing result for the Langevin thermostat used throughout molecular dynamics: it justifies canonical averages from long trajectories despite degenerate noise. The argument is the standard template (Lyapunov drift plus minorization) for proving geometric ergodicity of hypoelliptic diffusions and of their discretizations.

## Depends on

None.

## Proof depends on

None.

## Expansion

First verify the Lyapunov drift inequality $\mathcal{L}\mathcal{W} \le -c_1 \mathcal{W} + c_2$ for the generator $\mathcal{L}$, using the growth condition to absorb the cross terms produced by $\frac{\gamma}{2}\langle q,p\rangle$; this also gives non-explosion. Next prove that the transition kernel has a smooth positive density: Hormander's bracket condition holds because the bracket of $\partial_p$ with the drift produces $\partial_q$, and a control argument via the Stroock-Varadhan support theorem shows every open set is reachable. These give a minorization condition on the compact sublevel sets of $\mathcal{W}$. Harris's theorem for continuous-time Markov processes (or for the time-$h$ skeleton chain) then yields the weighted total-variation bound, and invariance of $\mu$ follows from the stationary Fokker-Planck equation. Prerequisites include strong solutions of SDEs with locally Lipschitz coefficients, Hormander's hypoellipticity theorem, the support theorem, and Harris's theorem with weighted norms.

## Sources

- [J. C. Mattingly, A. M. Stuart, D. J. Higham, Ergodicity for SDEs and approximations: locally Lipschitz vector fields and degenerate noise, Stoch. Process. Appl. 101 (2002) 185-232](https://doi.org/10.1016/S0304-4149%2802%2900150-3)
