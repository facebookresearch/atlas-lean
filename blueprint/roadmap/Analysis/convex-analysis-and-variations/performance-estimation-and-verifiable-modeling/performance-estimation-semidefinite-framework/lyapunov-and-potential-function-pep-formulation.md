# Potential-function and Lyapunov PEP formulation

A potential-function PEP tests whether a candidate quadratic-plus-objective Lyapunov function $V_k$ contracts at every iteration, $V_{k+1} \le \rho V_k$ (or $V_{k+1} \le V_k$), via a single-step SDP of fixed dimension independent of the iteration horizon $N$.

Let $\mathcal{M}$ be an iterative optimization algorithm with state vector $\xi_k \in H^p$ (such as $\xi_k = x_k$ for gradient descent or $\xi_k = (x_k, z_k)$ for accelerated methods) and equilibrium $\xi_\star$. Consider a parametrized **Lyapunov (potential) function** of the form

$$
V_k := a_k \bigl(f(x_k) - f(x_\star)\bigr) + \langle \xi_k - \xi_\star, (M_k \otimes I_H)(\xi_k - \xi_\star) \rangle,
$$

where $a_k \ge 0$ and $M_k \in \mathbb{S}^p_+$. Checking whether the one-step decrease inequality $V_{k+1} \le \rho_k V_k$ holds uniformly over all $f \in \mathcal{F}_{\mu, L}(H)$ and all states $\xi_k$ is equivalent to checking whether the one-step PEP value

$$
\sup_{f \in \mathcal{F}_{\mu, L}(H),\; \xi_k, \xi_\star} \bigl\{\, V_{k+1} - \rho_k V_k : \nabla f(x_\star) = 0 \,\bigr\}
$$

is at most $0$. Using the exact $\mathcal{F}_{\mu, L}$ interpolation conditions on the points evaluated in one step (such as $\{x_k, x_{k+1}, x_\star\}$) transforms this verification into a small fixed-size SDP whose dual feasibility certifies a telescoping convergence rate for all $N \ge 1$ simultaneously.

## Depends on

- [Drori–Teboulle semidefinite lifting of PEP](drori-teboulle-pep-sdp-lifting.md)
- [Dual PEP feasibility yields a finite sum-of-squares proof certificate](dual-pep-weak-duality-and-sos-proof-certificate.md)

## Proof depends on

- [Drori–Teboulle semidefinite lifting of PEP](drori-teboulle-pep-sdp-lifting.md)
- [Dual PEP feasibility yields a finite sum-of-squares proof certificate](dual-pep-weak-duality-and-sos-proof-certificate.md)
- [One step of the accelerated gradient method does not increase its Lyapunov function](../../accelerated-gradient-methods/accelerated-lyapunov-step.md)

## Sources

- A. Taylor and F. Bach, "Stochastic first-order methods: non-asymptotic and computer-aided analyses via potential functions," *Proceedings of the 32nd Conference on Learning Theory (COLT 2019)*, PMLR 99:2934–2992, 2019, Section 2, [PMLR v99](https://proceedings.mlr.press/v99/taylor19a.html).
- A. Taylor, B. Van Scoy, and L. Lessard, "Lyapunov functions for first-order methods: tight automated convergence guarantees," *Proceedings of the 35th International Conference on Machine Learning (ICML 2018)*, PMLR 80:4897–4906, 2018, Section 2, [PMLR v80](https://proceedings.mlr.press/v80/taylor18a.html).
