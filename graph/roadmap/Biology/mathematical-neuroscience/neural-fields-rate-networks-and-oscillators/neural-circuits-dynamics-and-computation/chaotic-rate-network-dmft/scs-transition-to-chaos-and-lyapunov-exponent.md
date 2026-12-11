# Transition to chaos and maximal Lyapunov exponent in random rate networks

Above the unit-gain threshold $g > 1$, the decaying dynamical mean-field solution of the Sompolinsky–Crisanti–Sommers network is chaotic with a strictly positive maximal Lyapunov exponent determined by a one-dimensional Schrödinger ground-state eigenvalue.

**Theorem.** For the stationary decaying DMFT solution $\Delta(\tau)$ of the Sompolinsky–Crisanti–Sommers network with $\phi(x) = \tanh(x)$ and $g > 1$, define the linearized two-replica perturbation kernel $W(\tau) = 1 - g^2\, C_{\phi'}(\Delta(\tau); \Delta_0^*(g))$, where $C_{\phi'}(\Delta; \Delta_0) = \mathbb{E}[\phi'(X_1)\phi'(X_2)]$. Consider the self-adjoint one-dimensional Schrödinger operator on $L^2(\mathbb{R})$:

$$
\mathcal{H} = -\frac{d^2}{d\tau^2} + W(\tau).
$$

1. The time derivative $\dot{\Delta}(\tau)$ is an odd $L^2$ eigenfunction of $\mathcal{H}$ with eigenvalue $0$ (having a single node at $\tau = 0$); by Sturm–Liouville oscillation theory, the ground-state eigenvalue $E_0 = \inf\sigma(\mathcal{H})$ is strictly negative ($E_0 < 0$).
2. Consequently, the maximal Lyapunov exponent of the mean-field chaotic attractor is strictly positive:

    $$
    \lambda_{\max}(g) = -1 + \sqrt{1 - E_0} > 0,
    $$

    and vanishes quadratically near onset as $\lambda_{\max}(g) \sim c\,(g - 1)^2$ ($c > 0$) as $g \downarrow 1$.

## Depends on

- [Newtonian potential ODE and unique decaying autocorrelation of SCS DMFT](scs-autocorrelation-newton-potential-equation.md)

## Proof depends on

- [Newtonian potential ODE and unique decaying autocorrelation of SCS DMFT](scs-autocorrelation-newton-potential-equation.md)

## Expansion

1. Derive the two-replica DMFT equation for the squared separation $d(t_1, t_2) = N^{-1}\sum_i (x_i^{(1)}(t_1) - x_i^{(2)}(t_2))^2$ between two trajectories driven by the same realization of $J$.
2. Linearize for infinitesimal separation to obtain the PDE $(\partial_T + 2\partial_\tau + \dots)$ separating into the Schrödinger eigenvalue problem $\mathcal{H}\psi_n = E_n\psi_n$ in the lag variable $\tau$.
3. Differentiate $\ddot{\Delta} = \Delta - g^2 C(\Delta; \Delta_0)$ using Price's identity $\partial_\Delta C = C_{\phi'}$ to prove $\mathcal{H}\dot{\Delta} = 0$, deduce $E_0 < 0$ via Sturm–Liouville nodal counting, and evaluate the near-threshold $g \downarrow 1$ Pöschl–Teller asymptotics.
4. Relate the path-integral DMFT closure to rigorous finite-horizon large-deviations proofs for noisy asymmetric Langevin spin-glass dynamics (Ben Arous–Guionnet 1995) and separate the open problem of exchanging $N \to \infty$ and $t \to \infty$ in the deterministic $\tanh$ network.

## Sources

- H. Sompolinsky, A. Crisanti, and H. J. Sommers, "Chaos in random neural networks," *Physical Review Letters* 61(3) (1988), 259–262, Eqs. (10)–(12). <https://doi.org/10.1103/PhysRevLett.61.259>
- A. Crisanti and H. Sompolinsky, "Path integral approach to random neural networks," *Physical Review E* 98(6) (2018), 062120. <https://doi.org/10.1103/PhysRevE.98.062120>
- G. Ben Arous and A. Guionnet, "Large deviations for Langevin spin glass dynamics," *Probability Theory and Related Fields* 102(4) (1995), 455–509. <https://doi.org/10.1007/BF01198846>
