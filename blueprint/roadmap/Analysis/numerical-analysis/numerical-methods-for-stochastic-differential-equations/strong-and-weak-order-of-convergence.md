# Strong and weak order of convergence

Let $X$ be a real-valued strong solution on $[0, T]$ of an Itô stochastic differential equation $dX_t = a(t, X_t)\,dt + b(t, X_t)\,dB_t$ driven by a Brownian motion $B$ (for coefficients that do not depend on $t$, Lipschitz, and a deterministic initial value, see [Strong solutions of SDEs with Lipschitz coefficients](../../../Probability/stochastic-calculus/sde-lipschitz-exists-unique.md)). For each $N \ge 1$ let $\Delta = T/N$, $t_k = k\Delta$, and let $\widehat X^{(N)}_{t_0}, \dots, \widehat X^{(N)}_{t_N}$ be an approximation of $X$ on this grid produced by a numerical scheme.

- The scheme has *strong order of convergence* $\gamma > 0$ at time $T$ if each $\widehat X^{(N)}$ is defined on the same probability space as $X$ and driven by the same Brownian motion $B$, and there are $C < \infty$ and $N_0$ with

    $$\mathbb{E}\,\bigl|\widehat X^{(N)}_T - X_T\bigr| \le C\, N^{-\gamma} \qquad (N \ge N_0).$$

- Given a class $\mathcal G$ of test functions $g : \mathbb{R} \to \mathbb{R}$, the scheme has *weak order of convergence* $\beta > 0$ at time $T$ with respect to $\mathcal G$ if for every $g \in \mathcal G$ there are $C < \infty$ and $N_0$ with

    $$\bigl|\mathbb{E}\, g(\widehat X^{(N)}_T) - \mathbb{E}\, g(X_T)\bigr| \le C\, N^{-\beta} \qquad (N \ge N_0).$$

The constants may depend on $T$, on the coefficients, on the initial law and, for the weak order, on $g$. Since $N^{-\gamma} = T^{-\gamma}\Delta^{\gamma}$, the bounds can equally be written in powers of $\Delta$. Strong order measures how close each simulated path is to the true path; weak order only compares laws, so the weak approximation need not be driven by the same Brownian motion, and its increments may even be non-Gaussian. Sources take $\mathcal G$ to be the polynomials (Owen) or functions satisfying smoothness and polynomial growth conditions (Higham); the choice is part of a weak-order statement.

For the Euler–Maruyama scheme the strong order is $1/2$ ([Strong convergence of the Euler–Maruyama scheme](euler-maruyama-strong-convergence.md)), and the weak order is $1$ under stronger smoothness assumptions. For Monte Carlo estimation of $\mathbb{E}\, f(X_T)$ the weak order sets the bias. The variance of differences between coupled fine and coarse paths in [multilevel Monte Carlo](multilevel-monte-carlo-complexity.md) is controlled by strong convergence in mean square, $\mathbb{E}\,|\widehat X^{(N)}_T - X_T|^2 \le C N^{-2\gamma}$, which implies the $L^1$ bound above by Jensen's inequality but does not follow from it.

## Depends on

- [Strong solutions of SDEs with Lipschitz coefficients](../../../Probability/stochastic-calculus/sde-lipschitz-exists-unique.md)

## Sources

- D. J. Higham, An algorithmic introduction to numerical simulation of stochastic differential equations, *SIAM Review* 43 (2001), 525–546, author copy <https://www.maths.ed.ac.uk/~dhigham/Publications/P42.pdf>: §5 (Strong and weak convergence of the EM method), equation (5.1) (strong order) and equation (5.5) (weak order, with the remark on the admissible test functions).
- A. B. Owen, *Monte Carlo theory, methods and examples*, Chapter 6, <https://artowen.su.domains/mc/Ch-processes.pdf>: §6.5, the definitions of strong order $\gamma$ and weak order $\beta$ at time $T$ (polynomial test functions) following Theorem 6.1.
