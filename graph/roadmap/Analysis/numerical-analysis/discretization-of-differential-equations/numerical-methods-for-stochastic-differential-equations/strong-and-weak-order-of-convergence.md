# Strong and weak order of convergence

Let $T > 0$ and let $X$ be a real-valued strong solution on $[0, T]$ of an Itô stochastic differential equation $dX_t = a(t, X_t)\,dt + b(t, X_t)\,dB_t$ driven by a Brownian motion $B$ (for coefficients that do not depend on $t$, Lipschitz, and a deterministic initial value, see [Strong solutions of SDEs with Lipschitz coefficients](../../../../Probability/stochastic-calculus/sde-lipschitz-exists-unique.md)). For each $N \ge 1$ let $\Delta = T/N$, $t_k = k\Delta$, and let $\widehat X^{(N)}_{t_0}, \dots, \widehat X^{(N)}_{t_N}$ be an approximation of $X$ on this grid produced by a numerical scheme.

- The scheme has *strong order of convergence* $\gamma > 0$ at time $T$ if each $\widehat X^{(N)}$ is defined on the same probability space as $X$ and driven by the same Brownian motion $B$, and there are $C < \infty$ and $N_0$ with

    $$\mathbb{E}\,\bigl|\widehat X^{(N)}_T - X_T\bigr| \le C\, N^{-\gamma} \qquad (N \ge N_0).$$

- Given a class $\mathcal G$ of test functions $g : \mathbb{R} \to \mathbb{R}$, the scheme has *weak order of convergence* $\beta > 0$ at time $T$ with respect to $\mathcal G$ if for every $g \in \mathcal G$ there are $C < \infty$ and $N_0$ with

    $$\bigl|\mathbb{E}\, g(\widehat X^{(N)}_T) - \mathbb{E}\, g(X_T)\bigr| \le C\, N^{-\beta} \qquad (N \ge N_0).$$

The constants may depend on $T$, on the coefficients and on the initial law. For the weak bound we use the fixed-test-function convention of Larsson's §2 and Theorem 7: $C$ and $N_0$ may also depend on $g$, with no uniformity over the whole class required. Since $N^{-\gamma} = T^{-\gamma}\Delta^{\gamma}$, the bounds can equally be written in powers of $\Delta$. Strong order measures how close each simulated path is to the true path; weak order only compares laws, so the weak approximation need not be driven by the same Brownian motion, and its increments may even be non-Gaussian. Higham uses test functions satisfying smoothness and polynomial growth conditions; the choice of class is part of a weak-order statement.

For Euler–Maruyama, the hypotheses of [Strong error bound for the Euler–Maruyama scheme](euler-maruyama-strong-error-bound.md) give strong order $1/2$; weak order $1$ needs additional coefficient and test-function conditions, as described in [Higher-order and weak convergence of SDE schemes](higher-order-and-weak-convergence-of-sde-schemes.md). For Monte Carlo estimation of $\mathbb{E}\, f(X_T)$ with $f \in \mathcal G$, the weak order sets the bias. Strong convergence in mean square, $\mathbb{E}\,|\widehat X^{(N)}_T - X_T|^2 \le C N^{-2\gamma}$, controls differences between coupled fine and coarse terminal states and implies the $L^1$ bound above by Cauchy–Schwarz. For Lipschitz payoffs, it also controls the variance of the coupled fine–coarse payoff differences used in [multilevel Monte Carlo](multilevel-monte-carlo-complexity.md).

## Depends on

- [Strong solutions of SDEs with Lipschitz coefficients](../../../../Probability/stochastic-calculus/sde-lipschitz-exists-unique.md)

## Proof depends on

None.

## Sources

- D. J. Higham, An algorithmic introduction to numerical simulation of stochastic differential equations, *SIAM Review* 43 (2001), 525–546, author copy <https://www.maths.ed.ac.uk/~dhigham/Publications/P42.pdf>: §5 (Strong and weak convergence of the EM method), equation (5.1) (strong order) and equation (5.5) (weak order, with the remark on the admissible test functions).
- S. Larsson, *Numerical Methods for Stochastic ODEs*, Chalmers University of Technology, Halmstad course notes, revised February 10, 2009, <https://www.math.chalmers.se/~stig/underv/halmstad/NumericalLectureNotes.pdf>: §1.2, Theorem 5, the mean-square bound (25) and its $L^1$ consequence (26) by Cauchy–Schwarz; §2, the opening discussion of weak convergence and Theorem 7 with a fixed test function $g$.
- M. B. Giles, Multilevel Monte Carlo methods, *Acta Numerica* 24 (2015), 259–328, author copy <https://people.maths.ox.ac.uk/gilesm/files/acta15.pdf>: §5.1, the mean-square strong-error bound and its use to bound the multilevel correction variance for Lipschitz payoffs.
