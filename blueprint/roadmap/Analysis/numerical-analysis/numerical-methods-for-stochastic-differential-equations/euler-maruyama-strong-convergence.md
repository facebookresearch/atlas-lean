# Strong convergence of the Euler–Maruyama scheme

This node is still to be broken down. It covers the strong rate $1/2$ of the Euler–Maruyama scheme.

Consider a real stochastic differential equation on $[0, T]$,

$$dX_t = a(t, X_t)\,dt + b(t, X_t)\,dB_t,$$

with $B$ a standard Brownian motion. It satisfies the *standard conditions* if each of $c = a$ and $c = b$ satisfies, for some $K < \infty$ and all $t \in [0, T]$ and $x, x' \in \mathbb{R}$, the Lipschitz condition $|c(t, x) - c(t, x')| \le K |x - x'|$ and the linear growth bound $c(t, x)^2 \le K(1 + x^2)$. The standard conditions ensure a unique strong solution, as the source notes; for coefficients that do not depend on $t$ and a deterministic initial value this is [Strong solutions of SDEs with Lipschitz coefficients](../../../Probability/stochastic-calculus/sde-lipschitz-exists-unique.md), and the theorem below presupposes such a solution for its initial law.

For $N \ge 1$, $\Delta = T/N$ and $t_k = k\Delta$, the *Euler–Maruyama scheme* is

$$\widehat X_{t_{k+1}} = \widehat X_{t_k} + a(t_k, \widehat X_{t_k})\,\Delta + b(t_k, \widehat X_{t_k})\,(B_{t_{k+1}} - B_{t_k}), \qquad k = 0, \dots, N-1,$$

driven by the increments of the same Brownian motion as $X$.

**Theorem.** Let $X$ be a strong solution of the equation on $[0, T]$ driven by $B$. Assume the standard conditions and, unless $a$ and $b$ do not depend on $t$, also

$$|a(t, x) - a(t', x)| + |b(t, x) - b(t', x)| \le K (1 + |x|)\, |t - t'|^{1/2} \qquad (t, t' \in [0, T],\ x \in \mathbb{R}).$$

Assume $\mathbb{E}\, X_0^2 < \infty$ and $\bigl(\mathbb{E}\,|X_0 - \widehat X_0|^2\bigr)^{1/2} \le K' \Delta^{1/2}$ for some $K' < \infty$. Then there is $C < \infty$, independent of $\Delta$, with

$$\mathbb{E}\, \bigl|\widehat X_T - X_T\bigr| \le C\, \Delta^{1/2}.$$

So the Euler–Maruyama scheme has [strong order of convergence](strong-and-weak-order-of-convergence.md) $1/2$, half the order of the deterministic [Euler method](../euler-method/README.md): the Brownian increment over a step is of size $\Delta^{1/2}$, and the scheme freezes the diffusion coefficient over the step. By Markov's inequality, $\mathbb{P}(|\widehat X_T - X_T| > \epsilon) \le C \Delta^{1/2}/\epsilon$.

## Expansion

A good expansion has pages for: the scheme as a definition, with its continuous-time interpolation; uniform second-moment bounds for $X$ and $\widehat X$ from the linear growth bound; the one-step mean-square error of the drift and diffusion terms, from the Lipschitz and time-regularity conditions and the Itô isometry; and the mean-square bound $\sup_k \mathbb{E}\,|\widehat X_{t_k} - X_{t_k}|^2 \le C \Delta$ by a discrete Gronwall argument, which gives the stated $L^1$ bound by Jensen's inequality. The source proves the theorem by citing Kloeden and Platen, *Numerical Solution of Stochastic Differential Equations* (Springer, 1999), Theorem 10.2.2; an expansion needs that book or another proof source opened for its locators.

## Depends on

- [Strong solutions of SDEs with Lipschitz coefficients](../../../Probability/stochastic-calculus/sde-lipschitz-exists-unique.md)
- [Strong and weak order of convergence](strong-and-weak-order-of-convergence.md)

## Proof depends on

- [Itô isometry for progressive integrands](../../../Probability/stochastic-calculus/it-integral/lintegral-ito-integral-sq-of-is-progress.md), for the mean-square size of the stochastic-integral part of the one-step error.
- [Discrete Gronwall error propagation for perturbed iterations](../../control-theory/discrete-time-systems-and-safety/discrete-gronwall-error-propagation-for-perturbed-iterations.md)

## Sources

- A. B. Owen, *Monte Carlo theory, methods and examples*, Chapter 6, <https://artowen.su.domains/mc/Ch-processes.pdf>: §6.5, the standard conditions (6.19)–(6.20), the Euler–Maruyama scheme (6.21), Theorem 6.1 (strong rate $\Delta^{1/2}$, with its additional time-regularity condition and initial-error condition) and the remark deducing a probability bound by Markov's inequality.
- D. J. Higham, An algorithmic introduction to numerical simulation of stochastic differential equations, *SIAM Review* 43 (2001), 525–546, author copy <https://www.maths.ed.ac.uk/~dhigham/Publications/P42.pdf>: §4 (the Euler–Maruyama method) and §5 (strong order $1/2$, equation (5.1), with numerical confirmation).
