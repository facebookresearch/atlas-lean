# Roberts-Rosenthal theorem: ergodicity of adaptive MCMC

An adaptive MCMC algorithm whose kernels each preserve the target converges in total variation if adaptation diminishes and the convergence times of the kernels used stay bounded in probability.

**Theorem (Roberts–Rosenthal).** Let $\{P_\gamma\}_{\gamma\in\mathcal{Y}}$ be Markov kernels on $\mathcal{X}$, each with stationary law $\pi$, and let $(X_n,\Gamma_n)$ be an adaptive process with $X_{n+1}\sim P_{\Gamma_n}(X_n,\cdot)$ given the past, $\Gamma_{n+1}$ depending on the past. For $\varepsilon>0$ let $M_\varepsilon(x,\gamma)=\inf\{n\ge1:\|P_\gamma^n(x,\cdot)-\pi\|_{TV}\le\varepsilon\}$. Suppose

$$
\sup_{x\in\mathcal{X}}\bigl\|P_{\Gamma_{n+1}}(x,\cdot)-P_{\Gamma_n}(x,\cdot)\bigr\|_{TV}\to0\quad\text{in probability}\qquad\text{(diminishing adaptation)}
$$

and that $\{M_\varepsilon(X_n,\Gamma_n)\}_{n\ge0}$ is bounded in probability for every $\varepsilon>0$ (containment). Then $\lim_{n\to\infty}\|\mathcal{L}(X_n)-\pi\|_{TV}=0$, and $n^{-1}\sum_{k\le n}g(X_k)\to\pi(g)$ in probability for every bounded measurable $g$.

Containment holds, for instance, when all $P_\gamma$ satisfy a common minorization on the whole space, or a simultaneous geometric drift condition with common small set and constants together with uniform aperiodicity. Drift and a small set alone do not suffice: the deterministic flip of two states satisfies both, but its laws do not converge.

## Expansion

Introduce adaptive processes and the two conditions. Couple the adaptive chain from time $n-N$ with a chain that freezes the kernel $P_{\Gamma_{n-N}}$, and show that diminishing adaptation keeps the two within small total variation over $N$ steps. Choose $N$ from containment so the frozen chain is within $\varepsilon$ of $\pi$, and combine. Derive the weak law of large numbers by a similar coupling on blocks.

## Depends on

- [Harris recurrence on a general state space](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/harris-recurrence-general-state-space.md)

## Proof depends on

- [Harris recurrence on a general state space](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/harris-recurrence-general-state-space.md)
- [Small sets and minorization conditions](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/small-sets-and-minorization-condition.md)

## Sources

- G. O. Roberts and J. S. Rosenthal, *Coupling and ergodicity of adaptive Markov chain Monte Carlo algorithms*, Journal of Applied Probability 44(2) (2007), 458–475, <https://doi.org/10.1239/jap/1183667414>.
