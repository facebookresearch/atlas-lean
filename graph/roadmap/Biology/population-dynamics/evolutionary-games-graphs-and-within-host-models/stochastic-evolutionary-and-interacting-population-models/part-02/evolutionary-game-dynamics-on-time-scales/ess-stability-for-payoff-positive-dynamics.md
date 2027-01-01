# ESS stability for payoff-positive dynamics

This page asks which smooth incentive dynamics with linear fitness keep an interior evolutionarily stable state asymptotically stable. The condition it uses links the sign of each type's growth rate to whether that type's payoff is above the mean payoff.

**Setting.** On the simplex $\Delta_n = \{x \in \mathbb R^n : x_i \ge 0,\ \sum_i x_i = 1\}$, an **incentive** $\varphi : \Delta_n \to \mathbb R^n$ defines the continuous-time incentive dynamic

$$\dot x_i = \varphi_i(x) - x_i\sum_{j=1}^n\varphi_j(x), \qquad i = 1,\dots,n.$$

The fitness is linear, $f(x) = Ax$, where $A$ is a real $n\times n$ payoff matrix, and $x\cdot f(x) = \sum_i x_if_i(x)$ is the mean payoff at $x$. An interior state $\hat x$ (every $\hat x_i > 0$) is an **evolutionarily stable state (ESS)** if $\hat x\cdot f(x) > x\cdot f(x)$ for all $x \ne \hat x$ in a neighbourhood of $\hat x$.

An incentive is **payoff positive** if $\varphi_i(x)/x_i - \sum_j\varphi_j(x) > 0 \iff f_i(x) > x\cdot f(x)$ for every $i$. The condition is written for the normalized incentive $\varphi_i - x_i\sum_j\varphi_j$, which defines the same dynamic, so that it applies to every incentive. The source first normalizes the incentive and then states the condition without the sum; the unnormalized condition $\varphi_i(x)/x_i > 0 \iff f_i(x) > x\cdot f(x)$ would admit dynamics the source's theorem does not cover.

The dynamic is **smooth** if $\varphi$ is continuously differentiable. It has a **nontrivial linearization** at $\hat x$ if the derivative (Jacobian) at $\hat x$ of the vector field $x \mapsto \bigl(\varphi_i(x) - x_i\sum_j\varphi_j(x)\bigr)_i$ is not zero. The state $\hat x$ is **asymptotically stable** if every trajectory that starts close enough to $\hat x$ stays close to $\hat x$ and converges to $\hat x$.

**Theorem.** Assume linear fitness, $f(x) = Ax$. Then an interior ESS is asymptotically stable for every smooth payoff-positive dynamic that has a nontrivial linearization at it.

## Sources

- Marc Harper, Dashiell E. A. Fryer, "Stability of Evolutionary Dynamics on Time Scales", arXiv (2012), arXiv:1210.5539. Section 2 (incentive dynamics); Section 4, Theorem 2 (credited there to Cressman). <https://doi.org/10.48550/arXiv.1210.5539>. Published version: "Lyapunov Functions for Time-Scale Dynamics on Riemannian Geometries of the Simplex", Dynamic Games and Applications 5(3) (2015), 318–333, <https://doi.org/10.1007/s13235-014-0124-0>; locators above refer to the arXiv version.
