# Drift criterion for boundedness in probability

This page asks when a continuous-time Markov chain with a regular rate matrix, such as the chain of a stochastic reaction network, stays in finite sets with high probability, and how a drift inequality controls the averages and the mass of its stationary distributions.

**Setting.** A stochastic reaction network, or any continuous-time Markov chain $X = (X_t)_{t\ge 0}$, on a countable state space $\mathcal{S}$ has a rate matrix $Q = (q(x,y))$ with $q(x,y) \ge 0$ for $x\ne y$ and $\sum_y q(x,y) = 0$. For $v : \mathcal{S}\to\mathbb{R}$ write $Qv(x) = \sum_y q(x,y)v(y)$. $Q$ is **regular** if the minimal chain does not explode: for every initial distribution, the limit of the jump times is infinite with probability one. In that case a distribution $\pi$ is stationary, $\pi P_t = \pi$ for all $t$, if and only if $\pi Q = 0$, the stationary chemical master equation (Miller, 1963). For a function $f$ write $\pi(f) = \sum_{x} f(x)\pi(x)$, and for a set $A$ write $\pi(A) = \sum_{x\in A}\pi(x)$. $\mathbf{1}_F$ is the indicator function of the set $F$: $\mathbf{1}_F(x) = 1$ if $x \in F$ and $0$ otherwise. In the drift inequality below, $d$ is a positive real number that does not depend on the state. The chain is **bounded in probability** if for each $0<\varepsilon<1$ and each initial state $x$ there is a finite set $F' \subseteq \mathcal{S}$ with $\liminf_{t\to\infty}\Pr_x(X_t\in F') \ge 1-\varepsilon$. A **closed communicating class** is a set of states in which every state can reach every other and which the chain cannot leave. A state is **transient** if it lies in no closed communicating class.

**Theorem.** Suppose $Q$ is regular and, for a finite set $F$, a constant $d > 0$ and functions $f \ge 1$, $v \ge 0$,

$$Qv(x) \le d\,\mathbf{1}_F(x) - f(x) \qquad \forall x \in \mathcal{S}.$$

Then the chain is bounded in probability, and every stationary distribution $\pi$ satisfies

$$1 \le \pi(f) \le d\,\pi(F) \le d, \qquad \pi(\mathcal{S}\setminus F) \le 1 - \frac{1}{d}.$$

Conversely, if $Q$ is regular and $\mathcal{S}$ consists of finitely many closed communicating classes with no transient states, then boundedness in probability implies that such $F, d, f, v$ exist.

## Remarks

**The source’s claims beyond the statement above.** If $\pi(w) \le c$ for a nonnegative function $w$ whose sublevel sets $\{x : w(x) < r\}$ are finite, for example from the theorem above with $f = w$, then the truncation $\mathcal{S}_r = \{w < r\}$ has tail mass $m_r = \sum_{x\notin\mathcal{S}_r}\pi(x) \le c/r$. This tail mass equals both the $\ell^1$ and the total-variation distance between $\pi$ and its restriction to $\mathcal{S}_r$, so it gives a computable bound on the truncation error, one of the two parts of the approximation error of finite-state-projection and truncation-and-augmentation schemes for the chemical master equation (Kuntz, Thomas, Stan and Barahona, Section 3.2; Section 3.3, (3.13)–(3.15)). In practice $\pi(w)$ is frequently a moment, as $w$ is often chosen to be a polynomial, and such bounds are obtained from a Foster–Lyapunov criterion such as the theorem above (Kuntz, Thomas, Stan and Barahona, Section 3.3).

## Sources

- J. Kuntz, P. Thomas, G.-B. Stan and M. Barahona, "Stationary distributions of continuous-time Markov chains: a review of theory and truncation-based approximations", arXiv:1909.05794 (2019), Section 2.5, Theorem 2.5 (Foster–Lyapunov criterion for boundedness in probability), and Sections 3.2–3.3 (truncation error), <https://doi.org/10.48550/arXiv.1909.05794>.
