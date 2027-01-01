# Foster–Lyapunov exponential ergodicity criterion

This page asks what a geometric drift inequality for one function on the state space says about a continuous-time Markov chain, such as the chain of a stochastic reaction network: whether it can explode, whether it is stable, and how fast its law settles down.

**Setting.** A stochastic reaction network, or any continuous-time Markov chain $X = (X_t)_{t\ge 0}$, on a countable state space $\mathcal{S}$ has a rate matrix $Q = (q(x,y))$ with $q(x,y) \ge 0$ for $x\ne y$ and $\sum_y q(x,y) = 0$. For $v : \mathcal{S}\to\mathbb{R}$ write $Qv(x) = \sum_y q(x,y)v(y)$. A function $w$ is **norm-like** if every sublevel set $\{x : w(x) < r\}$ is finite. $Q$ is **regular** if the minimal chain does not explode: for every initial distribution, the limit of the jump times is infinite with probability one. The chain is **bounded in probability** if for each $0<\varepsilon<1$ and each initial state $x$ there is a finite set $F \subseteq \mathcal{S}$ with $\liminf_{t\to\infty}\Pr_x(X_t\in F) \ge 1-\varepsilon$. In the drift inequality below, $d_1$ is a positive real number and $d_2$ a real number, neither depending on the state: $-d_1$ multiplies $v(x)$ and $d_2$ is an added constant. For an initial law $\lambda$ write $\lambda(v) = \sum_x v(x)\lambda(x)$. The **time-varying law** is $p_t(x) = \Pr_\lambda(X_t = x)$. Its **stationary limit** is $\pi = \sum_i \Pr_\lambda(H_i)\,\pi^i$, where $H_i$ is the event that the chain enters the closed communicating class $\mathcal{C}_i$ and $\pi^i$ is the ergodic distribution of $\mathcal{C}_i$, the stationary distribution with support in $\mathcal{C}_i$.

**Theorem.** If $Qv \le -d_1 v + d_2$ for some $d_1 > 0$, $d_2\in\mathbb{R}$ and norm-like $v \ge 1$, then $Q$ is regular, the chain is bounded in probability, and for every initial law $\lambda$ with $\lambda(v) < \infty$ the time-varying law converges exponentially fast to its stationary limit.

## Remarks

**The source’s claims beyond the statement above.** The review gives this criterion without irreducibility assumptions and shows the stationary distributions are exactly the convex combinations of the ergodic distributions of the positive recurrent closed classes (Kuntz, Thomas, Stan and Barahona, Section 2.2, Theorem 2.2(ii); Introduction).

## Sources

- J. Kuntz, P. Thomas, G.-B. Stan and M. Barahona, "Stationary distributions of continuous-time Markov chains: a review of theory and truncation-based approximations", arXiv:1909.05794 (2019), Section 2.2, Theorem 2.2(ii), Section 2.5, Theorem 2.6 (Foster–Lyapunov criterion for exponential ergodicity), <https://doi.org/10.48550/arXiv.1909.05794>.
