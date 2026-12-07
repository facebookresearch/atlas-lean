# Foster–Lyapunov regularity criterion

This page gives a test, in terms of a single function on the state space, for when a continuous-time Markov chain, such as the chain of a stochastic reaction network, cannot explode in finite time.

**Setting.** A stochastic reaction network, or any continuous-time Markov chain, on a countable state space $\mathcal{S}$ has a rate matrix $Q = (q(x,y))$ with $q(x,y) \ge 0$ for $x\ne y$ and $\sum_y q(x,y) = 0$. For $v : \mathcal{S}\to\mathbb{R}$ write $Qv(x) = \sum_y q(x,y)v(y)$. A function $w$ is **norm-like** if every sublevel set $\{x : w(x) < r\}$ is finite. $Q$ is **regular** if the minimal chain does not explode: for every initial distribution, the explosion time $T_\infty = \lim_{n\to\infty} T_n$, where $T_n$ is the $n$-th jump time of the chain, is infinite with probability one. In the drift inequality below, $d_1$ and $d_2$ are real numbers that do not depend on the state: $d_1$ multiplies $v(x)$ and $d_2$ is an added constant.

**Theorem.** $Q$ is regular if and only if there are a norm-like $v$ and constants $d_1, d_2 \in \mathbb{R}$ with $Qv \le d_1 v + d_2$ on $\mathcal{S}$.

## Expansion

For reaction networks with mass-action kinetics, polynomial $v$ such as total molecule number often satisfy this inequality.

## Sources

- J. Kuntz, P. Thomas, G.-B. Stan and M. Barahona, "Stationary distributions of continuous-time Markov chains: a review of theory and truncation-based approximations", arXiv:1909.05794 (2019), Section 2, Theorem lyareg (Foster–Lyapunov criterion for regularity), <https://doi.org/10.48550/arXiv.1909.05794>.
