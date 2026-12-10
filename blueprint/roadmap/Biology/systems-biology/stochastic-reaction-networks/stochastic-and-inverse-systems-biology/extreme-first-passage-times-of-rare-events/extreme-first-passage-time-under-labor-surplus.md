# Extreme first passage time under labor surplus

This page concerns the time at which the fastest of $N$ identical small-noise walkers first reaches a distant target. It treats the case where the walkers are so numerous that $\epsilon\log N \to \infty$, and asks how fast the first walker arrives and which path it takes.

**Setting.** $N$ independent walkers in $\mathbb{R}^d$ start at $0$ and follow

$$dX^j_t = f(X^j_t)\,dt + \sqrt{2\epsilon}\,dW^j_t, \qquad j = 1,\dots,N,$$

where $W^1,\dots,W^N$ are independent $d$-dimensional Brownian motions and $\epsilon > 0$ is the noise strength. The drift $f$ is Lipschitz, and $0$ is a globally attracting fixed point of $\dot x = f(x)$. For a target $L \in \mathbb{R}^d$ with Euclidean norm $\|L\|$ and a small ball $B_\delta(L) = \{z \in \mathbb{R}^d : \|z - L\| \le \delta\}$, let $\tau_j$ be the hitting time of $B_\delta(L)$ by walker $j$. The **extreme first passage time** is $\tau^N_{\mathrm{first}} = \min_j \tau_j$. The *fastest path* is the trajectory $(X^q_t)_{0 \le t \le \tau^N_{\mathrm{first}}}$ of the walker $q$ with $\tau_q = \tau^N_{\mathrm{first}}$. Let $\epsilon \to 0^+$ with $N = N(\epsilon) \to \infty$ so fast that $\epsilon\log N \to \infty$ (limits taken with $\epsilon \to 0$ first, then $\delta \to 0$). An event holds *with overwhelming probability* when $\epsilon$ times the logarithm of the probability of its complement tends to $-\infty$.

**Theorem.** *(Labor surplus, $\epsilon\log N \to \infty$.)* With overwhelming probability $\epsilon\log N\cdot\tau^N_{\mathrm{first}} \to \|L\|^2/4$, $\epsilon\log N\cdot\mathbb{E}[\tau^N_{\mathrm{first}}] \to \|L\|^2/4$, and the fastest path converges to the straight line from $0$ to $L$ traversed at constant speed: the drift $f$ becomes irrelevant.

## Expansion

Independence gives $\mathbb{P}(\tau^N_{\mathrm{first}} > t) = \mathbb{P}(\tau_1 > t)^N$. As $t \to 0$, the Freidlin–Wentzell cost of reaching $L$ by time $t$ is dominated by $\|L\|^2/(4t)$ from the noise term, which gives the surplus regime.

## Sources

- James MacLaurin and Jay M. Newby, "Extreme first passage times for populations of identical rare events", SIAM Journal on Applied Mathematics 85 (2025) 109–142, <https://doi.org/10.1137/23M1603054>; preprint arXiv:2309.01827 (2023), Section 4 (Regime 3 and Theorem 4.9), <https://doi.org/10.48550/arXiv.2309.01827>.
