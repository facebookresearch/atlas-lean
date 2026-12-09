# Extreme first passage time under labor shortage

This page concerns the time at which the fastest of $N$ identical small-noise walkers first reaches a distant target. It treats the case where the walkers are too few to skip the long wait near the attractor, the labor-shortage regime $\epsilon\log N \le V(L)$, and asks how the fastest time and its path behave there.

**Setting.** $N$ independent walkers in $\mathbb{R}^d$ start at $0$ and follow

$$dX^j_t = f(X^j_t)\,dt + \sqrt{2\epsilon}\,dW^j_t, \qquad j = 1,\dots,N,$$

where $W^1,\dots,W^N$ are independent $d$-dimensional Brownian motions and $\epsilon > 0$ is the noise strength. The drift $f$ is Lipschitz, and $0$ is a globally attracting fixed point of $\dot x = f(x)$. For a target $L \in \mathbb{R}^d$ and a small ball $B_\delta(L) = \{z \in \mathbb{R}^d : \|z - L\| \le \delta\}$, let $\tau_j$ be the hitting time of $B_\delta(L)$ by walker $j$. The **extreme first passage time** is $\tau^N_{\mathrm{first}} = \min_j \tau_j$. Freidlin–Wentzell theory gives the action $I_t(y) = \frac{1}{4}\int_0^t \|\dot y - f(y)\|^2\,ds$ and the finite-time cost $V(z,t) = \inf\{I_t(y) : y(0) = 0,\ y(t) = z\}$, with the initial point fixed at $0$ and the terminal point $z$ free. The quasi-potential is $V(z) = \lim_{t\to\infty}V(z,t)$. The *single-walker optimal path* is the most likely path of one walker from $0$ to $L$, the path that attains the cost $V(L)$. The *single-walker mean* is $\mathbb{E}[\tau_1]$. Consider the distinguished limit $\epsilon \to 0^+$, $N \to \infty$ with $\Lambda = \epsilon\log N$ held fixed (limits taken with $\epsilon \to 0$ first, then $\delta \to 0$). A quantity *concentrates at* a value when the probability that it lies outside any fixed neighbourhood of that value tends to $0$ in this limit.

**Theorem.** *(Labor shortage, $\Lambda \le V(L)$, i.e. $N \le e^{V(L)/\epsilon}$.)* $\epsilon\log\tau^N_{\mathrm{first}}$ concentrates at $V(L) - \Lambda$ and

$$\lim_{\delta\to 0^+}\lim_{\epsilon\to 0^+}\epsilon\log\mathbb{E}[\tau^N_{\mathrm{first}}] = V(L) - \Lambda;$$

the fastest walker follows essentially the single-walker optimal path and the mean time is the single-walker mean divided by $N$.

## Expansion

Independence gives $\mathbb{P}(\tau^N_{\mathrm{first}} > t) = \mathbb{P}(\tau_1 > t)^N$. The probability that one walker reaches $B_\delta(L)$ by time $t$ is roughly $e^{-V(L,t)/\epsilon}$, and there are $N = e^{\Lambda/\epsilon}$ walkers. When $\Lambda < V(L)$, no finite time suffices, because even $V(L,\infty) = V(L) > \Lambda$. The walkers must wait for exponentially rare excursions, and the time scale is $e^{(V(L)-\Lambda)/\epsilon}$.

## Sources

- James MacLaurin and Jay M. Newby, "Extreme first passage times for populations of identical rare events", SIAM Journal on Applied Mathematics 85 (2025) 109–142, <https://doi.org/10.1137/23M1603054>; preprint arXiv:2309.01827 (2023), Section 4 (Regime 1, with Theorem 4.2 and the Regime 1 lemma), <https://doi.org/10.48550/arXiv.2309.01827>.
