# Extreme first passage time under balanced labor

This page concerns the time at which the fastest of $N$ identical small-noise walkers first reaches a distant target. It treats the intermediate case $V(L) < \epsilon\log N < \infty$, where the walkers are numerous enough to skip the long wait near the attractor, and asks what mean time and path the fastest walker then has.

**Setting.** $N$ independent walkers in $\mathbb{R}^d$ start at $0$ and follow

$$dX^j_t = f(X^j_t)\,dt + \sqrt{2\epsilon}\,dW^j_t, \qquad j = 1,\dots,N,$$

where $W^1,\dots,W^N$ are independent $d$-dimensional Brownian motions and $\epsilon > 0$ is the noise strength. The drift $f$ is Lipschitz, and $0$ is a globally attracting fixed point of $\dot x = f(x)$. For a target $L \in \mathbb{R}^d$ and a small ball $B_\delta(L) = \{z \in \mathbb{R}^d : \|z - L\| \le \delta\}$, let $\tau_j$ be the hitting time of $B_\delta(L)$ by walker $j$. The **extreme first passage time** is $\tau^N_{\mathrm{first}} = \min_j \tau_j$. Freidlin–Wentzell theory gives the action $I_t(y) = \frac{1}{4}\int_0^t \|\dot y - f(y)\|^2\,ds$ and the finite-time cost $V(z,t) = \inf\{I_t(y) : y(0) = 0,\ y(t) = z\}$, with the initial point fixed at $0$ and the terminal point $z$ free. It solves the Hamilton–Jacobi equation

$$
\partial_t V(x,t) + f(x)\cdot\nabla_x V(x,t) + \|\nabla_x V(x,t)\|^2 = 0 ,
$$

and $t\mapsto V(z,t)$ is nonincreasing, since a path can first wait at the attracting point $0$ at no cost. For example, for $d=1$ and $f(x)=-x$, $V(x,t)=x^2/\big[2(1-e^{-2t})\big]$. The quasi-potential is $V(z) = \lim_{t\to\infty}V(z,t)$. The *single-walker path* is the most likely path of one walker from $0$ to $L$, the path that attains $V(L)$. For $T > 0$, the *minimizer of the finite-time action* $I_T$ is the path $y$ with $y(0) = 0$ and $y(T) = L$ that attains $V(L,T)$. Consider the distinguished limit $\epsilon \to 0^+$, $N \to \infty$ with $\Lambda = \epsilon\log N$ held fixed (limits taken with $\epsilon \to 0$ first, then $\delta \to 0$). Here $\simeq$ denotes equality to leading order in this limit.

**Theorem.** *(Balanced labor, $V(L) < \Lambda < \infty$.)* The mean extreme time stays finite and positive:

$$\mathbb{E}[\tau^N_{\mathrm{first}}] \simeq \Psi_L(\Lambda) = \inf\{t \ge 0 : V(L,t) = \Lambda\},$$

so by choosing the proportionality constant $\Lambda$ any positive value of the mean can be obtained, and the fastest walker follows the minimizer of the finite-time action $I_{\Psi_L(\Lambda)}$, which differs from the single-walker path.

## Expansion

Independence gives $\mathbb{P}(\tau^N_{\mathrm{first}} > t) = \mathbb{P}(\tau_1 > t)^N$. The probability that one walker reaches $B_\delta(L)$ by time $t$ is roughly $e^{-V(L,t)/\epsilon}$. With $N = e^{\Lambda/\epsilon}$ walkers, the first success therefore occurs near the first time $t$ at which $V(L,t)$ drops to $\Lambda$, which is $\Psi_L(\Lambda)$. This explains why rare events in cell biology driven by large numbers of molecules (e.g. many receptors or ions) can occur on fast, deterministic-looking time scales, while the prefactor $\Lambda = \epsilon\log N$ controls the transition between regimes.

## Sources

- James MacLaurin and Jay M. Newby, "Extreme first passage times for populations of identical rare events", SIAM Journal on Applied Mathematics 85 (2025) 109–142, <https://doi.org/10.1137/23M1603054>; preprint arXiv:2309.01827 (2023), Section 4 (Regime 2), <https://doi.org/10.48550/arXiv.2309.01827>.
