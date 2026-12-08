# Lévy process

Let $(\Omega, \mathcal F, \mathbb F, P)$ be a filtered probability space with filtration $\mathbb F = (\mathcal F_t)_{t \ge 0}$ naturally enlarged, i.e. complete and right-continuous, as the source requires; for this notion the source refers to K. Bichteler, _Stochastic Integration with Jumps_, Cambridge University Press, 2002, Definition 1.3.38. A Lévy process on this space is an $\mathbb F$-adapted, strong Markov real-valued process $X = (X_t)_{t \ge 0}$ with càdlàg paths such that $P(X_0 = 0) = 1$ and, for all $0 \le s \le t$, the increment $X_t - X_s$ is independent of $\mathcal F_s$ and has the same law as $X_{t-s}$ (stationary independent increments), where strong Markov means that for every everywhere-finite $\mathbb F$-stopping time $\tau$ and every $t \ge 0$ the post-$\tau$ increment $X_{\tau+t} - X_\tau$ is independent of $\mathcal F_\tau$ and has the same law as $X_t$. For $x \in \mathbb R$, $P_x$ denotes the law of $x + X$ under $P$ (the path-space pushforward), and $E_x$ its expectation; $P = P_0$.

## Expansion

Statement prerequisites:

None. The statement uses only the probabilistic notions defined in it.

Proof prerequisites:

This page gives a definition; there is no proof.

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Section 1.1.
