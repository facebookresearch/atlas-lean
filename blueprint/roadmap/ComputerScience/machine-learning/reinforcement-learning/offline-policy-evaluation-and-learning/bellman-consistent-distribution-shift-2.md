# Bellman-consistent distribution-shift coefficient of a policy and a value class

Let $M$ be a Markov decision process with finitely many states $S$ and actions $A$, real rewards
$r(s, a)$ and real transition values $P(s' \mid s, a)$, let $\gamma$ be a real number and let
$\pi$ be a stochastic policy. Its Bellman operator sends $f : S \times A \to \mathbb{R}$ to
$(\mathcal{T}^\pi f)(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, f(s', \pi)$, where
$f(s', \pi) = \sum_{a'} \pi(a' \mid s')\, f(s', a')$ (`stochQBellman`). For a distribution $\nu$
on $S \times A$ write
$\lVert g \rVert_{2,\nu}^2 = \mathbb{E}_{\nu}[g^2] = \sum_{(s, a)} \nu(s, a)\, g(s, a)^2$. For
distributions $\nu$ and $\mu$ on $S \times A$ and a class $\mathcal{F}$ of functions
$S \times A \to \mathbb{R}$, the coefficient is

$$
\mathscr{C}(\nu; \mu, \mathcal{F}, \pi) = \sup_{f \in \mathcal{F}}
  \frac{\lVert f - \mathcal{T}^\pi f \rVert_{2,\nu}^2}
    {\lVert f - \mathcal{T}^\pi f \rVert_{2,\mu}^2},
$$

an element of $[0, \infty]$ computed in the extended nonnegative reals: a ratio $u / 0$ is $0$
when $u = 0$ and $\infty$ when $u > 0$, and the supremum over the empty class is $0$.

## Sources

- T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism for Offline Reinforcement Learning*, Advances in Neural Information Processing Systems 34 (NeurIPS 2021), arXiv:2106.06926v6, Section 2, Definition 1, which writes the maximum of this ratio over a finite class $\mathcal{F}$ of functions into $[0, V_{\max}]$, for transition probabilities and $0 \le \gamma < 1$, and gives no convention for a vanishing denominator.
