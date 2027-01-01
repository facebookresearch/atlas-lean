# Exact sampling of neutral Wright–Fisher marginals with mutation

**Theorem (Jenkins and Spanò).** Let $\theta_1, \theta_2 > 0$, $\theta = \theta_1 + \theta_2$, $x \in [0, 1]$ and $t > 0$. Let $q_m^\theta(t)$, $m \ge 0$, be the [entrance probabilities](transition-probabilities-q-theta-n-t-of-the-non.md) at time $t$ of the pure-death line count with rates $m(m + \theta - 1)/2$, and let $K_t(x, \cdot)$ be the [line-of-descent mixture](line-of-descent-mixture-representation-of-the-tr.md), which is the law of $X_t$ for every solution $X$ of the [martingale problem](../../wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md) with $\alpha = 0$, these $\theta_1, \theta_2$ and $X_0 = x$ almost surely. Draw a random variable $M$ with $\mathbb P(M = m) = q_m^\theta(t)$ for every $m \ge 0$; given $M = m$, draw $L$ from the binomial law with parameters $m$ and $x$; given $L = l$, draw $Y$ from the Beta law with parameters $\theta_1 + l$ and $\theta_2 + m - l$. Then $Y$ has the law $K_t(x, \cdot)$.

## Depends on

- [Martingale problem with selection and mutation](../../wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md)
- [Finite and entrance transition probabilities for the mutation line-count process](transition-probabilities-q-theta-n-t-of-the-non.md)
- [Beta-mixture marginals for every mutation Wright-Fisher solution](line-of-descent-mixture-representation-of-the-tr.md)

## Proof depends on

- [Beta-mixture marginals for every mutation Wright-Fisher solution](line-of-descent-mixture-representation-of-the-tr.md)

## Remarks

The source's claims beyond the statement above. The variable $M$ can be drawn exactly from a single uniform random variable by comparing it with partial sums of the alternating series for the $q_m^\theta(t)$, and this procedure almost surely stops after computing finitely many terms (§2.2, Proposition 1 and Algorithm 2, pp. 6–8). The expected number of series terms computed by the source's procedure for $M$ is finite (Proposition 5, p. 14). A modification of the scheme simulates exactly the transition function of the neutral parent-independent Fleming–Viot process (§2.3 and Algorithm 3, pp. 8–9), and a different Beta mixture gives exact simulation of the [neutral Wright–Fisher bridge](diffusion-bridges.md) between interior points ($0 < x, z < 1$, $0 < s < t$) (§3, Proposition 2 and Algorithms 4 and 5, pp. 10–13). For drifts that include selection, in the class $\mathcal{WF}$ of the linked page, the neutral diffusion serves as the candidate of an [exact rejection algorithm](exact-simulation-with-selection/exact-skeletons-by-retrospective-rejection.md) (§5, pp. 18–23).

## Sources

- P. A. Jenkins and D. Spanò, *Exact simulation of the Wright–Fisher diffusion*, Annals of Applied Probability 27(3) (2017), 1478–1509, doi:10.1214/16-AAP1236 (not read; unverified), read as arXiv:1506.06998v4, <https://arxiv.org/abs/1506.06998v4>: §2.1, the mixture (4), p. 5, and Algorithm 1, p. 6, which the source credits to Griffiths and Li (1983) (not read; unverified); §2.2, the series (5), Proposition 1 and Algorithm 2 with its termination, pp. 6–8.
