# A finite Bellman-consistent coefficient at the occupancy bounds the evaluation error

Let $M$ be a Markov decision process with finitely many states $S$ and actions $A$, real rewards
and transition probabilities $P(s' \mid s, a)$, let $0 \le \gamma < 1$, let $\pi$ be a stochastic
policy with value $V^\pi$ and let $s_0$ be a state. Let $d_\pi$ be the normalized discounted
state-action occupancy of $\pi$ from $s_0$ (`occupancy`, from the initial mass $1$ at $s_0$), let
$\mu$ be a distribution on $S \times A$ and let $\mathcal{F}$ be a class of functions
$S \times A \to \mathbb{R}$ with $\mathscr{C}(d_\pi; \mu, \mathcal{F}, \pi) < \infty$. Then every
$f \in \mathcal{F}$ estimates $V^\pi(s_0)$ by $f(s_0, \pi) = \sum_a \pi(a \mid s_0)\, f(s_0, a)$
with error

$$
\lvert f(s_0, \pi) - V^\pi(s_0) \rvert \le \frac{1}{1 - \gamma}
  \sqrt{\mathscr{C}(d_\pi; \mu, \mathcal{F}, \pi)\,
    \lVert f - \mathcal{T}^\pi f \rVert_{2,\mu}^2}.
$$

## Sources

- T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism for Offline Reinforcement Learning*, NeurIPS 2021, arXiv:2106.06926v6: Section 2 remarks after Definition 1 that a small $\mathscr{C}(d_\pi; \mu, \mathcal{F}, \pi)$ enables accurate policy evaluation for $\pi$ using data collected under $\mu$, and the proof of Theorem 3.1 (Appendix B.1) combines the telescoping identity $f(s_0, \pi) - J(\pi) = (1 - \gamma)^{-1} \mathbb{E}_{d_\pi}[f - \mathcal{T}^\pi f]$ with the Cauchy–Schwarz inequality. The source does not state this inequality.
