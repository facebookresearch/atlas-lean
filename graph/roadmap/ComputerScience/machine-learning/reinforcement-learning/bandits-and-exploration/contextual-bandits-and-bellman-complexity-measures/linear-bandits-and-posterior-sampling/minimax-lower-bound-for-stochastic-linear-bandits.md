# Minimax lower bound Omega(d sqrt T) for stochastic linear bandits

Every policy for stochastic linear bandits with Gaussian noise suffers worst-case regret of order d sqrt(n) on the hypercube and on the unit ball, with explicit hard parameter families, so confidence-ellipsoid algorithms are minimax optimal up to logarithms.

**Theorem (minimax lower bound for stochastic linear bandits).** In a stochastic linear bandit with action set $\mathcal{A} \subseteq \mathbb{R}^d$ and parameter $\theta \in \mathbb{R}^d$, choosing $A_t \in \mathcal{A}$ yields reward $X_t = \langle \theta, A_t \rangle + \eta_t$ with independent standard Gaussian noise $\eta_t \sim N(0, 1)$, and the regret of a policy after $n$ rounds is

$$
R_n(\mathcal{A}, \theta) = n \max_{a \in \mathcal{A}} \langle \theta, a \rangle - \mathbb{E}\Bigl[ \sum_{t=1}^{n} \langle \theta, A_t \rangle \Bigr].
$$

1. (Hypercube.) Let $\mathcal{A} = [-1, 1]^d$ and $\Theta = \{ -n^{-1/2}, n^{-1/2} \}^d$. For every policy there is $\theta \in \Theta$ with

$$
R_n(\mathcal{A}, \theta) \ge \frac{e^{-2}}{8} \, d \sqrt{n} .
$$

2. (Unit ball.) Assume $d \le 2n$ and let $\mathcal{A} = \{ x \in \mathbb{R}^d : \|x\|_2 \le 1 \}$. For every policy there is $\theta$ with $\|\theta\|_2^2 = d^2 / (48 n)$ and

$$
R_n(\mathcal{A}, \theta) \ge \frac{d \sqrt{n}}{16 \sqrt{3}} .
$$

Hence the $O(d \sqrt{n} \log n)$ regret of confidence-ellipsoid methods such as LinUCB is minimax optimal up to logarithmic factors in $n$. Restricting $\theta$ to a degenerate set such as $\{0\}$ would make every regret zero, which is why the hard families are part of the statement.

## Expansion

For the hypercube, the regret decomposes over coordinates, since the optimal action is $\operatorname{sign}(\theta)$; for each coordinate $i$, comparing $\theta$ with the parameter $\theta'$ that differs only in the sign of $\theta_i$, the relative entropy between the two laws of the observations is at most of order $\sum_t \mathbb{E} A_{ti}^2 / n \le 1$, so by the Bretagnolle–Huber inequality the policy plays the wrong sign of coordinate $i$ in a constant fraction of rounds under one of them, each such round costing order $n^{-1/2}$; averaging over $\Theta$ gives the bound. The ball case uses parameters of norm of order $d/\sqrt n$ in the same way. Pages needed: the relative-entropy decomposition for bandits, the Bretagnolle–Huber inequality, the per-coordinate regret decomposition, and the averaging argument.

## Depends on

- [Regret of LinUCB when the confidence sets contain the parameter](../../multi-armed-bandits/linear-bandits/regret-of-linucb-on-the-confidence-event.md)

## Proof depends on

- [Regret of LinUCB when the confidence sets contain the parameter](../../multi-armed-bandits/linear-bandits/regret-of-linucb-on-the-confidence-event.md)

## Sources

- V. Dani, T. P. Hayes and S. M. Kakade, *Stochastic linear optimization under bandit feedback*, Proceedings of the 21st Annual Conference on Learning Theory (COLT 2008), 355-366, 2008, lower bound for the unit ball and hypercube decision sets. [repository.upenn.edu](https://repository.upenn.edu/entities/publication/f9083cda-1092-47b0-9fbd-1525c4962e7f)
- P. Rusmevichientong and J. N. Tsitsiklis, *Linearly parameterized bandits*, Mathematics of Operations Research 35(2), 395-411, 2010, regret lower bound for linearly parameterized bandits. <https://doi.org/10.1287/moor.1100.0446>
- T. Lattimore and C. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, Theorems 24.1 and 24.2. <https://doi.org/10.1017/9781108571401>
