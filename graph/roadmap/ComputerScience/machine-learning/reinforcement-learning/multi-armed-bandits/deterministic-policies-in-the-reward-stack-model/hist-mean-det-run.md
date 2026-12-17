# Empirical means of a deterministic run

Let $k$ be a natural number, let
$f = (f_t)_{t \ge 0}$ be a deterministic policy, which plays the arm
$f_t(h) \in \{0, \dots, k - 1\}$ after a history $h$ of $t$ rounds, let
$x = (x_{s,j})_{s \ge 0,\ 0 \le j \le k - 1}$ be real reward stacks, and let $H_n$ be the history
of $n$ rounds that $f$ produces on $x$ (`detRun`): round $t + 1$ plays the arm $a = f_t(H_t)$ and
receives the entry $x_{N_a(H_t), a}$ of the stack of arm $a$, where $N_a(h)$ is the number of
rounds of $h$ in which arm $a$ is played (`pullCount`). For every arm $i$ and every $s \ge 0$
with $s \le N_i(H_n)$, the mean $\hat\mu_{i,s}(H_n)$ of the first $s$ rewards of arm $i$ read off
$H_n$ (`histMean`) is the mean of the first $s$ entries of the stack of arm $i$:

$$\hat\mu_{i,s}(H_n) = \frac{1}{s} \sum_{m=0}^{s-1} x_{m,i},$$

both sides being $0$ for $s = 0$.

## Sources

- A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376, Section 2, p. 362 (states $S_a(t) = \sum_{s \le t} \mathbf{1}\{A_s = a\} X_s = \sum_{s=1}^{N_a(t)} X_{a,s}$: the rewards collected from action $a$ up to time $t$ are its first $N_a(t)$ rewards); the source states it for the sum of all of them, while here it is the mean of the first $s \le N_i(H_n)$ of them for a deterministic policy, with positions counted from $0$. The publisher's copy, the version read: <https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf>
