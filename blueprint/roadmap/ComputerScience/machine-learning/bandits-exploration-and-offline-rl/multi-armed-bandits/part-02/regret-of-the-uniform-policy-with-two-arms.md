# Regret of the uniform policy with two arms

Let $k = 2$ and let $\pi$ be a policy that chooses each arm with probability $1/2$ in every round, independently of the
history. For every horizon $n \ge 0$ and every real reward table $x = (x_{t,i}) \in \mathbb{R}^{n \times 2}$, the
[regret](../part-01/oblivious-adversarial-bandits.md) of $\pi$ on $x$ is

$$R_n(\pi, x) = \tfrac12 \Bigl\lvert \sum_{t=1}^n (x_{t,1} - x_{t,2}) \Bigr\rvert.$$

For $n = 0$ both sides are $0$. For example, the table with $x_{t,1} = 1$ and $x_{t,2} = 0$ for every $t$ gives
$R_n(\pi, x) = n/2$ for every $n$, so the uniform policy has regret linear in $n$ on this table; for $n = 2$ the regret
is $1$. The setting of the source (Section 11.1: rewards in $[0, 1]$) is a special case.

## Proof

Under the action law of $\pi$ each $A_t$ is uniform on $\{1, 2\}$ whatever the earlier arms, so, by induction on $n$,
$\mathbb{E}[\sum_t x_{t,A_t}] = \tfrac12 (S_1 + S_2)$ with $S_i = \sum_t x_{t,i}$. The best fixed arm collects
$\max(S_1, S_2)$, and $\max(S_1, S_2) - \tfrac12 (S_1 + S_2) = \tfrac12 \lvert S_1 - S_2 \rvert$.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), §11.1 (oblivious adversarial bandits and the regret (11.1)). <https://tor-lattimore.com/downloads/book/book.pdf>
