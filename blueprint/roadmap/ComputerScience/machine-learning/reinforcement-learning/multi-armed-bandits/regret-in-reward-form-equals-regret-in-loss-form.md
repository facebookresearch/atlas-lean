# Regret in reward form equals regret in loss form

Fix $k \ge 1$ arms, a horizon $n \ge 0$, a real reward table $x = (x_{t,i}) \in \mathbb{R}^{n \times k}$ and a randomized
policy $\pi$, and let $y = 1 - x$ entrywise be the loss table. Let $\pi'$ be the policy that reads each observed loss
$\ell$ as the reward $1 - \ell$ and follows $\pi$:

$$\pi'_t(\cdot \mid a_1, \ell_1, \dots, a_{t-1}, \ell_{t-1}) = \pi_t(\cdot \mid a_1, 1 - \ell_1, \dots, a_{t-1}, 1 - \ell_{t-1}).$$

The loss regret of $\pi'$ on $y$ is $\mathbb{E}\big[\sum_{t=1}^n y_{t,A'_t}\big] - \min_{i \in [k]} \sum_{t=1}^n y_{t,i}$, where
$\pi'$ plays on $y$ and observes the loss $y_{t,A'_t}$ of the arm it chooses, and $(A'_1, \dots, A'_n)$ has the action law
of $\pi'$ on $y$. Then the loss regret of $\pi'$ on $y$ equals the regret $R_n(\pi, x)$ of $\pi$ on $x$.

The source takes $n \ge 1$ and $x \in [0,1]^{n \times k}$, a special case: $x$ takes its values in $[0, 1]$ exactly when
$y = 1 - x$ does. In the formal statement, rounds and arms are counted from $0$.

## Proof

On the loss table $y$, the policy $\pi'$ observes the losses $1 - x_{t,A'_t}$ and reads them as the rewards $x_{t,A'_t}$,
so it chooses its arms with the action law of $\pi$ on $x$. For every arm sequence, $\sum_t y_{t,a_t} = n - \sum_t x_{t,a_t}$,
and $\min_i \sum_t y_{t,i} = n - \max_i \sum_t x_{t,i}$; take expectations under the action law of $\pi$ on $x$ and
subtract.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), §11.1 (oblivious adversarial bandits and regret), §11.2 (losses $y_{ti} = 1 - x_{ti}$) and §11.5, Note 1 (the random regret written in terms of rewards and in terms of losses). <https://tor-lattimore.com/downloads/book/book.pdf>
