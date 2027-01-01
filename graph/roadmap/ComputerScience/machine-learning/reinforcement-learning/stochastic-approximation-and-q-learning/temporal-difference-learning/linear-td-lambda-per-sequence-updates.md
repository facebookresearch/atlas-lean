# Linear TD(λ) with one weight update per sequence

Let a Markov chain have a finite set $\mathcal N$ of nonterminal states and a finite set $\mathcal T$ of absorbing terminal states, with transition probabilities $q_{ij}$ from $i \in \mathcal N$ to $j \in \mathcal N$ and $s_{ij}$ from $i \in \mathcal N$ to $j \in \mathcal T$, from every nonterminal state reaching $\mathcal T$ with probability $1$, a distribution of terminal returns at each terminal state and a distribution $(\mu_i)_{i \in \mathcal N}$ of starting states. Each nonterminal state $i$ is represented by a vector $x_i \in \mathbb R^c$, and a weight vector $w \in \mathbb R^c$ predicts $w \cdot x_i$ at $i$. Learning observes sequences, each started from $\mu$ and run until absorption, with nonterminal states $i_1, \dots, i_m$ and a terminal return $v$ drawn at the terminal state reached.

For $0 \le \lambda < 1$ and learning rates $\alpha_2, \alpha_3, \dots$, linear TD(λ) with one weight update per sequence starts from a weight vector $w_1$ and, after the $n$-th sequence, sets

$$w_{n+1} = w_n + \alpha_{n+1} \sum_{t=1}^{m} \bigl( P_{t+1} - P_t \bigr) \sum_{k=1}^{t} \lambda^{t-k} x_{i_k}, \qquad P_t = w_n \cdot x_{i_t} \ (t \le m), \quad P_{m+1} = v.$$

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Markov chain with respect to a filtration](../../../../../Probability/markov-chains/chapman-kolmogorov-equations/is-markov-chain.md)

## Proof depends on

None.

## Sources

- P. Dayan and T. J. Sejnowski, *TD($\lambda$) converges with probability 1*, Machine Learning 14 (1994) 295–301, Section 2 (pp. 296–297): the model and the update (3), after R. S. Sutton, *Learning to predict by the methods of temporal differences*, Machine Learning 3 (1988) 9–44 (not read; unverified); the range of $\lambda$ is that of Theorem T (p. 297). <https://papers.cnl.salk.edu/PDFs/TD_lambda_%20Converges%20With%20Probability%201%201994-3747.pdf>
