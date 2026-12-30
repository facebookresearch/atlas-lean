# Likelihood factorization for a delimiter-separated prompt

Fix a finite-state hidden Markov model with law $P$ and a finite nonempty token alphabet $\mathcal A$. Let $H_t$ denote its hidden state at time $t$, with time starting at $1$. Suppose $d\in\mathcal A$ is emitted with probability one by each state in a nonempty set $D$ and with probability zero by every other state. For integers $n\ge 1$ and $k\ge 2$, take demonstration words $w_1,\ldots,w_n\in\mathcal A^k$ and a test input $x\in\mathcal A^{k-1}$. Write $S_n=w_1d\cdots w_nd$ for their delimiter-terminated demonstration prefix and assume $P(S_n)>0$, where $P(v)$ denotes the probability of observing the word $v$ at the start of the model. For $1\le i\le n$, write $b_i=w_1d\cdots dw_i$ for the prefix ending at time $t_i=ik+i-1$. In a conditioning event, $b_i$ and $S_n$ denote observation of those prefixes; $P(x\mid S_n)$ is the probability of observing $x$ immediately after $S_n$. Let $Q_a(v)$ be the probability of the word $v$ when the model starts from state $a$, takes one hidden transition, and then emits the first token of $v$, continuing by its usual transitions and emissions. Then

$$
P(S_n x)=P(w_1)\left[\prod_{i=1}^{n-1}\sum_{a\in D}P(H_{t_i+1}=a\mid b_i)Q_a(w_{i+1})\right]P(H_{t_n+1}\in D\mid b_n)P(x\mid S_n).
$$

Juxtaposition denotes word concatenation, and the empty product for $n=1$ is $1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. M. Xie, A. Raghunathan, P. Liang, and T. Ma, "An Explanation of In-context Learning as Implicit Bayesian Inference", ICLR (2022), arXiv:2111.02080v6, Appendix D, equations (59)–(64), p. 20.
