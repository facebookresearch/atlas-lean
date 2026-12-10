# Multi-challenge left-or-right CPA security from single-challenge security

Let a symmetric cipher be attacked in the CPA experiment with an ordinary encryption oracle. For an adversary that makes at most $Q$ adaptive left-or-right challenge queries under a common bit, its advantage is at most $Q$ times the single-challenge advantage of the reduction that picks $j$ uniformly in $\{0,\dots,Q-1\}$ ($j=0$ if $Q=0$), answers the adversary's first $j$ challenges $(m_0,m_1)$ by encrypting $m_1$ and later ones by encrypting $m_0$ with its encryption oracle, and submits the $(j+1)$-th as its one challenge (an unused equal-message challenge if there is none); each advantage is $\lvert \Pr[\text{correct guess}] - 1/2 \rvert$, and $Q = 0$ is allowed.

## Sources

- M. Bellare, A. Desai, E. Jokipii and P. Rogaway, "A Concrete Security Treatment of Symmetric Encryption", Proceedings of the 38th Annual IEEE Symposium on Foundations of Computer Science (FOCS), 1997.
- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023.
