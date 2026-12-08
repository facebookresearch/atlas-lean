# First-passage times as absorbed transitions

A general birth–death process starts outside a set of states. This page asks how the distribution of the first time the process enters that set relates to transition probabilities, which the forward equations and their Laplace transforms already give.

**Setting.** A general birth–death process (BDP) $X(t)$ on $\{0,1,2,\dots\}$ jumps from $n$ to $n+1$ at rate $\lambda_n$ and from $n$ to $n-1$ at rate $\mu_n$, with $\mu_0 = 0$. Assume the standing uniqueness condition $\sum_{k=0}^\infty\bigl(\pi_k + 1/(\lambda_k\pi_k)\bigr) = \infty$, where $\pi_0 = 1$ and $\pi_k = \lambda_0\cdots\lambda_{k-1}/(\mu_1\cdots\mu_k)$ for $k \ge 1$. Let $S$ be a set of states, let $i \notin S$ be the starting state, and let $\tau_i = \inf\{t : X(t) \in S \mid X(0) = i\}$ be the first-passage (hitting) time of $S$ from $i$. The modified process $Y(t)$ is identical to $X(t)$ except that $\lambda_j = \mu_j = 0$ for every $j \in S$, so every state in $S$ is absorbing. Write $P_{ij}(t) = \mathbb P(Y(t) = j \mid Y(0) = i)$ for its transition probabilities and $f_{ij}(s) = \int_0^\infty e^{-st}P_{ij}(t)\,dt$ for their Laplace transforms.

**Theorem.** Making a set $S$ of states absorbing, by setting $\lambda_j = \mu_j = 0$ for $j \in S$, turns first-passage time distributions into transition probabilities of the modified process: $\mathbb P(\tau_i < t) = \sum_{j\in S}P_{ij}(t)$. For example, the density of the hitting time of $S$ from $i$ is the derivative of $\sum_{j\in S}P_{ij}(t)$, so the continued fractions for the Laplace transforms $f_{ij}(s)$ of the modified process give Laplace transforms of first-passage times.

## Sources

- Forrest W. Crawford, Marc A. Suchard, "Birth-death processes", arXiv (2013). Subsection "First passage times". <https://doi.org/10.48550/arXiv.1301.1305>.
