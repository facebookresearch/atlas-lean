# Optimal testing error is monotone in the priors

This page concerns a fixed nonadaptive group-testing design used on individuals who are infected independently with different prior probabilities. It asks how the best error probability that this design can achieve changes when the infection prior of one individual is lowered.

**Setting.** $N$ individuals are independently infected, individual $i$ with prior probability $p_i\le\tfrac12$, and $\mathbf{p}=(p_1,\dots,p_N)$ is the prior vector. A nonadaptive testing matrix $G$ with $T$ rows pools individuals. A pool tests positive iff it contains an infected member, and a decoder $R$ maps the $T$ outcomes $G(\mathbf u)$ to an estimate of the infection vector $\mathbf u\in\{0,1\}^N$. The error probability of $(G,R)$ under $\mathbf p$ is $P_e(G,R;\mathbf p)=\sum_{\mathbf u\in\{0,1\}^N}\prod_{i=1}^N p_i^{u_i}(1-p_i)^{1-u_i}\,\mathbb 1\{R(G(\mathbf u))\ne\mathbf u\}$. Let $P_e^*(G,\mathbf{p})=\min_R P_e(G,R;\mathbf p)$ be the minimal error probability achievable with $G$. For an index $j$, $\mathbf p'$ is the prior vector that agrees with $\mathbf p$ except that its $j$th entry is $p'_j$. Write $\mathbf p_{\max}$ and $\mathbf p_{\min}$ for the constant vectors whose entries all equal $\max_ip_i$, respectively $\min_ip_i$.

**Theorem.** Lowering one prior, $p'_j\le p_j\le\tfrac12$ with all other priors equal, cannot increase the optimal error: $P_e^*(G,\mathbf{p}')\le P_e^*(G,\mathbf{p})$. Hence $P_e^*(G,\mathbf{p}_{\max})\ge P_e^*(G,\mathbf{p})\ge P_e^*(G,\mathbf{p}_{\min})$ for the constant vectors at $\max_ip_i$ and $\min_ip_i$.

## Expansion

With priors at most $\tfrac12$, lowering a prior makes the unknown infection vector less random, and the optimal (MAP) error cannot grow.

## Sources

- Sundara Rajan Srinivasavaradhan, Pavlos Nikolopoulos, Christina Fragouli and Suhas Diggavi, "Dynamic group testing to control and monitor disease progression in a population", arXiv:2106.10765 (2021), Theorem 2 and Corollary 1, <https://doi.org/10.48550/arXiv.2106.10765>.
