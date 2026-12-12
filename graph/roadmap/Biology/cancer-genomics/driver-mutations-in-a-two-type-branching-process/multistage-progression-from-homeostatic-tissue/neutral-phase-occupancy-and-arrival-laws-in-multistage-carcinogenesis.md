# Occupancy probabilities of the neutral types in multistage carcinogenesis

**Model.** A continuous-time multitype branching process follows a linear pathway $0 \to 1 \to \cdots \to q+1$ from healthy cells (type $0$) to the malignant type $q+1$. A type-$i$ cell divides at rate $b_i$, dies at rate $d_i$ and mutates into type $i+1$ at rate $u_i$ (the mutating cell changes type). The process starts from $N$ healthy cells. Types $0, \dots, k$ are at homeostasis, with $b_i = d_i = 0$, and their mutation rates $u_0, \dots, u_k$ are positive and pairwise distinct.

Without division or death in the homeostatic phase, the lineage of each founder $n$ is a single cell. It stays in type $i \le k$ for a time $W_{n,i}$, exponential with rate $u_i$, and then moves to type $i+1$. Within each lineage the times $W_{n,0}, \dots, W_{n,k}$ are independent, and the lineages of the $N$ founders are independent. The lineage of founder $n$ reaches type $l$ at the arrival time $\tau'_l = W_{n,0} + \cdots + W_{n,l-1}$, with $\tau'_0 = 0$.

**Proposition (occupancy of the neutral types).** For every $0 \le l \le k$ and every time $t \ge 0$, each lineage is in type $l$ at time $t$ with probability

$$p_l(t) = P(\tau'_l \le t < \tau'_{l+1}) = \Big(\prod_{i=0}^{l-1} u_i\Big) \sum_{i=0}^{l} \frac{e^{-u_i t}}{\prod_{j \ne i,\, j \le l} (u_j - u_i)} .$$

For $l = 0$ the empty products equal $1$, and $p_0(t) = e^{-u_0 t}$.

## Remarks

The source's claims beyond the statement above. In the source's notation, $N_l(t)$ is the population of type $l$, and the claims below about it concern a neutral type, $1 \le l \le k$. The source works under its Assumptions 1–4, which include $d_i = 0$ for $k+1 \le i \le q$; so the growth rate of the first growing type $k+1$ is $\lambda_{k+1} = b_{k+1} > 0$. Its $V_{k+1}$ is the large-time small-mutation-rate limit of $e^{-\lambda_{k+1} t}$ times the type-$(k+1)$ population of the process started from a single type-$(k+1)$ cell, with Laplace transform $\mathbb{E}[e^{-\theta V_{k+1}}] = 1/(1 + \theta)$ (its Equation (A2)), and $Z^*_{k+1}(t) = e^{\lambda_{k+1} t} V_{k+1}$ (Appendix A.1). Zhang and Bozic write: "In particular, at any fixed time t, the population of type l is distributed as a Binomial(N, p(t)), with $p(t) \approx \left( \prod_{i = 0}^{l - 1}u_i\right) \frac{t^l}{l!}$ being the time-dependent success probability" (Results, "Population Sizes", Equation (2)), and "It follows that, the expectation of $N_l(t)$ reads $\mathbb{E}[N_l(t)] = N p(t) \approx N \left( \prod_{i = 0}^{l - 1}u_i\right) \frac{t^l}{l!}$" (same section). Their Lemma 1 reads: "For the process $\{Z^*_{k+1}(t - \tau'_{k+1})\}_{t \ge 0}$, the following large-time small-mutation-rate limit exists almost surely: $\lim_{t \rightarrow \infty} e^{-\lambda_{k + 1} t} Z^*_{k+1}(t - \tau'_{k+1}) = V_{k + 1} e^{-\lambda_{k + 1} \tau'_{k+1}}$" (Appendix A.2, Lemma 1). For $X_{k+1} := V_{k+1} e^{-\lambda_{k+1} \tau'_{k+1}}$ they state: "$\mathbb{E}[\exp(-X_{k + 1} \theta)] = \sum_{i = 0}^k \left( \prod_{j = 0, j \ne i}^k \frac{u_{j}}{u_{j} - u_{i}}\right) {}_2F_1\left( 1, \frac{u_{i}}{\lambda_{k+1}}, 1 + \frac{u_{i}}{\lambda_{k+1}}, - \theta \right)$" (Appendix A.2, Equation (A7)), using that Laplace transform of $V_{k+1}$.

## Sources

- R. Zhang, I. Bozic, "Accumulation of Oncogenic Mutations During Progression from Healthy Tissue to Cancer", Bulletin of Mathematical Biology 86(12) (2024) 142: model (1); Results, "Population Sizes", Equation (2); Appendix A.2, Equations (A5)–(A7) and Lemma 1. <https://doi.org/10.1007/s11538-024-01372-3>, PMCID PMC11522190.
