# Paintbox coalescence of HIV lineages under symmetric CTL attack

Let $e \ge 1$ be the number of attacked epitopes, $\Delta k > 0$ the killing rate at one epitope, $g > 0$ the turnover rate of the target cells, $\gamma$ the infection rate and $n \ge 0$ the sample size. An infected cell of class $i$ ($0 \le i \le e$ escape mutations) dies at rate $k_i = 1 + (e-i)\Delta k$. Assume $\gamma > 1 + e\,\Delta k = k_0$, the largest death rate.

**Model** (linear escape graph). Let $E \in \mathbb N$ be the population scale and $\mu \ge 0$ the mutation probability. At target-cell density $h$ a cell of class $i$ produces a new cell of class $i$ at rate $\gamma h$, produces a new cell of class $i+1$ at rate $\mu\gamma h$ if $i < e$, and dies at rate $k_i$. Between these events $h$ solves $h' = g(1 - h - ch)$, where $c$ is the number of infected cells divided by $E$. At time $0$ the density is $h = 1/\gamma$, and there are $\lfloor E(\gamma-1)\rfloor$ cells of class $0$, $\lfloor \mu E\rfloor$ cells of class $1$ and no others ([initial state](initial-state.md)). Sample $n$ cells uniformly without replacement at the first time at which there are infected cells and all of them have class $e$. For a partition $\Delta$ of the sample let $P_{E,\mu}(\Delta)$ be the probability that this time is reached, that at least $n$ cells are then present, and that two sampled cells lie in one block of $\Delta$ exactly when they descend from the same cell at time $0$.

**Paintboxes.** For $A > 0$ and $0 \le i \le e-2$ the random map [$\Xi_{A,i}$](sweep-paintbox.md) on the partitions of the sample draws a Poisson number $K$ of mean $A$ and independent weights $\Gamma_1, \dots, \Gamma_K$ with the law of $e^{2W_1}W_2B$, where $W_1, W_2$ are exponential of mean $1$, $B$ is $1$ with probability $2\Delta k/k_i$ and $0$ otherwise, and the three are independent. It gives each block independently the colour $j$ with probability $\Gamma_j/\sum_{j'}\Gamma_{j'}$ and merges the blocks of each colour; if all weights are $0$, nothing merges. Let $Q_A(\Delta)$ be the probability that independent $\Xi_{A,e-2}, \dots, \Xi_{A,0}$, applied in this order to the partition into singletons, give $\Delta$. For $e = 1$ there are no paintboxes, and $Q_A$ is the point mass at the partition into singletons.

**Theorem.** There is a function $L$ on the partitions of the sample such that

1. $P_{E_m,\mu_m}(\Delta) \to L(\Delta)$ for every $\Delta$ and all sequences with $\mu_m \ge 0$, $E_m \to \infty$, $\mu_m \to 0$, $\mu_m E_m \to \infty$ and $\mu_m^3 E_m^2 \to 0$;
2. there is a constant $C$ with $|L(\Delta) - Q_A(\Delta)| \le C/A$ for every $A > 0$ and every $\Delta$.

The source does not state the condition on $\gamma$, but its argument uses it: class $i$ settles at the equilibrium with target-cell density $k_i/\gamma$ (Section 5.1 for $i = 0$, Appendix A.1 for $1 \le i \le e-2$), which has infected cells only if $k_i < \gamma$.

## Sources

- Leviyang (2012), arXiv:1108.0686v1, Theorem 3.1 and Eq. (3.17), with the model of Section 2 and Definition 1.
