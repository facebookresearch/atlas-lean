# Convergence of the ASG lineage-counting process

This page concerns the genealogy of two-type logistic branching with selection at carrying capacity $K$. It asks how the number of lineages in the ancestral selection graph of a finite sample, traced backward in time on time scale $K$, behaves as $K \to \infty$.

**Model.** Individuals of types $+$ and $-$ reproduce independently: at rate $\mu^\pm_K(i)$ an individual of type $\pm$ is replaced by $i \ge 0$ children. The mean net reproduction rates are $\sum_i (i-1)\mu^\pm_K(i) = \mathfrak m + \mathfrak s^\pm/K + o(1/K)$ with $\mathfrak m > 0$, and the offspring second moments converge, $\sum_i (i-1)^2\mu^\pm_K(i) \to \mathfrak v^\pm > 0$. Each individual also dies at rate $\mathfrak m/K$ times the total population size $N_K$ (logistic competition, carrying capacity $K$), and types mutate at rates $\theta^+/K$ ($+\to-$) and $\theta^-/K$ ($-\to+$). Let $W_K(t)$ be the fraction of type $-$ at time $Kt$. As in [Moment duality with ASG block counting](moment-duality-with-asg-block-counting.md), take $\mathfrak v^+ = \mathfrak v^- = \mathfrak v$, $\mathfrak s^+ \ge \mathfrak s^-$ and $\theta^- = 0$. The symbol $\Rightarrow$ denotes convergence in distribution.

**Conditions.**

1. Stochastic ordering of reproduction: $\mu_K^-([i,\infty)) \le \mu_K^+([i,\infty))$ for all $i \ge 1$.
2. Ordering of natural deaths: $\mu_K^+(0) \le \mu_K^-(0)$.
3. Higher moments: $\sum_i i^\ell \mu_K^\pm(i) = o(K^{\ell-2})$ for every $\ell \ge 3$.
4. The assumptions of [Gillespie–Wright–Fisher limit of type frequency](gillespie-wright-fisher-limit-of-type-frequency.md): the population starts at carrying capacity, $N_K(0)/K \Rightarrow 1$, $W_K(0) \Rightarrow W_0$, and $\sup_K\sum_i i^{2+\eta}\mu^\pm_K(i) < \infty$ for some $\eta > 0$.

**Lineage counting.** Fix a time horizon $T > 0$ and sample $k \ge 2$ individuals alive at time $KT$. The ancestral selection graph of the sample traces its potential ancestry backward in time without using the types. When a lineage meets a reproduction or death event whose outcome depends on the parent's type, it follows both potential ancestors (branching), and lineages that descend from the same parent merge (coalescence). For $t \in [0,T]$, let $A_K(t)$ be the number of lineages of this graph at time $K(T-t)$. Let $A$ be the Markov process on $\mathbb N$ that jumps $n \mapsto n-1$ at rate $\binom{n}{2}(\mathfrak m + \mathfrak v) + n\theta^+$ and $n \mapsto n+1$ at rate $n(\mathfrak s^+ - \mathfrak s^-)$.

**Theorem.** Assume conditions 1–4 and $A_K(0) \Rightarrow A(0)$. Then, under these stochastic-ordering and moment conditions, the time-rescaled lineage-counting process of the ancestral selection graph of the finite population converges to this $A$, weakly in the space $\mathcal D([0,T],\mathbb N)$ of càdlàg paths.

## Sources

- Marta Dai Pra and Julian Kern, "Multi-type logistic branching processes with selection: Frequency process and genealogy for large carrying capacities", Electron. J. Probab. 31 (2026), 1–39, <https://doi.org/10.1214/26-EJP1592>. Numbering follows the arXiv version, arXiv:2507.12601 (2025): Theorem 3, <https://doi.org/10.48550/arXiv.2507.12601>.
