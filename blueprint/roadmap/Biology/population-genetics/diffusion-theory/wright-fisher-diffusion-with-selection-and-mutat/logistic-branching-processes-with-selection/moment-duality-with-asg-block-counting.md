# Moment duality with ASG block counting

This page concerns the Gillespie–Wright–Fisher diffusion that describes the type-$-$ frequency of two-type logistic branching at carrying capacity, in the case of equal offspring variances and one-way mutation, and asks how its moments relate to a lineage-counting process of the ancestral selection graph.

**Model.** Individuals of types $+$ and $-$ reproduce independently: at rate $\mu^\pm_K(i)$ an individual of type $\pm$ is replaced by $i \ge 0$ children. The mean net reproduction rates are $\sum_i (i-1)\mu^\pm_K(i) = \mathfrak m + \mathfrak s^\pm/K + o(1/K)$ with $\mathfrak m > 0$, and the offspring second moments converge, $\sum_i (i-1)^2\mu^\pm_K(i) \to \mathfrak v^\pm > 0$. Each individual also dies at rate $\mathfrak m/K$ times the total population size (logistic competition, carrying capacity $K$), and types mutate at rates $\theta^+/K$ ($+\to-$) and $\theta^-/K$ ($-\to+$).

**The diffusion.** Let $W$, with values in $[0,1]$, be the unique strong solution of the Gillespie–Wright–Fisher SDE

$$\begin{aligned}
dW &= -\big[(\mathfrak s^+ - \mathfrak v^+) - (\mathfrak s^- - \mathfrak v^-)\big]W(1-W)\,dt + \big[\theta^+(1-W) - \theta^-W\big]dt\\
&\quad + \sqrt{\big(\mathfrak m + \mathfrak v^+W + \mathfrak v^-(1-W)\big)W(1-W)}\;dB_t,
\end{aligned}$$

where $B$ is a standard Brownian motion; $W$ is the limit of the fraction of type $-$ on time scale $K$ at carrying capacity ([Gillespie–Wright–Fisher limit of type frequency](gillespie-wright-fisher-limit-of-type-frequency.md)).

**Theorem.** If $\mathfrak v^+ = \mathfrak v^- = \mathfrak v$, $\mathfrak s^+ \ge \mathfrak s^-$ and $\theta^- = 0$, then $W$ is moment dual to the block-counting process $A$ of the ancestral selection graph,

$$\mathbb E\big[W(t)^n \mid W(0) = w\big] = \mathbb E\big[w^{A(t)} \mid A(0) = n\big],$$

for all $t \ge 0$, where $A$ is the $\mathbb N_0$-valued Markov process that jumps $n \mapsto n-1$ at rate $\binom{n}{2}(\mathfrak m + \mathfrak v) + n\theta^+$ (coalescence or a mutation that kills the lineage) and $n \mapsto n+1$ at rate $n(\mathfrak s^+ - \mathfrak s^-)$ (selective branching).

## Sources

- Marta Dai Pra and Julian Kern, "Multi-type logistic branching processes with selection: Frequency process and genealogy for large carrying capacities", Electron. J. Probab. 31 (2026), 1–39, <https://doi.org/10.1214/26-EJP1592>. Numbering follows the arXiv version, arXiv:2507.12601 (2025): Theorem 2, second statement (moment duality), <https://doi.org/10.48550/arXiv.2507.12601>.
