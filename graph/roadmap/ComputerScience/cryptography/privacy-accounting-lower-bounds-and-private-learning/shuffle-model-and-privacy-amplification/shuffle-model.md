# Local randomizers and the shuffle model

Let $X$ be any input set and $\Omega$ a measurable report space. A local randomizer $R$ assigns each $x\in X$ a probability law $R(x)$ on $\Omega$, not necessarily discrete. For $\varepsilon_0\in\mathbb R$ it is **locally differentially private** with parameter $\varepsilon_0$ if, for all $x,x'\in X$ and every measurable event $E\subseteq\Omega$,

$$
R(x)(E) \le e^{\varepsilon_0} R(x')(E).
$$

For a dataset $x=(x_i)_{i=1}^n$ with $n\ge 0$, each user independently draws a report $z_i$ with law $R(x_i)$. In the **local model**, the untrusted analyzer receives the reports in user order.

In the **shuffle model**, each report $z$ supplies one or more messages in a measurable space $Y$. In the measure-valued formulation here, take measurable maps $k:\Omega\to\mathbb N$ and $m_j:\Omega\to Y$ for $j\ge 0$. The batch for $z$ is $(m_0(z),\ldots,m_{k(z)}(z))$. A single report sent unchanged has $Y=\Omega$, $k=0$ and $m_0$ the identity. The trusted shuffler pools the batches and uniformly permutes all message positions, retaining repetitions. The analyzer sees only the total count $t$ and the ordered values in $Y^t$, not the permutation or sender labels. The output space is the measurable disjoint union of these product spaces over $t\ge 0$. When $n=0$, the output is the empty vector.

Write $S(x)$ for this output law. For $\varepsilon\in\mathbb R$ and $\delta\in[0,\infty]$, the protocol is **$(\varepsilon,\delta)$-differentially private** if, for every pair of datasets $x,x'$ differing in at most one coordinate and every measurable output event $A$,

$$
S(x)(A) \le e^{\varepsilon} S(x')(A) + \delta.
$$

This condition does not assume local privacy. Trusting the shuffler to hide the sender association places this model between the local model and the central model with a trusted curator.

## Sources

- A. Cheu, A. Smith, J. Ullman, D. Zeber, M. Zhilyaev, "Distributed Differential Privacy via Shuffling", EUROCRYPT (2019), arXiv:1808.01394.
- U. Erlingsson, V. Feldman, I. Mironov, A. Raghunathan, K. Talwar, A. Thakurta, "Amplification by Shuffling: From Local to Central Differential Privacy via Anonymity", SODA (2019), arXiv:1811.12469.
