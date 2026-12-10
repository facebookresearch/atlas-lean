# Portfolio compression in a payment network

Let $X \in [0, \infty)^{N \times N}$ be a *liabilities matrix* of $N$ institutions (nodes) $\mathcal{N} = \{1, \dots, N\}$, $X_{ij}$ the nominal amount owed by $i$ to $j$, with $X_{ii} = 0$ for all $i$ (no node owes itself) and edges $\mathcal{E} = \{ (i, j) : X_{ij} > 0 \}$.

*Compression.* A *cycle* is a sequence of distinct nodes $i_1, \dots, i_n$ with $(i_\nu, i_{\nu+1}) \in \mathcal{E}$ for $\nu < n$ and $(i_n, i_1) \in \mathcal{E}$; write $\mathcal{C}$ for its set of edges. Its *maximal capacity* is $\mu_{\max} = \min_{(i, j) \in \mathcal{C}} X_{ij} > 0$, and the triple of nodes, edges and $\mu_{\max}$ is a *conservative compression network cycle*. For $0 < \mu \le \mu_{\max}$, the *$\mu$-compressed liabilities matrix* is

$$
X^{\mathcal{C}, \mu}_{ij} = \begin{cases} X_{ij} - \mu, & (i, j) \in \mathcal{C}, \\ X_{ij}, & \text{otherwise}. \end{cases}
$$

*Compression keeps net positions.* Every node $i$ on the cycle has exactly one outgoing and one incoming cycle edge, so its total liabilities $\sum_j X_{ij}$ and its total claims $\sum_j X_{ji}$ both fall by $\mu$, while for a node off the cycle neither changes. Hence every net position $\sum_j (X_{ji} - X_{ij})$ is the same for $X$ and $X^{\mathcal{C}, \mu}$, and $X^{\mathcal{C}, \mu} \ge 0$ because $\mu \le \mu_{\max}$.

*Payment system.* For constants $V \ge 0$ and $J \ge 0$, the *payment obligations* are $L = V X$, with total obligations $\bar L_i = \sum_j L_{ij}$ and total claims $\bar A_i = \sum_j L_{ji}$; the *initial margin* that node $i$ sets aside for its liability to $j$ is $J X_{ij}$; each node has a *liquidity buffer* $b_i \ge 0$. Under compression the obligations become $L^{\mathcal{C}, \mu} = V X^{\mathcal{C}, \mu}$ and, for $\gamma \in [0, 1]$, the buffer becomes $b^{\mathcal{C}, \mu, \gamma}_i = b_i + \gamma J \mu$ for nodes on the cycle and $b_i$ otherwise: the fraction $\gamma$ of the released initial margin becomes liquid.

*Valuation and re-evaluated equity.* A *valuation function* is a function $\mathbb{V} : \mathbb{R} \to [0, 1]$ with

$$
\mathbb{V}(y) = \begin{cases} 1, & y \ge 1 + k, \\ r(y), & y < 1 + k, \end{cases}
$$

for some $k \ge 0$ and a non-decreasing right-continuous $r : (-\infty, 1 + k) \to [0, 1]$. A *re-evaluated equity* of the payment system $(L, b)$ is a vector $E \in [b - \bar L, b + \bar A - \bar L]$ with $E = \Phi(E)$, where

$$
\Phi_i(E) = b_i + \sum_{j : \bar L_j > 0} L_{ji} \, \mathbb{V}\Big( \frac{E_j + \bar L_j}{\bar L_j} \Big) - \bar L_i ;
$$

node $j$ pays the fraction $\mathbb{V}((E_j + \bar L_j)/\bar L_j)$ of its obligations. A re-evaluated equity of the compressed system $(L^{\mathcal{C}, \mu}, b^{\mathcal{C}, \mu, \gamma})$ is defined in the same way.

*Default and systemic risk.* Given the greatest re-evaluated equities $E^*$ and $E^{\mathcal{C}, \mu; \gamma; *}$ of the two systems, the defaulting nodes are $\{ i : E^*_i < k \bar L_i \}$ before compression and

$$
\{ i : E^{\mathcal{C}, \mu; \gamma; *}_i < k \bar L^{\mathcal{C}, \mu}_i \}
$$

after it. Compression *reduces systemic risk* if every node that defaults after compression also defaults before it, and is *harmful* if some node defaults only after compression.

With $k = 0$ and $\mathbb{V}(y) = \min\{1, \max(y, 0)\}$, a node pays $\min\{ \bar L_j, \max(E_j + \bar L_j, 0) \}$, as in [Eisenberg–Noe clearing](../eisenberg-noe-clearing-vectors.md).

## Depends on

- [Eisenberg–Noe clearing vectors](../eisenberg-noe-clearing-vectors.md): the clearing model that the re-evaluated equity extends.

## Proof depends on

- The conservation of net positions is the counting argument given on the page. Otherwise the page states definitions only.

## Sources

- L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”, *Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>; published open-access version in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>: Section 2 (Definition 2.1 of a conservative compression network cycle and the $\mu$-compressed liabilities matrix), Section 3 (Definitions 3.1–3.5 of payment obligations, initial margins, liquidity buffers and their compressed versions, Definition 3.6 of the valuation function and the re-evaluated equity, Definition 3.10 of default and Definition 3.11 of when compression reduces systemic risk or is harmful).
