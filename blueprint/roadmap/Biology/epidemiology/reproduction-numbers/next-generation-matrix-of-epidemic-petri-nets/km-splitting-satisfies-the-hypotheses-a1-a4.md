# KM splitting satisfies the hypotheses A1–A4

This page asks whether the splitting of the disease-compartment rate equations of an epidemic Petri net, taken along its Kermack–McKendrick modules, meets the hypotheses that the van den Driessche–Watmough next-generation method puts on such a splitting.

A Petri net has compartments $x_1, \dots, x_k$ and transitions $z_1, \dots, z_l$ with rates $r_j > 0$. Let $m_{ij}$ be the number of arrows $x_i \to z_j$ and $n_{ij}$ the number of arrows $z_j \to x_i$. Its rate (mass-action) equation is

$$
x_i'(t) = \sum_{j=1}^{l} r_j (n_{ij} - m_{ij})\, x_1^{m_{1j}} \cdots x_k^{m_{kj}} .
$$

Fix disease compartments $S_I = \{x_1, \dots, x_s\}$. Fix three disjoint sets of transitions: susceptible transitions $T_S$ (demography), infection-process transitions $T_{IP}$ (new infections), and infection-module transitions $T_I$, meaning all other transitions with an input from $S_I$. Together these are the **Kermack–McKendrick (KM) modules**. Assume moreover the **covering condition**: every transition with an arrow into $S_I$ lies in $T_{IP}$ or $T_I$. With the definition of $T_I$ and (G1) below, this says that every transition touching $S_I$ lies in $T_{IP} \cup T_I$. The geometric conditions are:

- **(G1)** No arrows join $S_I$ and $T_S$, and no arrow goes from a compartment outside $S_I$ to a transition in $T_I$.
- **(G2)** If $z_j \in T_{IP}$ has no input from $S_I$, then it has no output to $S_I$.
- **(G3)** $n_{ij} \ge m_{ij}$ for $x_i \in S_I$ and $z_j \in T_{IP}$.
- **(G4)** $\sum_{i=1}^{s}(m_{ij} - n_{ij}) \ge 0$ for every $z_j \in T_I$.

Under (G1) and the covering condition, each disease compartment satisfies $x_i' = \mathcal{F}_i - \mathcal{V}_i$ with

$$
\mathcal{F}_i = \sum_{z_j \in T_{IP}} r_j (n_{ij} - m_{ij})\, x_1^{m_{1j}} \cdots x_k^{m_{kj}},
\qquad
\mathcal{V}_i = \sum_{z_j \in T_I} r_j (m_{ij} - n_{ij})\, x_1^{m_{1j}} \cdots x_s^{m_{sj}} .
$$

Write $x = (x_1, \dots, x_s)$ for the disease compartments and $y = (x_{s+1}, \dots, x_k)$ for the others. For $x, y \ge 0$, the van den Driessche–Watmough hypotheses (A1)–(A4) on a splitting $x_i' = \mathcal F_i - \mathcal V_i$ are: **(A1)** $\mathcal F_i(0, y) = 0$ for every $i$; **(A2)** $\mathcal F_i(x, y) \ge 0$; **(A3)** $\mathcal V_i(x, y) \le 0$ whenever $x_i = 0$; **(A4)** $\sum_{i=1}^{s} \mathcal V_i(x, y) \ge 0$.

**Theorem.** Under (G1)–(G4) and the covering condition, this splitting satisfies the van den Driessche–Watmough hypotheses (A1)–(A4).

## Depends on

- [Basic reproduction number of the next-generation matrix](../next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Splitting of Petri net disease rate equations](splitting-of-petri-net-disease-rate-equations.md)

## Proof depends on

- [Splitting of Petri net disease rate equations](splitting-of-petri-net-disease-rate-equations.md)

## Expansion

Hypothesis (A1) holds because $\mathcal{F}_i(0, y)$ only collects transitions in $T_{IP}$ with no disease input, and (G2) kills these. (A2), $\mathcal{F} \ge 0$, follows from (G3). For (A3), at $x_i = 0$ only terms with $m_{ij} = 0$ survive in $\mathcal{V}_i$, and they carry the sign of $-n_{ij} \le 0$. (A4), $\sum_i \mathcal{V}_i \ge 0$, is (G4).

## Sources

- Segovia C. Petri nets in epidemiology. *Journal of Mathematical Biology* 91 (2025) 40. <https://doi.org/10.1007/s00285-025-02272-3>. PMCID: PMC12441085. Theorem 2, Section 4.1.
