# Splitting of Petri net disease rate equations

This page concerns an epidemic Petri net whose transitions are sorted into Kermack–McKendrick modules. It asks how the mass-action rate equation of each disease compartment separates into a part from new infections and a part from all other transitions.

A Petri net has compartments $x_1, \dots, x_k$ and transitions $z_1, \dots, z_l$ with rates $r_j > 0$. Let $m_{ij}$ be the number of arrows $x_i \to z_j$ and $n_{ij}$ the number of arrows $z_j \to x_i$. Its rate (mass-action) equation is

$$
x_i'(t) = \sum_{j=1}^{l} r_j (n_{ij} - m_{ij})\, x_1^{m_{1j}} \cdots x_k^{m_{kj}} .
$$

Fix disease compartments $S_I = \{x_1, \dots, x_s\}$. Fix three disjoint sets of transitions: susceptible transitions $T_S$ (demography), infection-process transitions $T_{IP}$ (new infections), and infection-module transitions $T_I$, meaning all other transitions with an input from $S_I$. Together these are the **Kermack–McKendrick (KM) modules**. Assume moreover the **covering condition**: every transition with an arrow into $S_I$ lies in $T_{IP}$ or $T_I$. With the definition of $T_I$ and (G1) below, this says that every transition touching $S_I$ lies in $T_{IP} \cup T_I$. The geometric condition used here is:

- **(G1)** No arrows join $S_I$ and $T_S$, and no arrow goes from a compartment outside $S_I$ to a transition in $T_I$.

**Lemma.** Under (G1) and the covering condition, each disease compartment satisfies $x_i' = \mathcal{F}_i - \mathcal{V}_i$ with

$$
\mathcal{F}_i = \sum_{z_j \in T_{IP}} r_j (n_{ij} - m_{ij})\, x_1^{m_{1j}} \cdots x_k^{m_{kj}},
\qquad
\mathcal{V}_i = \sum_{z_j \in T_I} r_j (m_{ij} - n_{ij})\, x_1^{m_{1j}} \cdots x_s^{m_{sj}} .
$$

Without the covering condition the formula is false, even under the further geometric conditions

- **(G2)** If $z_j \in T_{IP}$ has no input from $S_I$, then it has no output to $S_I$.
- **(G3)** $n_{ij} \ge m_{ij}$ for $x_i \in S_I$ and $z_j \in T_{IP}$.
- **(G4)** $\sum_{i=1}^{s}(m_{ij} - n_{ij}) \ge 0$ for every $z_j \in T_I$.

Take $S_I = \{x_1\}$, a transition $z_1 \colon x_1 \to \emptyset$ with rate $r_1$ in $T_I$, and a transition $z_2 \colon \emptyset \to x_1$ with rate $r_2$ in no module (by (G1) it is not in $T_S$, by (G2) not in $T_{IP}$, and it is not in $T_I$ since it has no input from $S_I$). Then (G1)–(G4) hold, but $x_1' = r_2 - r_1 x_1$ while $\mathcal F_1 - \mathcal V_1 = -r_1 x_1$.

## Depends on

None.

## Proof depends on

None.

## Expansion

(G1) removes demographic transitions from the disease equations, which gives the split.

## Sources

- Segovia C. Petri nets in epidemiology. *Journal of Mathematical Biology* 91 (2025) 40. <https://doi.org/10.1007/s00285-025-02272-3>. PMCID: PMC12441085. Lemma 1, Section 4.1.
