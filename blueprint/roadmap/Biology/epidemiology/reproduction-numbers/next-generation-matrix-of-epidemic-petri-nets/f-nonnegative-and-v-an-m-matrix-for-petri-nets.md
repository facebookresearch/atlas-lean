# F nonnegative and V an M-matrix for Petri nets

This page concerns the two Jacobian matrices of the next-generation method for an epidemic Petri net, taken at its disease-free equilibrium: the matrix of new infections and the matrix of transfers. It asks what sign structure these matrices have.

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

A disease-free equilibrium is an equilibrium of the rate equation at which every disease compartment vanishes, $x_1 = \dots = x_s = 0$. In the matrices $(\partial \mathcal{F}_i / \partial x_j)$ and $(\partial \mathcal{V}_i / \partial x_j)$ the indices run over the disease compartments, $1 \le i, j \le s$. A (possibly singular) M-matrix is a square matrix of the form $c I - B$ with $B \ge 0$ entrywise and $c \ge \rho(B)$, where $\rho(B)$ is the largest modulus of an eigenvalue of $B$; its off-diagonal entries are nonpositive, and it is nonsingular when $c > \rho(B)$.

**Proposition.** Assume (G1)–(G4) and the covering condition, and let $F = (\partial \mathcal{F}_i / \partial x_j)$ and $V = (\partial \mathcal{V}_i / \partial x_j)$ at the disease-free equilibrium. Then $F \ge 0$ entrywise and $V$ is a (possibly singular) M-matrix.

## Depends on

- [Splitting of Petri net disease rate equations](splitting-of-petri-net-disease-rate-equations.md)

## Proof depends on

- [Splitting of Petri net disease rate equations](splitting-of-petri-net-disease-rate-equations.md)
- [KM splitting satisfies the hypotheses A1–A4](km-splitting-satisfies-the-hypotheses-a1-a4.md)

## Expansion

Differentiating, (G3) gives $F \ge 0$. The off-diagonal entries of $V$ are nonpositive without further hypotheses: by (G1) every $z_j \in T_I$ has all its inputs in $S_I$, so at the disease-free equilibrium $\partial \mathcal V_i/\partial x_k$ ($k \ne i$) collects only transitions whose single input arrow comes from $x_k$; for these $m_{ij} = 0$, and the entry is $-\sum_j r_j n_{ij} \le 0$. (Requiring (G3) on $T_I$ as well would, with (G4), force $m_{ij} = n_{ij}$ on $S_I \times T_I$ and so $\mathcal V \equiv 0$.) Since $\sum_i \mathcal{V}_i \ge 0$ vanishes at the equilibrium, the column sums of $V$ are nonnegative, so $V$ is an M-matrix.

## Sources

- Segovia C. Petri nets in epidemiology. *Journal of Mathematical Biology* 91 (2025) 40. <https://doi.org/10.1007/s00285-025-02272-3>. PMCID: PMC12441085. Proposition 4, Section 4.1.1.
