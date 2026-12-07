# R0 threshold for stability in Petri nets

This page concerns the stability of the disease-free equilibrium of an epidemic Petri net under geometric conditions on its Kermack–McKendrick modules, and the role of the basic reproduction number of its next-generation matrix as a threshold for an outbreak.

A Petri net has compartments $x_1, \dots, x_k$ and transitions $z_1, \dots, z_l$ with rates $r_j > 0$. Let $m_{ij}$ be the number of arrows $x_i \to z_j$ and $n_{ij}$ the number of arrows $z_j \to x_i$. Its rate (mass-action) equation is

$$
x_i'(t) = \sum_{j=1}^{l} r_j (n_{ij} - m_{ij})\, x_1^{m_{1j}} \cdots x_k^{m_{kj}} .
$$

Fix disease compartments $S_I = \{x_1, \dots, x_s\}$. Fix three disjoint sets of transitions: susceptible transitions $T_S$ (demography), infection-process transitions $T_{IP}$ (new infections), and infection-module transitions $T_I$, meaning all other transitions with an input from $S_I$. Together these are the **Kermack–McKendrick (KM) modules**. The infection module is the sub-net formed by the disease compartments $S_I$, the transitions $T_I$ and their arrows. Assume moreover the **covering condition**: every transition with an arrow into $S_I$ lies in $T_{IP}$ or $T_I$. With the definition of $T_I$ and (G1) below, this says that every transition touching $S_I$ lies in $T_{IP} \cup T_I$.

A disease-free equilibrium is an equilibrium of the rate equation at which every disease compartment vanishes, $x_1 = \dots = x_s = 0$. An equilibrium is locally asymptotically stable when it is stable and every solution starting close to it converges to it as $t \to \infty$; it is unstable when it is not stable. The geometric conditions are:

- **(G1)** No arrows join $S_I$ and $T_S$, and no arrow goes from a compartment outside $S_I$ to a transition in $T_I$.
- **(G2)** If $z_j \in T_{IP}$ has no input from $S_I$, then it has no output to $S_I$.
- **(G3)** $n_{ij} \ge m_{ij}$ for $x_i \in S_I$ and $z_j \in T_{IP}$.
- **(G4)** $\sum_{i=1}^{s}(m_{ij} - n_{ij}) \ge 0$ for every $z_j \in T_I$.
- **(G5)** The rate equations of the net with the infection module removed have a locally asymptotically stable disease-free equilibrium.

Under (G1) and the covering condition, each disease compartment satisfies $x_i' = \mathcal{F}_i - \mathcal{V}_i$ with

$$
\mathcal{F}_i = \sum_{z_j \in T_{IP}} r_j (n_{ij} - m_{ij})\, x_1^{m_{1j}} \cdots x_k^{m_{kj}},
\qquad
\mathcal{V}_i = \sum_{z_j \in T_I} r_j (m_{ij} - n_{ij})\, x_1^{m_{1j}} \cdots x_s^{m_{sj}} .
$$

Let $F = (\partial \mathcal{F}_i / \partial x_j)$ and $V = (\partial \mathcal{V}_i / \partial x_j)$, for $1 \le i, j \le s$, at the disease-free equilibrium. For a square matrix $A$, $\rho(A)$ is its spectral radius, the largest modulus of an eigenvalue of $A$.

**Theorem.** Assume (G1)–(G4) and the covering condition, and let $F$ and $V$ be as above. If moreover $V$ is nonsingular and (G5) holds, the disease-free equilibrium is locally asymptotically stable when $R_0 = \rho(FV^{-1}) < 1$ and unstable when $R_0 > 1$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Splitting of Petri net disease rate equations](splitting-of-petri-net-disease-rate-equations.md)
- [F nonnegative and V an M-matrix for Petri nets](f-nonnegative-and-v-an-m-matrix-for-petri-nets.md)

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)
- [F nonnegative and V an M-matrix for Petri nets](f-nonnegative-and-v-an-m-matrix-for-petri-nets.md)

## Expansion

The Jacobian is block triangular, $\begin{pmatrix} F - V & 0 \\ J_{21} & J_{22} \end{pmatrix}$, with $J_{22}$ Hurwitz by (G5). The $R_0$ threshold for $F - V$ then gives the result.

## Sources

- Segovia C. Petri nets in epidemiology. *Journal of Mathematical Biology* 91 (2025) 40. <https://doi.org/10.1007/s00285-025-02272-3>. PMCID: PMC12441085. Theorem 6, Section 4.1.1.
