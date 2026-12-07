# Invasion graph equals the graph of connections

This page compares two directed graphs on the admissible communities of a Volterra–Lyapunov stable Lotka–Volterra system: the invasion graph, built from the signs of invasion rates, and the graph of connections, built from the solutions that join equilibria. It asks how the two graphs are related, with and without hyperbolicity.

Consider the Lotka–Volterra system on $\mathbb R^n_{\ge 0}$ for the densities $u(t) = (u_1(t),\dots,u_n(t))$ at time $t$,

$$\dot u_i = u_i\Bigl(b_i + \sum_{j=1}^n a_{ij} u_j\Bigr), \qquad i = 1,\dots,n,$$

with $b = (b_i) \in \mathbb R^n$ and $A = (a_{ij})$ **Volterra–Lyapunov stable**: there is a positive diagonal matrix $D$ such that $DA + A^{\mathsf T} D$ is negative definite. Then every principal submatrix of $A$ is Volterra–Lyapunov stable, solutions exist globally and depend continuously on data, and for every $b$ there is a unique globally asymptotically stable stationary point (GASS) in $\mathbb R^n_{\ge 0}$; the same holds for the restriction to any face of the orthant.

A set $J \subseteq \{1,\dots,n\}$ is an **admissible community** if there is an equilibrium $u^*$ with $u^*_i > 0 \iff i \in J$ (it is unique, and it is the **admissible equilibrium** of $J$); $\mathcal E$ denotes the family of admissible communities. For $J \in \mathcal E$ with equilibrium $u^*$, the **invasion rate** of species $i$ into $J$ is

$$r_i(J) = b_i + \sum_{k \in J} a_{ik} u^*_k, \qquad i = 1,\dots,n$$

(so $r_i(\emptyset) = b_i$ and $r_i(J) = 0$ for $i \in J$; the same formula with another index letter, such as $j$, gives $r_j(J)$). For $i \notin J$ these are exactly the eigenvalues of the linearisation at $u^*$ transverse to the face of $J$, while the eigenvalues within the face have negative real part. So the admissible equilibrium of $J$ is **hyperbolic** (no eigenvalue of its linearisation has zero real part) exactly when $r_i(J) \ne 0$ for all $i \notin J$.

The **invasion graph** has the vertex set $\mathcal E$ and an edge $I_1 \to I_2$ between $I_1, I_2 \in \mathcal E$ iff $r_j(I_1) > 0$ for all $j \in I_2 \setminus I_1$ and $r_j(I_2) < 0$ for all $j \in I_1 \setminus I_2$. The **graph of connections** has the vertex set $\mathcal E$ and an edge $I_1 \to I_2$ iff some solution tends to the equilibrium of $I_1$ as $t \to -\infty$ and to that of $I_2$ as $t \to +\infty$.

**Theorem.** The invasion graph is a subgraph of the graph of connections. If moreover every admissible equilibrium is hyperbolic ($r_i(J) \ne 0$ for all $J \in \mathcal E$, $i \notin J$), the two graphs coincide.

## Expansion

This combines the result that every edge of the invasion graph is realised by a heteroclinic connection with the general fact that every heteroclinic connection between equilibria is an edge of the invasion graph. In practice the invasion graph, computed from sign tables alone without solving linear complementarity problems, gives the full assembly network of the community.

## Sources

- P. Almaraz, P. Kalita, J. A. Langa, F. Soler-Toscano, "Structural stability of invasion graphs for Lotka–Volterra systems", *Journal of Mathematical Biology* (2024), Corollary 24, <https://doi.org/10.1007/s00285-024-02087-8> (PMC11023985).
