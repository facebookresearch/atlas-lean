# Invasion-graph edges give heteroclinic orbits

This page concerns the invasion graph of a Volterra–Lyapunov stable Lotka–Volterra system, which is built from the signs of invasion rates alone. It asks whether each edge of that graph matches an actual solution of the system that joins the two equilibria, and which equilibrium the two communities together settle at.

Consider the Lotka–Volterra system on $\mathbb R^n_{\ge 0}$ for the densities $u(t) = (u_1(t),\dots,u_n(t))$ at time $t$,

$$\dot u_i = u_i\Bigl(b_i + \sum_{j=1}^n a_{ij} u_j\Bigr), \qquad i = 1,\dots,n,$$

with $b = (b_i) \in \mathbb R^n$ and $A = (a_{ij})$ **Volterra–Lyapunov stable**: there is a positive diagonal matrix $D$ such that $DA + A^{\mathsf T} D$ is negative definite. Then every principal submatrix of $A$ is Volterra–Lyapunov stable, solutions exist globally and depend continuously on data, and for every $b$ there is a unique globally asymptotically stable stationary point (GASS) in $\mathbb R^n_{\ge 0}$; the same holds for the restriction to any face of the orthant. For $J \subseteq \{1,\dots,n\}$, the **system restricted to $J$** is the system on the face $\{u \in \mathbb R^n_{\ge 0} : u_i = 0 \text{ for } i \notin J\}$, that is, the Lotka–Volterra system of the species in $J$ alone, with the coefficients $b_i$ and $a_{ij}$ for $i, j \in J$. Its unique GASS is the **GASS of the system restricted to $J$**.

A set $I \subseteq \{1,\dots,n\}$ is an **admissible community** if there is an equilibrium $u^*$ with $u^*_i > 0 \iff i \in I$ (it is unique, and it is called the **equilibrium of $I$**); $\mathcal E$ denotes the family of admissible communities. For $I \in \mathcal E$ with equilibrium $u^*$, the **invasion rate** of species $j$ into $I$ is

$$r_j(I) = b_j + \sum_{k \in I} a_{jk} u^*_k, \qquad j = 1,\dots,n$$

(so $r_j(\emptyset) = b_j$ and $r_j(I) = 0$ for $j \in I$). The **invasion graph** has the vertex set $\mathcal E$ and an edge $I_1 \to I_2$ between $I_1, I_2 \in \mathcal E$ iff $r_j(I_1) > 0$ for all $j \in I_2 \setminus I_1$ and $r_j(I_2) < 0$ for all $j \in I_1 \setminus I_2$. A **heteroclinic connection** from $I_1$ to $I_2$ is a solution that tends to the equilibrium of $I_1$ as $t \to -\infty$ and to the equilibrium of $I_2$ as $t \to +\infty$.

**Theorem.** If the invasion graph has an edge $I_1 \to I_2$, then the equilibrium of $I_2$ is the GASS of the system restricted to $I_1 \cup I_2$, and a heteroclinic connection from $I_1$ to $I_2$ exists.

## Expansion

Apply the result that invasion leads to the GASS of the enlarged community with $J = I_1 \cup I_2$: because $r_j(I_1) > 0$ on $J \setminus I_1 = I_2 \setminus I_1$, a solution runs from the equilibrium of $I_1$ to the GASS of $J$. If the GASS of $J$ were not the equilibrium $u^k$ of $I_2$, the conditions $r_j(I_2) < 0$ on $I_1 \setminus I_2$ together with stability inside the face make $u^k$ hyperbolic and locally attracting in the face of $J$, contradicting global attraction to a different point.

## Sources

- P. Almaraz, P. Kalita, J. A. Langa, F. Soler-Toscano, "Structural stability of invasion graphs for Lotka–Volterra systems", *Journal of Mathematical Biology* (2024), Corollary 22 and Theorem 23, <https://doi.org/10.1007/s00285-024-02087-8> (PMC11023985).
