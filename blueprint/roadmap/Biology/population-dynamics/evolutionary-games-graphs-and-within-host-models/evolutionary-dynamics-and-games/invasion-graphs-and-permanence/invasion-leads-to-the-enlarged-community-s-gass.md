# Invasion leads to the enlarged community's GASS

This page concerns a Volterra–Lyapunov stable Lotka–Volterra system resting at the equilibrium of an admissible community, when some species outside the community have positive invasion rates. It asks where a solution that leaves that equilibrium into the face of the enlarged community ends up.

Consider the Lotka–Volterra system on $\mathbb R^n_{\ge 0}$ for the densities $u(t) = (u_1(t),\dots,u_n(t))$ at time $t$,

$$\dot u_i = u_i\Bigl(b_i + \sum_{j=1}^n a_{ij} u_j\Bigr), \qquad i = 1,\dots,n,$$

with $b = (b_i) \in \mathbb R^n$ and $A = (a_{ij})$ **Volterra–Lyapunov stable**: there is a positive diagonal matrix $D$ such that $DA + A^{\mathsf T} D$ is negative definite. Then every principal submatrix of $A$ is Volterra–Lyapunov stable, solutions exist globally and depend continuously on data, and for every $b$ there is a unique globally asymptotically stable stationary point (GASS) in $\mathbb R^n_{\ge 0}$; the same holds for the restriction to any face of the orthant. For $J \subseteq \{1,\dots,n\}$, the **system restricted to $J$** is the system on the face $\{u \in \mathbb R^n_{\ge 0} : u_i = 0 \text{ for } i \notin J\}$, that is, the Lotka–Volterra system of the species in $J$ alone, with the coefficients $b_i$ and $a_{ij}$ for $i, j \in J$. Its unique GASS is the **GASS of the system restricted to $J$** (the GASS for the community $J$).

A set $I \subseteq \{1,\dots,n\}$ is an **admissible community** if there is an equilibrium $u^*$ with $u^*_i > 0 \iff i \in I$ (it is unique, and it is called the **equilibrium of $I$**); $\mathcal E$ denotes the family of admissible communities. For $I \in \mathcal E$ with equilibrium $u^*$, the **invasion rate** of species $j$ into $I$ is

$$r_j(I) = b_j + \sum_{k \in I} a_{jk} u^*_k, \qquad j = 1,\dots,n$$

(so $r_j(\emptyset) = b_j$ and $r_j(I) = 0$ for $j \in I$). For $j \notin I$ these are exactly the eigenvalues of the linearisation at $u^*$ transverse to the face of $I$, while the eigenvalues within the face have negative real part. A solution runs **from** a point $p$ (as $t \to -\infty$) **to** a point $q$ when it tends to $p$ as $t \to -\infty$ and to $q$ as $t \to +\infty$.

**Theorem.** If $I \in \mathcal E$ and $J \supseteq I$ satisfies $r_j(I) > 0$ for every $j \in J \setminus I$, then there is a solution from the equilibrium of $I$ (as $t \to -\infty$) to the GASS of the system restricted to $J$.

## Expansion

At the equilibrium of $I$, the Jacobian is block triangular: the block on $I$ is $\operatorname{diag}(u^*_I) A_{II}$ (with $u^*_I$ the coordinates of $u^*$ in $I$ and $A_{II}$ the principal submatrix of $A$ on $I$), stable because $A_{II}$ is Volterra–Lyapunov (hence $D$-) stable, and the transverse block is diagonal with entries $r_j(I)$, $j \notin I$. If $r_j(I) > 0$ on $J \setminus I$, the unstable manifold contains points $u^* + \varepsilon(y, \mathbf 1_{J \setminus I}) + O(\varepsilon^2)$ lying in the interior of the face of $J$; on that face the restricted system has a unique GASS, which attracts the orbit.

## Sources

- P. Almaraz, P. Kalita, J. A. Langa, F. Soler-Toscano, "Structural stability of invasion graphs for Lotka–Volterra systems", *Journal of Mathematical Biology* (2024), Theorem 18, <https://doi.org/10.1007/s00285-024-02087-8> (PMC11023985).
