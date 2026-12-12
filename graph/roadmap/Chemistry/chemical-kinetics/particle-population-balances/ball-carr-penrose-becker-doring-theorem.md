# Ball–Carr–Penrose global existence, mass conservation and condensation theorem for Becker–Döring equations

The Becker–Döring cluster equations have global density-conserving solutions; below the critical density $\rho_s$ they converge strongly to the equilibrium of the same density, and above it they converge only weakly to the critical equilibrium, the excess $\rho-\rho_s$ escaping into ever larger clusters.

For $r\ge1$ let $c_r(t)\ge0$ be the concentration of clusters of $r$ monomers, with aggregation and fragmentation rates $a_r>0$, $b_{r+1}>0$. The Becker–Döring equations are

$$\dot c_1=-J_1-\sum_{r\ge1}J_r,\qquad\dot c_r=J_{r-1}-J_r\quad(r\ge2),\qquad J_r=a_rc_1c_r-b_{r+1}c_{r+1}.$$

Let $X$ be the Banach space of real sequences with $\|c\|=\sum_{r\ge1}r|c_r|<\infty$ and $X^+$ its nonnegative cone; the density is $\rho(c)=\sum_rrc_r$. A solution on $[0,T)$ is a map $c:[0,T)\to X^+$ with $\sup_{t}\|c(t)\|<\infty$ on compact subintervals, each $c_r$ continuous, $\sum_ra_rc_r\in L^1_{\mathrm{loc}}$, satisfying the equations in integrated form. Let $Q_1=1$, $Q_r=\prod_{j=1}^{r-1}a_j/b_{j+1}$; the equilibria are $c^{(z)}_r=Q_rz^r$ for $z\ge0$ with $\rho(z)=\sum_rrQ_rz^r<\infty$.

Hypotheses: (H1) $a_r\le Kr$ and $b_r\le Kr$ for all $r$, some $K>0$; (H2) $a_r=O(r/\ln r)$ and $b_r=O(r/\ln r)$ as $r\to\infty$; (H3) the limit $z_s=\lim_{r\to\infty}Q_r^{-1/r}$ exists in $(0,\infty)$. Put $\rho_s=\sum_rrQ_rz_s^r\in(0,\infty]$.

*Theorem.* (1) Under (H1), for every $c(0)\in X^+$ there is a global solution with $\rho(c(t))=\rho(c(0))$ for all $t\ge0$; if moreover $\sum_rr^2c_r(0)<\infty$, it is the only solution. (2) Assume (H1)–(H3), $c(0)\in X^+$ with density $\rho=\rho(c(0))>0$, and let $c$ be a density-conserving solution. If $\rho\le\rho_s$, then $\|c(t)-c^{(z)}\|\to0$ as $t\to\infty$, where $z\in(0,z_s]$ is the unique value with $\rho(z)=\rho$. If $\rho_s<\rho<\infty$, then $c_r(t)\to Q_rz_s^r$ for every $r\ge1$, but $\rho(c^{(z_s)})=\rho_s<\rho=\rho(c(t))$ for all $t$, so the convergence is not in norm: the mass $\rho-\rho_s$ is carried by clusters of size tending to infinity.

## Context

Graduate kinetics and applied analysis. The Becker–Döring model is the basic mean-field theory of nucleation; the theorem makes precise the dichotomy between relaxation to a dilute equilibrium and condensation. The value $\rho=\rho_s$ belongs to the strongly convergent case; when $\rho_s=\infty$ every density is subcritical.

## Depends on

None.

## Proof depends on

- [Mass conservation in a finite aggregation-breakage model](mass-conservation-in-a-finite-aggregation-breakage-model.md)

## Expansion

Existence: truncate to clusters of size at most $N$, where the finite system conserves $\sum_{r\le N}rc_r$ exactly, derive uniform bounds and tail estimates from (H1), and pass to the limit; uniqueness uses a Gronwall estimate in the weighted norm with the second moment. Asymptotics: the free energy $V(c)=\sum_rc_r(\ln(c_r/(Q_rz_s^r))-1)$ is a Lyapunov function, $\dot V=-\sum_r(a_rc_1c_r-b_{r+1}c_{r+1})\ln\frac{a_rc_1c_r}{b_{r+1}c_{r+1}}\le0$; by (H2) the orbit is weak-* precompact and $V$ is bounded below, LaSalle's principle identifies limit points as equilibria with density at most $\rho$, and a lower-semicontinuity argument fixes the limit as $c^{(z)}$ or $c^{(z_s)}$. Missing prerequisites: the weighted sequence space $X$, truncation and compactness lemmas, and an infinite-dimensional LaSalle invariance principle.

## Sources

- J. M. Ball, J. Carr and O. Penrose, *The Becker–Döring cluster equations: basic properties and asymptotic behaviour of solutions*, Communications in Mathematical Physics 104 (1986), no. 4, 657–692, doi:10.1007/bf01211070.
