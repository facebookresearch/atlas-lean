# Ball–Carr–Penrose global existence, mass conservation and condensation theorem for Becker–Döring equations

The Becker–Döring cluster equations have global density-conserving solutions; below the critical density $\rho_s$ they converge strongly to the equilibrium of the same density, and above it they converge only in the weak-$*$ topology to the critical equilibrium, the excess $\rho-\rho_s$ escaping into ever larger clusters.

For $r\ge1$ let $c_r(t)\ge0$ be the concentration of clusters of $r$ monomers, with aggregation and fragmentation rates $a_r>0$, $b_{r+1}>0$. The Becker–Döring equations are

$$\dot c_1=-J_1-\sum_{r\ge1}J_r,\qquad\dot c_r=J_{r-1}-J_r\quad(r\ge2),\qquad J_r=a_rc_1c_r-b_{r+1}c_{r+1}.$$

Let $X$ be the Banach space of real sequences with $\|c\|=\sum_{r\ge1}r|c_r|<\infty$ and $X^+$ its nonnegative cone; the density is $\rho(c)=\sum_rrc_r$. A solution on $[0,T)$ is a map $c:[0,T)\to X^+$ with $\sup_{t}\|c(t)\|<\infty$ on compact subintervals, each $c_r$ continuous, $\sum_ra_rc_r\in L^1_{\mathrm{loc}}$, satisfying the equations in integrated form. Let $Q_1=1$, $Q_r=\prod_{j=1}^{r-1}a_j/b_{j+1}$. The finite-density profiles with all fluxes $J_r$ equal to zero are $c^{(z)}_r=Q_rz^r$ for $z\ge0$ with $\rho(z)=\sum_rrQ_rz^r<\infty$. Such a profile is a stationary solution in the above sense (an *equilibrium*) exactly when $\sum_ra_rQ_rz^r<\infty$, which follows from finite density if $a_r=O(r)$. Every stationary solution has this form: its flux $J_r$ does not depend on $r$, and it is zero because $\sum_rJ_r$ converges.

*Theorem.* (1) (Existence, uniqueness and density conservation.) Under the growth hypotheses of Ball, Carr and Penrose on the rates $a_r,b_r$, solutions exist globally for initial data in $X^+$, are unique for initial data in the class they specify, and conserve the density: $\rho(c(t))=\rho(c(0))$ for all $t\ge0$. (2) (Asymptotic behavior.) Under their hypotheses for a model of a quenched binary alloy, which include that the limit $z_s=\lim_{r\to\infty}Q_r^{-1/r}$ exists in $(0,\infty)$, put $\rho_s=\sum_rrQ_rz_s^r\in(0,\infty]$. For rapidly decaying initial data of density $\rho_0=\rho(c(0))$ (in the sense they specify): if $\rho_0\le\rho_s$, then $c(t)\to c^{(z)}$ strongly in $X$ as $t\to\infty$, where $z\in[0,z_s]$ is the unique value with $\rho(c^{(z)})=\rho_0$; if $\rho_0>\rho_s$, then $c(t)\to c^{(z_s)}$ weak-$*$ in $X$, in particular $c_r(t)\to Q_rz_s^r$ for every $r\ge1$, while $\rho(c^{(z_s)})=\rho_s<\rho_0=\rho(c(t))$ for all $t$, so the convergence is not in norm: the excess density $\rho_0-\rho_s$ corresponds to the formation of larger and larger clusters (condensation).

## Context

Graduate kinetics and applied analysis. The Becker–Döring model is the basic mean-field theory of nucleation; the theorem makes precise the dichotomy between relaxation to a dilute equilibrium and condensation. The value $\rho_0=\rho_s$ belongs to the strongly convergent case; when $\rho_s=\infty$ every density is subcritical.

## Depends on

None.

## Proof depends on

- [Mass conservation in a finite aggregation-breakage model](mass-conservation-in-a-finite-aggregation-breakage-model.md)

## Expansion

Existence: truncate to clusters of size at most $N$, where the finite system conserves $\sum_{r\le N}rc_r$ exactly, derive uniform bounds and tail estimates from the growth hypotheses, and pass to the limit; uniqueness uses a Gronwall estimate in a weighted norm. Asymptotics: the main tools are a Lyapunov function with good continuity properties, obtained from the free energy $\sum_rc_r(\ln(c_r/Q_r)-1)$ by adding a multiple of the density, and a maximum principle for solutions. A good expansion copies the exact hypotheses on $a_r$, $b_r$ and the initial data into separate statements for existence, uniqueness, density conservation and the two asymptotic regimes, and adds planned pages for the weighted sequence space $X$, the truncated systems and an infinite-dimensional LaSalle invariance principle.

## Sources

- J. M. Ball, J. Carr and O. Penrose, *The Becker–Döring cluster equations: basic properties and asymptotic behaviour of solutions*, Communications in Mathematical Physics 104 (1986), no. 4, 657–692, doi:10.1007/bf01211070.
