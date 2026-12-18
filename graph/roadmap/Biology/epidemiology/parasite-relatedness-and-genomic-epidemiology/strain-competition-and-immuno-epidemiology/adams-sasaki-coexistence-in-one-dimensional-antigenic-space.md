# Adams–Sasaki cross-immunity, invasion and coexistence in one-dimensional antigenic space

A mutant strain at antigenic distance $d$ from a resident strain invades the resident's endemic equilibrium exactly when its reproduction number, applied to hosts that are naive or only partially protected by cross-immunity $c(d)$, exceeds one; mutual invasibility then gives coexistence.

Let hosts have per-capita turnover $\mu>0$ and let the resident strain have transmission $\beta_r>0$, recovery $\gamma_r>0$ and $R_r=\beta_r/(\gamma_r+\mu)>1$, so its endemic equilibrium has susceptible fraction $1/R_r$ and recovered fraction $\rho_r=\frac{\gamma_r}{\gamma_r+\mu}(1-1/R_r)$. A mutant at antigenic distance $d\ge 0$ has transmission $\beta_m>0$, recovery $\gamma_m>0$, $R_m=\beta_m/(\gamma_m+\mu)$, and infects resident-recovered hosts with reduced susceptibility $1-c(d)$, where $c:[0,\infty)\to[0,1]$ is nonincreasing with $c(0)=1$.

**Theorem (Adams and Sasaki, 2007).** Under the hypotheses above, the mutant's invasion growth rate at the resident equilibrium is $(\gamma_m+\mu)(\mathcal{R}_m(d)-1)$, so the mutant invades if and only if

$$
\mathcal{R}_m(d)=R_m\left(\frac{1}{R_r}+\bigl(1-c(d)\bigr)\rho_r\right)>1 .
$$

In particular, when $R_m=R_r$ the mutant invades for every $d$ with $c(d)<1$, and $\mathcal{R}_m(d)$ is nondecreasing in $d$; resident and mutant coexist stably when each invades the other, which requires sufficient antigenic separation.

## Depends on

None.

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. SIR model with distance-dependent partial cross-immunity in a one-dimensional antigenic space.
2. Resident endemic equilibrium and the linearized mutant equation giving the invasion number $\mathcal{R}_m(d)$.
3. Mutual invasibility, the coexistence equilibrium, and repeated invasions in antigenic space.

## Sources

- [B. Adams and A. Sasaki, *Cross-immunity, invasion and coexistence of pathogen strains in epidemiological models with one-dimensional antigenic space*, Mathematical Biosciences 210 (2007), 680-699](https://doi.org/10.1016/j.mbs.2007.08.001)
