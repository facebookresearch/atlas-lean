# Visit-and-return metapopulation SIR model

Let the regions form a finite nonempty set, and let $X_{ij}$ ($X\in\{S,I,R\}$) be the number of residents of region $j$ currently present in region $i$, with $X_{ii}$ the residents at home and $N_{ij}=S_{ij}+I_{ij}+R_{ij}$. Let the transmission rates $\beta_i$, leaving rates $l_{ij}$, and return rate $r$ be nonnegative, and let $\nu_i, \mu, \delta, \gamma \in \mathbb{R}$ with $\kappa=\gamma+\mu+\delta>0$ (no separate nonnegativity on $\nu_i, \mu, \delta, \gamma$ is needed). Residents of $j$ leave home for region $i$ at per-capita rate $l_{ij}$, visitors return home at rate $r$, and transmission in region $i$ is frequency-dependent on everyone present there:

$$
\begin{aligned}
\dot S_{ii}&=\nu_i-\beta_iS_{ii}\frac{\sum_k I_{ik}}{\sum_k N_{ik}}-S_{ii}\sum_{k\ne i} l_{ki}+r\sum_{k\ne i} S_{ki}-\mu S_{ii},\\
\dot S_{ij}&=-\beta_iS_{ij}\frac{\sum_k I_{ik}}{\sum_k N_{ik}}+l_{ij}S_{jj}-rS_{ij}-\mu S_{ij},\\
\dot I_{ii}&=\beta_iS_{ii}\frac{\sum_k I_{ik}}{\sum_k N_{ik}}-\gamma I_{ii}-I_{ii}\sum_{k\ne i} l_{ki}+r\sum_{k\ne i} I_{ki}-(\mu+\delta)I_{ii},\\
\dot I_{ij}&=\beta_iS_{ij}\frac{\sum_k I_{ik}}{\sum_k N_{ik}}-\gamma I_{ij}+l_{ij}I_{jj}-rI_{ij}-(\mu+\delta)I_{ij},\\
\dot R_{ii}&=\gamma I_{ii}-R_{ii}\sum_{k\ne i} l_{ki}+r\sum_{k\ne i} R_{ki}-(\mu+\delta)R_{ii},\\
\dot R_{ij}&=\gamma I_{ij}+l_{ij}R_{jj}-rR_{ij}-(\mu+\delta)R_{ij},
\end{aligned}
$$

where $i\ne j$ in the equations for $S_{ij}$, $I_{ij}$ and $R_{ij}$.

Let $S^*$ be a disease-free state with $S^*_{ij}\ge 0$, and positive local totals $\sum_k S^*_{ik}>0$ for every region $i$ (no separate susceptible-stationarity equation is needed for the infected linearization and $R_0$ identities). Let $F$ be the block-diagonal matrix, indexed by (location, residence) pairs, with one block $F_i$ for each region $i$ whose entries are $(F_i)_{jk}=\beta_iS^*_{ij}/\sum_q S^*_{iq}$ for all $j$ and $k$, so that every column of $F_i$ is the same vector. Let $V$ be the matrix with the same indexing whose diagonal entries are $\kappa+\sum_{k\ne j} l_{kj}$ at a home compartment $(j,j)$ and $\kappa+r$ at a visitor compartment $(i,j)$ with $i\ne j$, with the entry $-l_{ij}$ in row $(i,j)$ and column $(j,j)$, the entry $-r$ in row $(j,j)$ and column $(i,j)$ for $i\ne j$, and zeros elsewhere. Then:

1. The derivative at $I=0$ of the infected right-hand sides, with $S=S^*$ and $R=0$, is $F-V$.
2. Each block $F_i$ has rank at most one, and rank exactly one when its column vector is nonzero.
3. $F$ is entrywise nonnegative.
4. Every column of $V$ sums to $\kappa$, and $V$ is a nonsingular M-matrix; it is invertible and its inverse is entrywise nonnegative.
5. The next-generation reproduction number of the model is $R_0=\rho(FV^{-1})$, where $\rho$ is the spectral radius.
6. With no travel ($l_{ij}=0$ for $i\ne j$, and $r=0$) and uniform transmission ($\beta_i=\beta_0$ for every $i$), $R_0=\beta_0/\kappa$.
7. With no travel ($l_{ij}=0$ for all $i$ and $j$, and $r=0$) and uniform transmission $\beta_0$, every state with no visitors, with $s_a$ susceptibles, $y_a$ infectives and $z_a$ removed at home in each region $a$, satisfies the regional frequency-dependent SIR equations

    $$\dot s_a=\nu_a-\beta_0s_a\frac{y_a}{s_a+y_a+z_a}-\mu s_a,\qquad \dot y_a=\beta_0s_a\frac{y_a}{s_a+y_a+z_a}-\gamma y_a-(\mu+\delta)y_a,\qquad \dot z_a=\gamma y_a-(\mu+\delta)z_a,$$

    (a quotient with denominator $0$ read as $0$), with zero right-hand sides in every visitor compartment.

## Remarks

**The source's claims beyond the statement above.** Isdory, Mureithi and Sumpter, Methods, after Theorem 1: the basic reproduction number depends on the travel rates and on the demographic and epidemic parameters. Abstract: movement between regions seems to have little overall effect on how much Kenya's HIV caseload grows; what matters most is that it carries infection from areas where it is common to areas of low prevalence, slightly raising HIV incidence where prevalence starts low and slightly lowering it where prevalence starts high.

Isdory, Mureithi and Sumpter (2015) assume nonnegative $\nu_i, \mu, \delta, \gamma$ and susceptible stationarity; the general statement without those assumptions is derived here.

## Sources

- A. Isdory, E. W. Mureithi, D. J. T. Sumpter, "The impact of human mobility on HIV transmission in Kenya", *PLoS ONE* 10 (2015) e0142805. <https://doi.org/10.1371/journal.pone.0142805>. PMCID: PMC4657931. (Eqs. (1)–(8), Theorem 1.)
