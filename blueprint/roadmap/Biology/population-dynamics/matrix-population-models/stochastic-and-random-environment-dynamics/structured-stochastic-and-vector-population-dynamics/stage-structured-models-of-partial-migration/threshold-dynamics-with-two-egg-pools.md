# Threshold dynamics with two egg pools

This page concerns a density-dependent model of a partially migrating population with two egg pools, one for future migrants and one for future residents, into which both types lay fixed fractions of their eggs. It asks how the reproduction number of the linearization at the origin decides between extinction and persistence.

**Nonlinear coupled model.** Migrants have $n$ stages and residents $m$ stages. Let $u_i(t)$ be the number of migrants in stage $i$ ($1 \le i \le n$, with $u_1$ the migrant egg pool) and $v_j(t)$ the number of residents in stage $j$ ($1 \le j \le m$, with $v_1$ the resident egg pool) at time $t$. Let $f^s_i$ and $f^r_j$ be the migrant and resident fecundities, and let $t^s_i(x)$ ($1 \le i \le n$) and $t^r_j(x)$ ($1 \le j \le m$) be density-dependent survival probabilities, with $s^s_i(x) := x\,t^s_i(x)$ and $s^r_j(x) := x\,t^r_j(x)$. Migrants put a fraction $\phi_s$ of their eggs into the migrant pool and residents a fraction $\phi_r$ into the resident pool, and the map is

$$u_1(t+1) = \phi_s \sum_{i=2}^{n} f^s_i u_i(t) + (1 - \phi_r)\sum_{j=2}^{m} f^r_j v_j(t), \qquad v_1(t+1) = (1 - \phi_s)\sum_{i=2}^{n} f^s_i u_i(t) + \phi_r \sum_{j=2}^{m} f^r_j v_j(t),$$
$$u_{i+1}(t+1) = s^s_i(u_i(t)) \ \ (1 \le i \le n-2), \qquad u_n(t+1) = s^s_{n-1}(u_{n-1}(t)) + s^s_n(u_n(t)),$$
$$v_{j+1}(t+1) = s^r_j(v_j(t)) \ \ (1 \le j \le m-2), \qquad v_m(t+1) = s^r_{m-1}(v_{m-1}(t)) + s^r_m(v_m(t)).$$

Assume for the migrants and for the residents: (A1) each $t^s_i$ and $t^r_j$ is in $C^1(\mathbb{R}_+)$, takes values in $(0,1]$ and is strictly decreasing; (A2) each $s^s_i$ and $s^r_j$ is strictly increasing and bounded; (A3) all fecundities are $\ge 0$, and $f^s_n > 0$, $f^r_m > 0$ (Beverton–Holt $t(x) = b/(1 + c x)$ with $0 < b \le 1$, $c > 0$ is an example).

**Reproduction numbers.** For a Leslie-type matrix, $R_0 = \rho(F(I - T)^{-1})$, where $\rho$ is the spectral radius and the fecundity part $F$ and transition part $T$ are obtained by setting all survival probabilities to $0$, respectively all fecundities to $0$. Let $R^s_0$ and $R^r_0$ be the reproduction numbers of the linearizations at the origin (survival probabilities $t^s_i(0)$, $t^r_j(0)$) of the isolated migrant and resident models. The reproduction number of the coupled model's linearization at the origin is

$$R^{c2}_0(\phi_s,\phi_r) = \rho\begin{pmatrix}\phi_s R^s_0 & (1 - \phi_r)R^r_0\\ (1 - \phi_s)R^s_0 & \phi_r R^r_0\end{pmatrix} = \frac{\phi_s R^s_0 + \phi_r R^r_0 + \sqrt{(\phi_s R^s_0 + \phi_r R^r_0)^2 - 4R^s_0 R^r_0(\phi_s + \phi_r - 1)}}{2}.$$

**Theorem.** If every $s^s_i$ and every $s^r_j$ is strongly sublinear on $\mathbb{R}_+$ ($\lambda s(x) < s(\lambda x)$ for $0 < \lambda < 1$, $x > 0$), then for the two-egg-pool coupled model with $0 < \phi_s, \phi_r < 1$, with $R^{c2}_0$ the reproduction number of the linearization at the origin: if $R^{c2}_0 < 1$ the origin is the only fixed point and is globally asymptotically stable; if $R^{c2}_0 > 1$ there is a unique positive fixed point, which is locally stable and attracts every nonzero orbit.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../../../epidemiology/reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Threshold dynamics of an isolated stage model](threshold-dynamics-of-an-isolated-stage-model.md)

## Expansion

The result follows from the cone limit-set trichotomy for monotone maps: if a continuous monotone map $F$ on $\mathbb{R}^n_+$ has an iterate $F^r$ that is strongly sublinear, strongly positive on nonzero points and order compact, then either all orbits are unbounded, or all converge to $0$, or there is a unique positive fixed point attracting all nonzero orbits. Bounded $s_i$ rules out unboundedness and the sign of $R_0 - 1$ (stability of the origin) selects between the other two alternatives.

## Sources

- Anushaya Mohapatra, Haley A. Ohms, David A. Lytle, Patrick De Leenheer, "Population models with partial migration", Journal of Difference Equations and Applications 22 (2016), 316–329, <https://doi.org/10.1080/10236198.2015.1091451>. Published version of arXiv:1510.00840, cited next; locators there refer to the arXiv version.
- Anushaya Mohapatra, Haley A. Ohms, David A. Lytle, Patrick De Leenheer, "Population models with partial migration", arXiv (2015). Theorem 3.8 (Section 3.4). <https://doi.org/10.48550/arXiv.1510.00840>
