# Urban–satellite SIR: localization of R0

This page concerns an SIR metapopulation model in which a large urban centre with standard incidence exchanges individuals with smaller satellite cities with mass-action incidence. It compares the basic reproduction number $\mathcal{R}_0$ of the coupled system with the reproduction numbers of the cities taken in isolation.

**Model.** An urban centre $W$ and satellite cities $1, \dots, n$ host SIR dynamics with births $b_x$, common death rate $d$ and recovery rate $\gamma$. Because of their population sizes, the urban centre has standard incidence $\beta_W S_W I_W / N_W$ and each satellite mass-action incidence $\beta_i S_i I_i$. Individuals move from $W$ to city $i$ at rate $m_{iW}$ and back at rate $m_{Wi}$, independently of disease status:

$$I_W' = \frac{\beta_W S_W I_W}{N_W} - (\gamma + d) I_W + \sum_{i=1}^{n} \bigl(m_{Wi} I_i - m_{iW} I_W\bigr), \qquad I_i' = \beta_i S_i I_i - (\gamma + d) I_i + m_{iW} I_W - m_{Wi} I_i ,$$

and analogously for $S$ and $R$. Here $x \in \{W, 1, \dots, n\}$ indexes the cities, $S_x$, $I_x$ and $R_x$ are the numbers of susceptible, infectious and recovered individuals in city $x$, $N_x = S_x + I_x + R_x$ is its total population, $\beta_x$ is its transmission coefficient, $b_x$ is its constant birth rate, and $d$ and $\gamma$ are the per capita death and recovery rates.

Let $M$ be the movement matrix (off-diagonal entries $m_{Wi}$ in row $W$ and $m_{iW}$ in row $i$, column sums zero): its entries are $M_{Wi} = m_{Wi}$, $M_{iW} = m_{iW}$, $M_{WW} = -\sum_{i=1}^{n} m_{iW}$, $M_{ii} = -m_{Wi}$, and $0$ between distinct satellite cities. Write $I$ for the $(n+1) \times (n+1)$ identity matrix, $b = (b_W, b_1, \dots, b_n)^T$, and $v \gg 0$ when every entry of a vector or matrix $v$ is positive. Throughout, all $m_{iW}, m_{Wi} > 0$. Then $M$ is irreducible, $-(M - cI)$ is a nonsingular M-matrix with $-(M - cI)^{-1} \gg 0$ for every $c > 0$, and the city populations $(N_W, N_1, \dots, N_n)^T$ converge to $N^* = (N_W^*, N_1^*, \dots, N_n^*)^T = -(M - dI)^{-1} b \gg 0$. The disease-free equilibrium is the equilibrium with $I_x = R_x = 0$ and $S_x = N_x^*$ for every city $x$.

**Next-generation matrices.** At the disease-free equilibrium,

$$F = \operatorname{diag}\bigl(\beta_W,\ \beta_1 N_1^*, \dots, \beta_n N_n^*\bigr), \qquad V = (\gamma + d) I - M, \qquad \mathcal{R}_0 = \rho(F V^{-1}),$$

where $\rho$ denotes the spectral radius.

**Proposition.** Let $\mathcal{R}_0^W = \beta_W/(\gamma + d)$ and $\mathcal{R}_0^i = \beta_i N_i^{**}/(\gamma + d)$ be the reproduction numbers of the isolated cities, with $N_i^{**} = b_i/d$ the isolated equilibrium population. If $N_i^* = N_i^{**}$ for all $i$, then

$$\min\{\mathcal{R}_0^W, \mathcal{R}_0^1, \dots, \mathcal{R}_0^n\} \le \mathcal{R}_0 \le \max\{\mathcal{R}_0^W, \mathcal{R}_0^1, \dots, \mathcal{R}_0^n\}.$$

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Nonsingular M-matrix](../../../../../LinearAlgebra/special-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/is-nonsingular-mmatrix.md)

## Proof depends on

None.

## Expansion

Here $\mathbf{1}$ is the all-ones vector, and $\mathcal{R}_0 = \rho(V^{-1}F)$ because $V^{-1}F$ has the same spectrum as $FV^{-1}$. For the localization, every column sum of $V$ equals $\gamma + d$, so $\mathbf{1}^{T} V^{-1} F$ is exactly the vector of isolated-city reproduction numbers, and the spectral radius of a nonnegative matrix lies between its smallest and largest column sums. Mobility therefore averages local transmission: under this population condition the coupled system is supercritical whenever every city is, and subcritical whenever every city is.

## Sources

- J. Arino, S. Portet, "Epidemiological implications of mobility between a large urban centre and smaller satellite cities", Journal of Mathematical Biology 71 (2015) 1243-1265, Proposition 3, <https://doi.org/10.1007/s00285-014-0854-z> (PMC7080072).
