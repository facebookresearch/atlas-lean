# Urban–satellite SIR: DFE stability threshold

This page concerns an SIR metapopulation model in which a large urban centre with standard incidence exchanges individuals with smaller satellite cities with mass-action incidence. It asks what the basic reproduction number $\mathcal{R}_0$ of the coupled system says about the stability of its disease-free equilibrium.

**Model.** An urban centre $W$ and satellite cities $1, \dots, n$ host SIR dynamics with births $b_x$, common death rate $d$ and recovery rate $\gamma$. Because of their population sizes, the urban centre has standard incidence $\beta_W S_W I_W / N_W$ and each satellite mass-action incidence $\beta_i S_i I_i$. Individuals move from $W$ to city $i$ at rate $m_{iW}$ and back at rate $m_{Wi}$, independently of disease status:

$$I_W' = \frac{\beta_W S_W I_W}{N_W} - (\gamma + d) I_W + \sum_{i=1}^{n} \bigl(m_{Wi} I_i - m_{iW} I_W\bigr), \qquad I_i' = \beta_i S_i I_i - (\gamma + d) I_i + m_{iW} I_W - m_{Wi} I_i ,$$

and analogously for $S$ and $R$. Here $x \in \{W, 1, \dots, n\}$ indexes the cities, $S_x$, $I_x$ and $R_x$ are the numbers of susceptible, infectious and recovered individuals in city $x$, $N_x = S_x + I_x + R_x$ is its total population, $\beta_x$ is its transmission coefficient, $b_x$ is its constant birth rate, and $d$ and $\gamma$ are the per capita death and recovery rates.

Let $M$ be the movement matrix (off-diagonal entries $m_{Wi}$ in row $W$ and $m_{iW}$ in row $i$, column sums zero): its entries are $M_{Wi} = m_{Wi}$, $M_{iW} = m_{iW}$, $M_{WW} = -\sum_{i=1}^{n} m_{iW}$, $M_{ii} = -m_{Wi}$, and $0$ between distinct satellite cities. Write $I$ for the $(n+1) \times (n+1)$ identity matrix, $b = (b_W, b_1, \dots, b_n)^T$, and $v \gg 0$ when every entry of a vector or matrix $v$ is positive. If all $m_{iW}, m_{Wi} > 0$, then $M$ is irreducible, $-(M - cI)$ is a nonsingular M-matrix with $-(M - cI)^{-1} \gg 0$ for every $c > 0$, and the city populations $(N_W, N_1, \dots, N_n)^T$ converge to $N^* = (N_W^*, N_1^*, \dots, N_n^*)^T = -(M - dI)^{-1} b \gg 0$. The disease-free equilibrium is the equilibrium with $I_x = R_x = 0$ and $S_x = N_x^*$ for every city $x$.

**Next-generation matrices.** At the disease-free equilibrium,

$$F = \operatorname{diag}\bigl(\beta_W,\ \beta_1 N_1^*, \dots, \beta_n N_n^*\bigr), \qquad V = (\gamma + d) I - M, \qquad \mathcal{R}_0 = \rho(F V^{-1}),$$

where $\rho$ denotes the spectral radius.

**Theorem.** Assume all $m_{iW}, m_{Wi} > 0$, so that $M$ is irreducible. If $\mathcal{R}_0 \le 1$, the disease-free equilibrium is globally asymptotically stable in the positively invariant set $\Gamma = \{(S_W, I_W, S_1, I_1, \dots, S_n, I_n) \in \mathbb R_{\ge 0}^{2n+2} : S_W + I_W + \sum_i (S_i + I_i) \le \sum_x b_x/d,\ S_x \le N_x^* \text{ for all } x\}$; if $\mathcal{R}_0 > 1$, it is unstable.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Nonsingular M-matrix](../../../../../LinearAlgebra/special-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/is-nonsingular-mmatrix.md)
- [Unstable mode of the infected subsystem exactly when $R_0 > 1$](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/exists-re-pos-iff-one-lt-r0.md)

## Proof depends on

- [LaSalle's invariance principle](../../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

Global stability uses a Lyapunov function built from the Perron vector. In $L$ and $L'$ below, the last factor $I$ denotes the column vector $(I_W, I_1, \dots, I_n)^T$ of infectious numbers. Since $V$ is an irreducible M-matrix, $V^{-1} \gg 0$ and $V^{-1}F \gg 0$ is primitive, with the same spectrum as $FV^{-1}$; let $w \gg 0$ be its left Perron vector, $w V^{-1} F = \mathcal{R}_0 w$, equivalently $w F^{-1} V = \mathcal{R}_0^{-1} w$. With $L = w F^{-1} I$ (that is, weights $w_W/\beta_W$ and $w_i/(\beta_i N_i^*)$), the bounds $S_W \le N_W$ and $S_i \le N_i^*$ in the limiting region give

$$L' \le w F^{-1}(F - V) I = \bigl(1 - \mathcal{R}_0^{-1}\bigr)\, w\, I \le 0 \quad (\mathcal{R}_0 \le 1),$$

and LaSalle's principle finishes the argument.

## Sources

- J. Arino, S. Portet, "Epidemiological implications of mobility between a large urban centre and smaller satellite cities", Journal of Mathematical Biology 71 (2015) 1243-1265, Theorem 1, <https://doi.org/10.1007/s00285-014-0854-z> (PMC7080072).
- M. Y. Li, Z. Shuai, "Global stability of an epidemic model in a patchy environment", Canadian Applied Mathematics Quarterly 17 (2009) 175-187, Theorem 3.1.
