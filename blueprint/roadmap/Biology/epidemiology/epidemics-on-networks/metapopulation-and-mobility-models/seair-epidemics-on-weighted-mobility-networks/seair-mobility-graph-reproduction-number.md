# SEAIR mobility-graph reproduction number

This page defines the basic reproduction number of an SEAIR epidemic model on a weighted graph of cities linked by travel, in which infection can also happen during travel. It answers how the next-generation method expresses that number through infections acquired within cities and infections acquired in transit.

**Model.** Cities form the vertex set $V = \{1, \dots, n\}$ of a graph with mobility weights $\omega(x,y) \ge 0$ (flow from city $y$ to city $x$, $\omega(x,x) = 0$), adjacency matrix $M = (\omega_{ij})$ with $\omega_{ij} = \omega(i,j)$, discrete Laplacian and travel-contact operator

$$\Delta_\omega f(x) = \sum_{y \sim x}\big(\omega(x,y) f(y) - \omega(y,x) f(x)\big), \qquad \nabla_\omega f(x) = \sum_{y \sim x}\omega(x,y) f(y),$$

where $y \sim x$ means that cities $x$ and $y$ are adjacent, that is $\omega(x,y) > 0$. In each city susceptible ($S$), exposed ($E$), asymptomatic ($A$), symptomatic ($I$) and removed ($R$) individuals evolve with transmission rate $\beta$, relative infectiousness $\xi$ of asymptomatics, incubation rate $\sigma$, symptomatic fraction $\theta$, removal rates $\gamma_A, \gamma_I$, a fraction $\varepsilon$ of symptomatics able to travel, and an elevated in-transit transmission rate $\beta^* = k\beta$:

$$\partial_t S - \Delta_\omega S + \beta^*\nabla_\omega(\varepsilon I + \xi A) = -\beta S\frac{I + \xi A}{N}, \qquad \partial_t E - \Delta_\omega E - \beta^*\nabla_\omega(\varepsilon I + \xi A) = \beta S \frac{I + \xi A}{N} - \sigma E,$$

$$\partial_t A - \Delta_\omega A = (1-\theta)\sigma E - \gamma_A A, \qquad \partial_t I - \varepsilon\Delta_\omega I = \theta\sigma E - \gamma_I I, \qquad \partial_t R - \Delta_\omega R = \gamma_A A + \gamma_I I,$$

where $N = S + E + A + I + R$ is the total population of a city. Assume time-independent parameters and balanced travel at the disease-free equilibrium $(N^*, 0, 0, 0, 0)$: $\omega(y,x)N^*(x) = \omega(x,y)N^*(y)$.

**Notation.** $\rho$ denotes the spectral radius and $I_n$ the $n \times n$ identity matrix. The infected compartments are $E$, $A$ and $I$; $F$ is the Jacobian at the disease-free equilibrium of the new infections in them and $V$ the Jacobian of the other transitions between them:

$$F = \begin{pmatrix} 0 & F_{12} & F_{13} \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}, \qquad V = \begin{pmatrix} V_{11} & 0 & 0 \\ -V_{21} & V_{22} & 0 \\ -V_{31} & 0 & V_{33} \end{pmatrix},$$

with $F_{12} = \beta\xi I_n + \beta^*\xi M$, $F_{13} = \beta I_n + \beta^*\varepsilon M$, $V_{21} = (1-\theta)\sigma I_n$, $V_{31} = \theta\sigma I_n$ and, with $D_\omega = \operatorname{diag}\big(\sum_j \omega_{ji}\big)$,

$$V_{11} = \sigma I_n + D_\omega - M, \qquad V_{22} = \gamma_A I_n + D_\omega - M, \qquad V_{33} = \gamma_I I_n + \varepsilon(D_\omega - M).$$

Let

$$K_{\mathrm{loc}} = \beta\sigma\big(\xi(1-\theta)V_{22}^{-1}V_{11}^{-1} + \theta V_{33}^{-1}V_{11}^{-1}\big), \qquad K_{\mathrm{tr}} = \beta^*\sigma\big(\xi(1-\theta)MV_{22}^{-1}V_{11}^{-1} + \theta\varepsilon MV_{33}^{-1}V_{11}^{-1}\big).$$

**Definition.** Under the assumptions above, the next-generation method gives $R_0 = \rho(FV^{-1}) = \rho(K_{\mathrm{loc}} + K_{\mathrm{tr}})$, with $K_{\mathrm{loc}}$ counting infections within cities and $K_{\mathrm{tr}}$ infections acquired while travelling. The spectral radius is taken of the sum: in general $\rho(K_{\mathrm{loc}} + K_{\mathrm{tr}}) \ne \rho(K_{\mathrm{loc}}) + \rho(K_{\mathrm{tr}})$. Without mobility ($M = 0$), $R_0 = \beta\big(\xi(1-\theta)/\gamma_A + \theta/\gamma_I\big)$.

## Expansion

Each $V_{ii}$ is a Z-matrix with positive column sums ($\sigma$, $\gamma_A$, $\gamma_I$, since the columns of $D_\omega - M$ sum to $0$), so it is a nonsingular M-matrix with $V_{ii}^{-1} \ge 0$ entrywise (positive when $M$ is irreducible; for $M = 0$, $V_{11} = \sigma I_n$ is reducible). Hence $V$ is invertible, with

$$V^{-1} = \begin{pmatrix} V_{11}^{-1} & 0 & 0 \\ V_{22}^{-1}V_{21}V_{11}^{-1} & V_{22}^{-1} & 0 \\ V_{33}^{-1}V_{31}V_{11}^{-1} & 0 & V_{33}^{-1} \end{pmatrix},$$

so $FV^{-1}$ has a single nonzero block row, and its nonzero eigenvalues are those of its first diagonal block $F_{12}V_{22}^{-1}V_{21}V_{11}^{-1} + F_{13}V_{33}^{-1}V_{31}V_{11}^{-1}$. The source states that $R_0 = \rho(FV^{-1})$ is the spectral radius of this block (the first two equalities of its Eq. (3.1)). Since $V_{21}$ and $V_{31}$ are multiples of $I_n$,

$$F_{12}V_{22}^{-1}V_{21}V_{11}^{-1} = \beta\sigma\xi(1-\theta)V_{22}^{-1}V_{11}^{-1} + \beta^*\sigma\xi(1-\theta)MV_{22}^{-1}V_{11}^{-1},$$

$$F_{13}V_{33}^{-1}V_{31}V_{11}^{-1} = \beta\sigma\theta V_{33}^{-1}V_{11}^{-1} + \beta^*\sigma\theta\varepsilon MV_{33}^{-1}V_{11}^{-1},$$

and the sum of the two is $K_{\mathrm{loc}} + K_{\mathrm{tr}}$. The travel matrix $M$ acts after the residence times, on the left, where $F$ puts it. For $M = 0$, also $D_\omega = 0$, so $V_{11} = \sigma I_n$, $V_{22} = \gamma_A I_n$, $V_{33} = \gamma_I I_n$, $K_{\mathrm{tr}} = 0$ and $K_{\mathrm{loc}} = \beta\big(\xi(1-\theta)/\gamma_A + \theta/\gamma_I\big)I_n$. This gives the no-mobility value, which the source also states.

The last equality of the source's Eq. (3.1) is an algebraic error, and this page does not follow it. That equality writes $R_0$ as $\beta\sigma\,\rho\big(\xi(1-\theta)V_{22}^{-1}V_{11}^{-1} + \theta V_{33}^{-1}V_{11}^{-1}\big) + \beta^*\sigma\,\rho\big(\xi(1-\theta)V_{22}^{-1}MV_{11}^{-1} + \theta\varepsilon V_{33}^{-1}MV_{11}^{-1}\big)$. This is a sum of two spectral radii, and it moves $M$ between $V_{22}^{-1}$ (or $V_{33}^{-1}$) and $V_{11}^{-1}$. The spectral radius is not additive, even for nonnegative matrices: for $P = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ and $Q = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$, $\rho(P) = \rho(Q) = 0$ but $\rho(P + Q) = 1$. So that sum is not $\rho(FV^{-1})$ in general. The value derived above is the spectral radius of the single matrix $K_{\mathrm{loc}} + K_{\mathrm{tr}}$. The source's staged reproduction numbers $R_e(t) = R_{intra}(t) + R_{inter}(t)$ use the same split.

The decomposition shows how travel restrictions act: lowering $M$ (and $\varepsilon$) shrinks $K_{\mathrm{tr}}$, while local measures lower $\beta$. Staged response levels make $\beta$, $\omega$ and $\gamma$ piecewise constant in time, which gives stage-wise reproduction numbers.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Sources

- J. Ge, D. He, Z. Lin and H. Zhu, "Four-tier response system and spatial propagation of COVID-19 in China by a network model", arXiv:2008.08152 (2020), Section 3, definition of $R_0 = \rho(FV^{-1})$ and Eq. (3.1), first two equalities, <https://doi.org/10.48550/arXiv.2008.08152>.
