# SEAIR mobility graph: global stability for R0 < 1

This page concerns an SEAIR epidemic model on a weighted graph of cities linked by travel, with constant parameters and balanced travel. It answers whether the infection dies out in every city, from every infected starting state, when the reproduction number of the model is below one.

**Model.** Cities form the vertex set $V = \{1, \dots, n\}$ of a graph with mobility weights $\omega(x,y) \ge 0$ (flow from city $y$ to city $x$, $\omega(x,x) = 0$), adjacency matrix $M = (\omega_{ij})$ with $\omega_{ij} = \omega(i,j)$, discrete Laplacian and travel-contact operator

$$\Delta_\omega f(x) = \sum_{y \sim x}\big(\omega(x,y) f(y) - \omega(y,x) f(x)\big), \qquad \nabla_\omega f(x) = \sum_{y \sim x}\omega(x,y) f(y),$$

where $y \sim x$ means that cities $x$ and $y$ are adjacent, that is $\omega(x,y) > 0$. In each city susceptible ($S$), exposed ($E$), asymptomatic ($A$), symptomatic ($I$) and removed ($R$) individuals evolve with transmission rate $\beta$, relative infectiousness $\xi$ of asymptomatics, incubation rate $\sigma$, symptomatic fraction $\theta$, removal rates $\gamma_A, \gamma_I$, a fraction $\varepsilon$ of symptomatics able to travel, and an elevated in-transit transmission rate $\beta^* = k\beta$:

$$\partial_t S - \Delta_\omega S + \beta^*\nabla_\omega(\varepsilon I + \xi A) = -\beta S\frac{I + \xi A}{N}, \qquad \partial_t E - \Delta_\omega E - \beta^*\nabla_\omega(\varepsilon I + \xi A) = \beta S \frac{I + \xi A}{N} - \sigma E,$$

$$\partial_t A - \Delta_\omega A = (1-\theta)\sigma E - \gamma_A A, \qquad \partial_t I - \varepsilon\Delta_\omega I = \theta\sigma E - \gamma_I I, \qquad \partial_t R - \Delta_\omega R = \gamma_A A + \gamma_I I,$$

where $N = S + E + A + I + R$ is the total population of a city. Assume time-independent parameters and balanced travel at the disease-free equilibrium $(N^*, 0, 0, 0, 0)$, where $N^*(x) > 0$ is the population of city $x$: $\omega(y,x)N^*(x) = \omega(x,y)N^*(y)$. The mobility weights are small when $\omega_{ij} \ll 1$ for all $i, j$.

**Initial data (A1).** At $t = 0$, $S, E, A, I, R \ge 0$ in every city, $\sum_{x \in V}\big(E(x,0) + A(x,0) + I(x,0)\big) > 0$, and $N(x,0) = N^*(x)$ for every city $x$: there is some initial infection, and the initial total population of each city is the equilibrium one.

**Reproduction number.** $R_0$ is the next-generation reproduction number of this model, as in [SEAIR mobility-graph reproduction number](seair-mobility-graph-reproduction-number.md). With $\rho$ the spectral radius, $I_n$ the $n \times n$ identity matrix, $D_\omega = \operatorname{diag}\big(\sum_j \omega_{ji}\big)$ and

$$V_{11} = \sigma I_n + D_\omega - M, \qquad V_{22} = \gamma_A I_n + D_\omega - M, \qquad V_{33} = \gamma_I I_n + \varepsilon(D_\omega - M),$$

it is $R_0 = \rho(K_{\mathrm{loc}} + K_{\mathrm{tr}})$, where

$$K_{\mathrm{loc}} = \beta\sigma\big(\xi(1-\theta)V_{22}^{-1}V_{11}^{-1} + \theta V_{33}^{-1}V_{11}^{-1}\big), \qquad K_{\mathrm{tr}} = \beta^*\sigma\big(\xi(1-\theta)MV_{22}^{-1}V_{11}^{-1} + \theta\varepsilon MV_{33}^{-1}V_{11}^{-1}\big).$$

**Stability in the infected compartments.** The infected compartments are $E$, $A$ and $I$, which are $0$ in every city at the disease-free equilibrium. The disease-free equilibrium is called globally asymptotically stable in the infected compartments when, for the solutions whose initial data satisfy (A1), (i) for every $\eta > 0$ there is $\delta > 0$ such that $\sum_{x}(E + A + I)(x,0) < \delta$ implies $\sum_{x}(E + A + I)(x,t) < \eta$ for all $t \ge 0$, and (ii) $E(x,t)$, $A(x,t)$ and $I(x,t)$ tend to $0$ as $t \to \infty$ in every city $x$.

**Theorem.** Under the assumptions above, if the mobility weights are small or $M$ is irreducible, and $R_0 < 1$, then the disease-free equilibrium is globally asymptotically stable in the infected compartments, for all initial data satisfying (A1).

## Expansion

The source's Theorem 3.1 states, under these hypotheses, that the disease-free equilibrium $(N^*,0,0,0,0)$ of the model with initial condition (A1) is globally asymptotically stable. The source presents this as a modification of an earlier result for a patch model of travel between cities, and it omits the proof. This page reads the stability in the infected compartments, because convergence of the whole state to $(N^*,0,0,0,0)$ cannot hold: the model has no births or deaths. When we sum over cities, the Laplacian terms cancel, so $\frac{d}{dt}\sum_x R(x,t) = \sum_x\big(\gamma_A A + \gamma_I I\big)(x,t) \ge 0$ (with $\gamma_A, \gamma_I > 0$). This is positive as soon as $A$ or $I$ is positive in some city, which (A1) forces at once, because $\sigma E$ feeds $A$ and $I$. So $\sum_x R$ stays bounded away from $0$, and $S$ and $R$ need not tend to $N^*$ and $0$. The disease-free states are also not unique: by balanced travel, $(cN^*,0,0,0,(1-c)N^*)$ is an equilibrium for every $c \in [0,1]$.

Proof sketch. Stack $X = (E, A, I)$ over the cities. The infected equations read $X' = JX - h$, where

$$J = \begin{pmatrix} -V_{11} & \beta\xi I_n + \beta^*\xi M & \beta I_n + \beta^*\varepsilon M \\ (1-\theta)\sigma I_n & -V_{22} & 0 \\ \theta\sigma I_n & 0 & -V_{33} \end{pmatrix}$$

and $h = \big(\beta(1 - S/N)(I + \xi A), 0, 0\big) \ge 0$, because $0 \le S \le N$ for the nonnegative solutions of the model. The off-diagonal entries of $J$ are nonnegative, so $e^{Jt} \ge 0$, and comparison for cooperative linear systems gives $0 \le X(t) \le e^{Jt}X(0)$. Here $J = F - V$ for the next-generation matrices $F \ge 0$ and $V$ (a nonsingular M-matrix) of the reproduction-number page. Also, $\rho(FV^{-1}) < 1$ exactly when every eigenvalue of $F - V$ has negative real part. So there are $C, c > 0$ with $\|e^{Jt}\| \le Ce^{-ct}$, which gives both (i) and (ii). This argument uses neither balanced travel nor small or irreducible weights.

## Depends on

- [SEAIR mobility-graph reproduction number](seair-mobility-graph-reproduction-number.md)

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [SEAIR mobility-graph reproduction number](seair-mobility-graph-reproduction-number.md)

## Sources

- J. Ge, D. He, Z. Lin and H. Zhu, "Four-tier response system and spatial propagation of COVID-19 in China by a network model", arXiv:2008.08152 (2020), Section 3, Theorem 3.1, <https://doi.org/10.48550/arXiv.2008.08152>.
