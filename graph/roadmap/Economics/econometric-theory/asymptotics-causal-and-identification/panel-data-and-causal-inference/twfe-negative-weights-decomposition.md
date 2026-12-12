# de Chaisemartin-D'Haultfoeuille TWFE negative-weights decomposition

de Chaisemartin and D'Haultfoeuille showed that under parallel trends the two-way fixed effects coefficient on a binary treatment is a weighted sum of cell average treatment effects whose weights sum to one but can be negative, so it may have the opposite sign of every effect.

**Setting.** Groups $g=1,\dots,G$ and periods $t=1,\dots,T$, with $N_{g,t}>0$ units in each cell and a treatment $D_{g,t}\in\{0,1\}$ constant within cells. Let $\Delta_{g,t}$ be the average of $Y(1)-Y(0)$ in cell $(g,t)$ and $N_1=\sum_{(g,t):D_{g,t}=1}N_{g,t}>0$. Parallel trends: $\mathbb{E}[Y_{g,t}(0)-Y_{g,t-1}(0)]$ does not depend on $g$. Let $\varepsilon_{g,t}$ be the residual of the $N_{g,t}$-weighted regression of $D_{g,t}$ on group and period fixed effects, and $\hat\beta_{fe}$ the coefficient on $D_{g,t}$ in the unit-level regression of $Y$ on group effects, period effects and $D_{g,t}$; assume $D$ is not collinear with the fixed effects. Expectations condition on the design.

**Theorem (de Chaisemartin and D'Haultfoeuille 2020).** Under parallel trends,

$$
\mathbb{E}[\hat\beta_{fe}]=\sum_{(g,t):D_{g,t}=1}\frac{N_{g,t}}{N_1}w_{g,t}\Delta_{g,t},\qquad w_{g,t}=\frac{\varepsilon_{g,t}}{\sum_{(g',t'):D_{g',t'}=1}\frac{N_{g',t'}}{N_1}\varepsilon_{g',t'}},
$$

with $\sum_{D_{g,t}=1}\frac{N_{g,t}}{N_1}w_{g,t}=1$. Weights are negative exactly where $\varepsilon_{g,t}<0$, typically for groups treated many periods or in periods where most groups are treated, so $\mathbb{E}[\hat\beta_{fe}]$ can be negative while every $\Delta_{g,t}>0$.

**Proof idea.** By Frisch-Waugh-Lovell, $\hat\beta_{fe}=\sum N_{g,t}\varepsilon_{g,t}Y_{g,t}/\sum N_{g,t}\varepsilon_{g,t}D_{g,t}$; residuals are orthogonal to group and period effects, so parallel trends eliminates untreated outcomes and leaves the weighted cell effects.

## Depends on

- [Linear unobserved-effects panel model](linear-unobserved-effects-panel-model.md)

## Proof depends on

None.

## Sources

- [C. de Chaisemartin and X. D'Haultfoeuille, Two-Way Fixed Effects Estimators with Heterogeneous Treatment Effects, American Economic Review 110 (2020), 2964-2996](https://doi.org/10.1257/aer.20181169)
