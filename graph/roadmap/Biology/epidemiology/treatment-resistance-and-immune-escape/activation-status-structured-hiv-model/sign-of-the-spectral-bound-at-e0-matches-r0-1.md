# Sign of the spectral bound at E0 matches R0 - 1

This page concerns the activation-status structured HIV model and its linearization at the infection-free equilibrium $E_0$. It answers how the sign of the spectral bound of that linearization relates to the model's basic reproduction number $R_0$.

Let $H(t)$ be uninfected CD4+ T cells, $V(t)$ free virus, and $I(t, x)$ the density of infected cells with normalized activation status $x \in [0, 1]$ ($x = 0$ latent, $x = 1$ maximally productive). The model is

$$\begin{aligned}
\dot H &= \lambda - cH - H\int_0^1 (1 - \epsilon(y)) k_1 I(t, y)\, dy - (1 - \xi) k_2 H V,\\
\partial_t I(t, x) &= \beta(x)\left[H\int_0^1 (1 - \epsilon(y)) k_1 I(t, y)\, dy + (1 - \xi) k_2 H V\right] + \int_0^1 \gamma(y, x) I(t, y)\, dy - (\delta(x) + \alpha(x)) I(t, x),\\
\dot V &= \int_0^1 \eta(y) I(t, y)\, dy - dV,
\end{aligned}$$

with generation rate $\lambda$ and natural death rate $c$ of uninfected cells, viral clearance rate $d$, cell-to-cell infection rate $k_1$, cell-free infection rate $k_2$, drug efficacies $\xi$ (cell-free) and $\epsilon(y)$ (cell-to-cell, decreasing in $y$, with $\epsilon(0) = 1$), status distribution of new infections $\beta(x)$ with $\int_0^1 \beta = 1$, status-switching kernel $\gamma(y, x)$ (the switch rate from status $y$ to status $x$) with $\int_0^1 \gamma(x, y)\, dy = \delta(x)$ and $\gamma(x, x) > 0$, death rate $\alpha(x)$, and burst rate $\eta(y)$. All coefficients are nonnegative and continuous. The infection-free equilibrium is $E_0 = (H_0, 0, 0)$ with $H_0 = \lambda/c$.

Define the next-generation operator $L$ on the space $C([0, 1])$ of continuous functions on $[0, 1]$ by

$$(LI)(x) = \frac{\beta(x)}{\alpha(x) + \delta(x)}\left[\int_0^1 (1 - \epsilon(y)) k_1 H_0 I(y)\, dy + \frac{(1 - \xi) k_2 H_0}{d}\int_0^1 \eta(y) I(y)\, dy\right] + \frac{1}{\alpha(x) + \delta(x)}\int_0^1 \gamma(y, x) I(y)\, dy .$$

$L$ is compact and non-supporting, so (Marek's Krein–Rutman-type theorem) its spectral radius $\rho(L) > 0$ is an algebraically simple eigenvalue with a strictly positive eigenfunction, and it is the only eigenvalue with a nonnegative eigenfunction. Set $R_0 = \rho(L)$.

The linearization $\bar L$ at $E_0$ is the linear operator, acting on triples $(H, I(\cdot), V)$, obtained by linearizing the right-hand side of the model about $E_0$. For a linear operator $A$ with spectrum $\sigma(A)$, the spectral bound is $s(A) = \sup\{\operatorname{Re}\mu : \mu \in \sigma(A)\}$.

**Theorem.** Let $\bar L$ be the linearization at $E_0$. Then $s(\bar L) < 0$, $= 0$, $> 0$ according as $R_0 < 1$, $= 1$, $> 1$, where $s$ is the spectral bound.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. If treatment completely blocks cell-free infection ($\xi = 1$), the threshold is still governed by the cell-to-cell term. Infection can persist under therapy whenever cell-to-cell transmission from highly activated cells, which the drug blocks less efficiently, keeps $R_0 > 1$ (section 'Effect of cell-to-cell viral transmission on HIV persistence', case $\xi = 1$).

## Sources

- Guo T, Qiu Z, Shen M, Rong L. Dynamics of a new HIV model with the activation status of infected cells. *Journal of Mathematical Biology* 82(6):51 (2021), model (1), operator (2), Theorem 2, section 'Effect of cell-to-cell viral transmission on HIV persistence' (case $\xi = 1$). <https://doi.org/10.1007/s00285-021-01604-3> (PMCID: PMC8049625)
