# Sign preservation in a self-regulating gene BSDE

This page concerns a backward model of protein synthesis by one self-regulating gene, in which the protein concentration at earlier times is reconstructed from its observed terminal value. It asks whether the sign of the terminal concentration carries over to the concentration at every earlier time.

**Model.** One active gene synthesizes one protein, and the protein concentration $Y_t$ is reconstructed backward from an observed terminal concentration $\xi$ at time $T$. Let $T > 0$ be a fixed time horizon. On the Brownian filtration $(\mathcal F_t)_{t \in [0,T]}$ of a Brownian motion $W$, with $\mathbb E_t$ the conditional expectation given $\mathcal F_t$, consider the backward stochastic differential equation

$$Y_t = \xi + \int_t^T \big(f(Y_s) - \rho Y_s\big)\,ds - \int_t^T Z_s\,dW_s, \qquad f(y) = R\,\frac{a y^2}{1 + a y^2},$$

where $\xi$ is an $\mathcal F_T$-measurable random variable, $(Y, Z)$ is the unique solution of this equation, a pair of adapted processes, $R$ is the polymerase activation rate, $\rho$ the mRNA degradation rate, $a > 0$, and $f$ is a Hill function with coefficient $2$.

**Proposition.** If $\xi \ge 0$ almost surely (resp. $\xi \le 0$), then $Y_t \ge 0$ (resp. $Y_t \le 0$) almost surely for every $t \in [0, T]$.

## Expansion

Sign preservation comes from linearization: writing the driver as $\big(R\,aY_s/(1 + aY_s^2) - \rho\big)Y_s$ and applying Itô's formula to $Y_t$ times an exponential integrating factor gives $Y_t = \mathbb E_t\big[\xi\exp\big(\int_t^T (R\,aY_s/(1 + aY_s^2) - \rho)\,ds\big)\big]$.

## Sources

- Thibaut Mastrolia, "Density analysis of non-Markovian BSDEs and applications to biology and finance", Stochastic Processes and their Applications 128 (2018), 897–938, <https://doi.org/10.1016/j.spa.2017.06.009>; numbering as in arXiv:1602.06101: Proposition 6.1 (Section 6).
