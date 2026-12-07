# Gaussian tails for a self-regulating gene BSDE

This page concerns a backward model of protein synthesis by one self-regulating gene, in which the protein concentration at earlier times is reconstructed from a Gaussian terminal concentration. It asks whether the concentration at an earlier time has a density, and how that density compares with Gaussian densities.

**Model.** One active gene synthesizes one protein, and the protein concentration $Y_t$ is reconstructed backward from an observed terminal concentration $\xi$ at time $T$. Let $T > 0$ be a fixed time horizon. On the Brownian filtration $(\mathcal F_t)_{t \in [0,T]}$ of a Brownian motion $W$, with $\mathbb E$ the expectation, consider the backward stochastic differential equation

$$Y_t = \xi + \int_t^T \big(f(Y_s) - \rho Y_s\big)\,ds - \int_t^T Z_s\,dW_s, \qquad f(y) = R\,\frac{a y^2}{1 + a y^2},$$

where $\xi$ is an $\mathcal F_T$-measurable random variable, $(Y, Z)$ is the unique solution of this equation, a pair of adapted processes, $R$ is the polymerase activation rate, $\rho$ the mRNA degradation rate, $a > 0$, and $f$ is a Hill function with coefficient $2$.

**Malliavin derivative.** For a smooth cylindrical functional $F = \varphi(W(h_1), \dots, W(h_n))$, with $h_i \in L^2([0,T])$, $W(h) = \int_0^T h(s)\,dW_s$ and $\varphi$ smooth and bounded with bounded derivatives, set $D_rF = \sum_{i=1}^n \partial_i\varphi(W(h_1), \dots, W(h_n))\,h_i(r)$ for $r \in [0,T]$. The space $\mathbb D^{1,2}$ is the closure of these functionals under the norm $\big(\mathbb E|F|^2 + \mathbb E\int_0^T |D_rF|^2\,dr\big)^{1/2}$, and $D_rF$ extends to it by closure. It is the Malliavin derivative of $F$ at time $r$. A density of $Y_t$ is a density of its law with respect to Lebesgue measure.

**Proposition.** Let $R \ge 0$ and $\rho$ be real constants and let $\xi$ be Gaussian and Malliavin differentiable, $\xi \in \mathbb D^{1,2}$, with $0 < \underline k \le D_r\xi \le \overline k$ for all $r \in [0, T]$. Set

$$\overline C = \tfrac98 R\sqrt{a/3} - \rho, \qquad \underline C = -\tfrac98 R\sqrt{a/3} - \rho, \qquad C_{Y_t} = \tfrac12\,\mathbb E\big|Y_t - \mathbb E Y_t\big| .$$

Then for every $t \in (0, T]$ the law of $Y_t$ has a density $\rho_{Y_t}$, and for all $x \in \mathbb R$, with $\sigma_-^2 = \underline k^2\,t\,e^{2\underline C(T-t)}$ and $\sigma_+^2 = \overline k^2\,t\,e^{2\overline C(T-t)}$,

$$\frac{C_{Y_t}}{\sigma_+^2}\exp\Big(-\frac{(x - \mathbb E Y_t)^2}{2\sigma_-^2}\Big) \le \rho_{Y_t}(x) \le \frac{C_{Y_t}}{\sigma_-^2}\exp\Big(-\frac{(x - \mathbb E Y_t)^2}{2\sigma_+^2}\Big).$$

## Expansion

For the density, the Malliavin derivative solves the linear BSDE $D_uY_t = D_u\xi + \int_t^T \big(2R\,aY_s/(1 + aY_s^2)^2 - \rho\big)D_uY_s\,ds - \int_t^T D_uZ_s\,dW_s$. For $R \ge 0$ the map $y \mapsto 2R\,ay/(1 + ay^2)^2 - \rho$ has maximum $\overline C$ and minimum $\underline C$, attained at $|y| = 1/\sqrt{3a}$ (for $R < 0$ the two are swapped, which is why the sign of $R$ is fixed). Linearizing this BSDE gives $\underline k\,e^{\underline C(T-t)} \le D_uY_t \le \overline k\,e^{\overline C(T-t)}$. This sandwiches the Nourdin–Viens function $g_{Y_t}$ between $\sigma_-^2$ and $\sigma_+^2$, and the Nourdin–Viens formula $\rho_F(x) = \frac{\mathbb E|F - \mathbb EF|}{2g_F(x - \mathbb EF)}\exp\big(-\int_0^{x - \mathbb EF} u\,du/g_F(u)\big)$ turns that into the two Gaussian bounds. This puts on rigorous footing the Gaussian fit used to compare the BSDE with Gillespie simulations.

## Sources

- Thibaut Mastrolia, "Density analysis of non-Markovian BSDEs and applications to biology and finance", Stochastic Processes and their Applications 128 (2018), 897–938, <https://doi.org/10.1016/j.spa.2017.06.009>; numbering as in arXiv:1602.06101: Proposition 6.2 (Section 6, subsection "A model which guarantees Gaussian tails").
